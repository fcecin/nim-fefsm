## Compile-time checks and invocation helpers for context hooks
## (`holds`, `runEffect`, and optional `unhandled`).

import std/[macros, strutils]

const unhandledResultText* =
  "`unhandled` must have no return value; unhandled events observe only and never change the state"

template refuseUnhandledResult*(ctx, state, event: typed) =
  ## Fails compilation if `unhandled(ctx, state, event)` returns a value.
  mixin unhandled
  when compiles(unhandled(ctx, state, event)):
    when typeof(unhandled(ctx, state, event)) isnot void:
      {.error: unhandledResultText.}

proc parameterTypes(routine: NimNode): seq[NimNode] =
  for defs in routine[3][1 ..^ 1]:
    let ty =
      if defs[^2].kind != nnkEmpty:
        defs[^2]
      elif defs[^1].kind != nnkEmpty:
        defs[^1].getTypeInst
      else:
        nil
    for _ in 0 ..< defs.len - 2:
      result.add(ty)

macro refuseUnfit(
    hooks: typed, ctx, state, event: typed, mutableCtx: static bool
) =
  var procs: seq[NimNode]
  if hooks.kind == nnkSym:
    procs.add(hooks)
  elif hooks.kind in {nnkClosedSymChoice, nnkOpenSymChoice}:
    for choice in hooks:
      procs.add(choice)
  let ctxType = ctx.getTypeInst
  let stateType = state.getTypeInst
  let eventType = event.getTypeInst
  var exactMatches: seq[tuple[impl: NimNode, needsVar, stateIsVar: bool]]
  var wrongEvent: seq[tuple[impl: NimNode, evType: NimNode]]
  for routine in procs:
    let impl = routine.getImpl
    if impl.kind notin {nnkProcDef, nnkFuncDef}:
      continue
    let isGeneric = impl[2].kind != nnkEmpty
    let types = parameterTypes(impl)
    if types.len != 3 or types[0].isNil or types[1].isNil or types[2].isNil:
      continue
    let needsVar = types[0].kind == nnkVarTy
    let first = if needsVar: types[0][0] else: types[0]
    let stateIsVar = types[1].kind == nnkVarTy
    let second = if stateIsVar: types[1][0] else: types[1]
    if isGeneric:
      # Still catch generic/`auto` hooks whose ctx/state types match concretely
      # when they cannot be called (var mismatch, bad event constraint, body/raises).
      if (first.kind in {nnkSym, nnkBracketExpr} and sameType(first, ctxType)) and
          (second.kind in {nnkSym, nnkBracketExpr} and sameType(second, stateType)):
        exactMatches.add((impl, needsVar, stateIsVar))
      continue
    if sameType(first, ctxType) and sameType(second, stateType):
      if sameType(types[2], eventType):
        exactMatches.add((impl, needsVar, stateIsVar))
      else:
        wrongEvent.add((impl, types[2]))
  if exactMatches.len > 0:
    for (impl, needsVar, stateIsVar) in exactMatches:
      if stateIsVar:
        error(
          "`unhandled` must take state `" & stateType.repr &
            "` by value, not `var`; unhandled events observe only and never change the state",
          impl,
        )
      if needsVar and not mutableCtx:
        error(
          "`unhandled` takes `var " & ctxType.repr &
            "`, so `step` requires a mutable `var` context variable",
          impl,
        )
    error(
      "`unhandled` matches `(" & ctxType.repr & ", " & stateType.repr & ", " &
        eventType.repr & ")` but cannot be called here (check event constraint, body, or `{.raises: [].}`)",
      exactMatches[0].impl,
    )
  if wrongEvent.len > 0:
    error(
      "`unhandled` expects event type `" & wrongEvent[0].evType.repr &
        "`, but `step` / `FsmDriver` passes `" & eventType.repr & "`",
      wrongEvent[0].impl,
    )

proc unwrapTypeDesc(n: NimNode): NimNode =
  if n.kind == nnkBracketExpr and n.len == 2 and n[0].eqIdent("typedesc"):
    return n[1]
  if n.kind == nnkCall and n.len == 3 and n[1].eqIdent("typedesc"):
    return n[2]
  n

macro refuseWrongEvent*(
    bindingSym: typed, ctxType, effectType, expected, got: typedesc
) =
  var loc = bindingSym
  let wantCtx = ctxType.getTypeInst.unwrapTypeDesc
  let wantEff = effectType.getTypeInst.unwrapTypeDesc
  var syms: seq[NimNode]
  if bindingSym.kind == nnkSym:
    syms.add(bindingSym)
  elif bindingSym.kind in {nnkClosedSymChoice, nnkOpenSymChoice}:
    for ch in bindingSym:
      syms.add(ch)
  for sym in syms:
    let impl = sym.getImpl
    if impl.kind == nnkNilLit:
      continue
    let params = parameterTypes(impl)
    if params.len == 2 and not params[0].isNil and not params[1].isNil:
      let p0 = params[0].unwrapTypeDesc
      let p1 = params[1].unwrapTypeDesc
      if sameType(p0, wantCtx) and sameType(p1, wantEff):
        loc = impl
        break
    if loc == bindingSym:
      loc = impl
  let expName = expected.getTypeInst.unwrapTypeDesc.repr.strip()
  let gotName = got.getTypeInst.unwrapTypeDesc.repr.strip()
  error(
    "transition effect hook expects bound event type `" & expName &
      "`, got `" & gotName & "`",
    loc,
  )

proc isOpenParamType(t: NimNode): bool =
  t.kind == nnkEmpty or
    (t.kind in {nnkIdent, nnkSym} and
      ($t).toLowerAscii in ["auto", "untyped", "typed", "any"])

proc mentionsAnyIdent(n: NimNode, names: openArray[string]): bool =
  case n.kind
  of nnkIdent, nnkSym:
    for nm in names:
      if eqIdent($n, nm):
        return true
    false
  else:
    for ch in n:
      if mentionsAnyIdent(ch, names):
        return true
    false

macro refuseMissingLifecycleEffect*(hooks: typed, ctx, effect: typed): untyped =
  ## Fails compilation when no 2-arg `runEffect(ctx, effect)` compiles AND no
  ## 3-arg `runEffect(ctx, effect, _)` matches `(ctx, effect)` — preventing
  ## unrelated `runEffect` overloads in scope from masking a forgotten binding.
  ## Delegates overload matching to Nim's own `compiles(...)` so subtypes,
  ## generic aliases, `ref`/`ptr`/tuple/typeclass parameters, `auto`, and
  ## templates follow exact Nim 2.2 semantics.
  var procs: seq[NimNode]
  if hooks.kind == nnkSym:
    procs.add(hooks)
  elif hooks.kind in {nnkClosedSymChoice, nnkOpenSymChoice}:
    for choice in hooks:
      procs.add(choice)
  var checks: seq[NimNode]
  for routine in procs:
    let impl = routine.getImpl
    if impl.kind notin {nnkProcDef, nnkFuncDef, nnkTemplateDef}:
      continue
    let types = parameterTypes(impl)
    if types.len != 3 or types[0].isNil or types[1].isNil or types[2].isNil:
      continue
    var genNames: seq[string]
    if impl[2].kind == nnkGenericParams:
      for def in impl[2]:
        for i in 0 ..< def.len - 2:
          if def[i].kind in {nnkIdent, nnkSym}:
            genNames.add($def[i])
    let t0 = if types[0].kind == nnkVarTy: types[0][0] else: types[0]
    let t1 = if types[1].kind == nnkVarTy: types[1][0] else: types[1]
    let p0 = genSym(nskProc, "probeCtx")
    let p1 = genSym(nskProc, "probeEff")
    let check0 =
      if isOpenParamType(t0) or mentionsAnyIdent(t0, genNames):
        newLit(true)
      else:
        quote do:
          compiles(
            (
              block:
                proc `p0`(x: `t0`) = discard
                `p0`(`ctx`)
            )
          )
    let check1 =
      if isOpenParamType(t1) or mentionsAnyIdent(t1, genNames):
        newLit(true)
      else:
        quote do:
          compiles(
            (
              block:
                proc `p1`(x: `t1`) = discard
                `p1`(`effect`)
            )
          )
    let fallbackCheck = infix(check0, "and", check1)
    let evTy = types[2]
    if impl.kind != nnkTemplateDef and not isOpenParamType(evTy) and
        not mentionsAnyIdent(evTy, genNames):
      checks.add quote do:
        (
          compiles((proc(ev: `evTy`) = discard)) and (
            compiles(
              (
                proc(c: typeof(`ctx`), e: typeof(`effect`), ev: `evTy`) {.raises: [Exception].} =
                  `routine`(c, e, ev)
              )
            ) or compiles(
              (
                proc(c: var typeof(`ctx`), e: typeof(`effect`), ev: `evTy`) {.raises: [Exception].} =
                  `routine`(c, e, ev)
              )
            )
          )
        ) or (not compiles((proc(ev: `evTy`) = discard)) and (`fallbackCheck`))
    else:
      checks.add fallbackCheck
  let msg =
    "missing `runEffect(ctx, effect)` hook for start/state/region effects; " &
    "bind the machine with `implement` or define `proc runEffect(ctx, effect)`"
  if checks.len == 0:
    error(msg, ctx)
  var anyMatch = checks[0]
  for i in 1 ..< checks.len:
    anyMatch = infix(anyMatch, "or", checks[i])
  let errPragma = nnkPragma.newTree(nnkExprColonExpr.newTree(ident"error", newLit(msg)))
  result = quote do:
    when not (`anyMatch`):
      `errPragma`

template refuseUnfitUnhandled*(ctx, state, event: typed) =
  ## Fails compilation if an `unhandled` proc matches `(ctx, state, _)` with
  ## a different event type or incompatible mutability/effects (which would
  ## otherwise be silently skipped).
  mixin unhandled
  when declared(unhandled):
    when not compiles(unhandled(ctx, state, event)):
      refuseUnfit(
        unhandled,
        ctx,
        state,
        event,
        compiles((proc(x: var typeof(ctx)) = discard)(ctx)),
      )

macro refuseUnsafe(probe: typed, hook: static string, ctxType: typed) =
  var called = probe
  if called.kind in {nnkLambda, nnkProcDef, nnkFuncDef}:
    called = called.body
  while called.kind in {nnkStmtList, nnkStmtListExpr, nnkDiscardStmt} and called.len > 0:
    called = called[^1]
  var loc = called
  if called.kind in CallNodes and called.len >= 1 and called[0].kind == nnkSym:
    let impl = called[0].getImpl
    if impl.kind != nnkNilLit:
      loc = impl
  error(
    "hook `" & hook & "` for context `" & ctxType.repr &
      "` is not gcsafe (for example, it accesses a global variable). " &
      "Chronos drivers invoke hooks from the event loop, so driver hooks must be gcsafe.",
    loc,
  )

template refuseUnsafeHook(
    C, S, G, E, Ev: typedesc, hook: static string, call: untyped
) =
  when compiles(
    (
      proc(
          ctx {.inject.}: var C,
          st {.inject.}: S,
          g {.inject.}: G,
          e {.inject.}: E,
          ev {.inject.}: Ev,
      ) =
        call
    )
  ):
    when not compiles(
      (
        proc(
            ctx {.inject.}: var C,
            st {.inject.}: S,
            g {.inject.}: G,
            e {.inject.}: E,
            ev {.inject.}: Ev,
        ) {.gcsafe.} =
          call
      )
    ):
      refuseUnsafe(
        (
          proc(
              ctx {.inject.}: var C,
              st {.inject.}: S,
              g {.inject.}: G,
              e {.inject.}: E,
              ev {.inject.}: Ev,
          ) =
            call
        ),
        hook,
        C,
      )

template refuseUnsafeReadHook(
    C, S, G, E, Ev: typedesc, hook: static string, call: untyped
) =
  when compiles(
    (
      proc(
          ctx {.inject.}: C,
          st {.inject.}: S,
          g {.inject.}: G,
          e {.inject.}: E,
          ev {.inject.}: Ev,
      ) =
        call
    )
  ):
    when not compiles(
      (
        proc(
            ctx {.inject.}: C,
            st {.inject.}: S,
            g {.inject.}: G,
            e {.inject.}: E,
            ev {.inject.}: Ev,
        ) {.gcsafe.} =
          call
      )
    ):
      refuseUnsafe(
        (
          proc(
              ctx {.inject.}: C,
              st {.inject.}: S,
              g {.inject.}: G,
              e {.inject.}: E,
              ev {.inject.}: Ev,
          ) =
            call
        ),
        hook,
        C,
      )

template refuseUnsafeHooks*(
    C, S, G, E, Ev: typedesc, hasGuards, hasEffects: static bool
) =
  ## Fails compilation at any context hook that is not `gcsafe`.
  mixin holds, runEffect, unhandled
  when hasGuards:
    when compiles((proc(ctx: C, g: G, ev: Ev) = discard holds(ctx, g, ev))):
      refuseUnsafeReadHook(C, S, G, E, Ev, "holds"):
        discard holds(ctx, g, ev)
    else:
      refuseUnsafeReadHook(C, S, G, E, Ev, "holds"):
        discard holds(ctx, g)
  when hasEffects:
    refuseUnsafeHook(C, S, G, E, Ev, "runEffect"):
      runEffect(ctx, e, ev)
    refuseUnsafeHook(C, S, G, E, Ev, "runEffect"):
      runEffect(ctx, e)
  refuseUnsafeHook(C, S, G, E, Ev, "unhandled"):
    unhandled(ctx, st, ev)

template callUnhandled*(ctx, state, event: typed) =
  ## Calls `unhandled(ctx, state, event)` if a void overload exists.
  mixin unhandled
  when compiles(unhandled(ctx, state, event)):
    when typeof(unhandled(ctx, state, event)) is void:
      unhandled(ctx, state, event)
