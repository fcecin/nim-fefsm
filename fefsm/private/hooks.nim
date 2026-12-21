## Compile-time checks and invocation helpers for context hooks
## (`holds`, `runEffect`, and optional `unhandled`).
##
## Invariants:
## * A hook is found by overload resolution in the module of the user, so a
##   hook that does not fit is not an error by itself: `step` would skip it, or
##   the compiler would report a line of the library. Each `refuse*` here finds
##   such a hook and stops with an error at the hook.
## * A check first asks the compiler (`compiles`). It reads the declaration of a
##   hook only to say what is wrong, so the rules for a match are the ones of Nim.
## * This module does not import `fsm_core`, which imports it.

import std/[macros, strutils]
import ./nodes

const unhandledResultText =
  "`unhandled` must have no return value; unhandled events observe only and never change the state"

template refuseUnhandledResult*(ctx, state, event: typed) =
  ## Fails compilation if `unhandled(ctx, state, event)` returns a value.
  mixin unhandled
  when compiles(unhandled(ctx, state, event)):
    when typeof(unhandled(ctx, state, event)) isnot void:
      {.error: unhandledResultText.}

proc symChoices(n: NimNode): seq[NimNode] =
  ## The routines that a hook name stands for: one symbol, or each symbol of
  ## an overloaded name. Empty when `n` is not a symbol.
  if n.kind == nnkSym:
    result.add(n)
  elif n.kind in {nnkClosedSymChoice, nnkOpenSymChoice}:
    for choice in n:
      result.add(choice)

proc parameterTypes(routine: NimNode): seq[NimNode] =
  ## The type of each parameter, or `nil` for one that no type can be read of.
  for defs in routine[3][1 ..^ 1]:
    let paramType =
      if defs[^2].kind != nnkEmpty:
        defs[^2]
      elif defs[^1].kind != nnkEmpty:
        defs[^1].getTypeInst
      else:
        nil
    for _ in 0 ..< defs.len - 2:
      result.add(paramType)

macro refuseUnfit(
    hooks: typed, ctx, state, event: typed, mutableCtx: static bool
) =
  ## Stops at an `unhandled` hook that takes the context and the state of the
  ## call, but that the call cannot use. Another hook of the name is no error.
  let procs = symChoices(hooks)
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
  ## `T` for `typedesc[T]`, in the bracket form and in the call form that a
  ## checked parameter type can have.
  if n.kind == nnkCall and n.len == 3 and n[1].eqIdent("typedesc"):
    return n[2]
  n.skipTypeDesc

macro refuseWrongEvent*(
    bindingSym: typed, ctxType, effectType, expected, got: typedesc
) =
  var place = bindingSym
  let wantCtx = ctxType.getTypeInst.unwrapTypeDesc
  let wantEffect = effectType.getTypeInst.unwrapTypeDesc
  for sym in symChoices(bindingSym):
    let impl = sym.getImpl
    if impl.kind == nnkNilLit:
      continue
    let params = parameterTypes(impl)
    if params.len == 2 and not params[0].isNil and not params[1].isNil:
      if sameType(params[0].unwrapTypeDesc, wantCtx) and
          sameType(params[1].unwrapTypeDesc, wantEffect):
        place = impl
        break
    if place == bindingSym:
      place = impl
  let expectedName = expected.getTypeInst.unwrapTypeDesc.repr.strip()
  let gotName = got.getTypeInst.unwrapTypeDesc.repr.strip()
  error(
    "transition effect hook expects bound event type `" & expectedName &
      "`, got `" & gotName & "`",
    place,
  )

proc isOpenParamType(t: NimNode): bool =
  t.kind == nnkEmpty or
    (t.kind in {nnkIdent, nnkSym} and
      ($t).toLowerAscii in ["auto", "untyped", "typed", "any"])

proc mentionsAnyIdent(n: NimNode, names: openArray[string]): bool =
  case n.kind
  of nnkIdent, nnkSym:
    for name in names:
      if eqIdent($n, name):
        return true
    false
  else:
    for child in n:
      if mentionsAnyIdent(child, names):
        return true
    false

macro refuseMissingLifecycleEffect*(hooks: typed, ctx, effect: typed): untyped =
  ## Fails compilation when no 2-arg `runEffect(ctx, effect)` compiles AND no
  ## 3-arg `runEffect(ctx, effect, _)` matches `(ctx, effect)` — preventing
  ## unrelated `runEffect` overloads in scope from masking a forgotten binding.
  ## Delegates overload matching to Nim's own `compiles(...)` so subtypes,
  ## generic aliases, `ref`/`ptr`/tuple/typeclass parameters, `auto`, and
  ## templates follow exact Nim 2.2 semantics.
  let procs = symChoices(hooks)
  var checks: seq[NimNode]
  for routine in procs:
    let impl = routine.getImpl
    if impl.kind notin {nnkProcDef, nnkFuncDef, nnkTemplateDef}:
      continue
    let types = parameterTypes(impl)
    if types.len != 3 or types[0].isNil or types[1].isNil or types[2].isNil:
      continue
    var genericNames: seq[string]
    if impl[2].kind == nnkGenericParams:
      for def in impl[2]:
        for i in 0 ..< def.len - 2:
          if def[i].kind in {nnkIdent, nnkSym}:
            genericNames.add($def[i])
    let hookCtx = if types[0].kind == nnkVarTy: types[0][0] else: types[0]
    let hookEffect = if types[1].kind == nnkVarTy: types[1][0] else: types[1]
    let takeCtx = genSym(nskProc, "probeCtx")
    let takeEffect = genSym(nskProc, "probeEff")
    let ctxFits =
      if isOpenParamType(hookCtx) or mentionsAnyIdent(hookCtx, genericNames):
        newLit(true)
      else:
        quote do:
          compiles(
            (
              block:
                proc `takeCtx`(x: `hookCtx`) = discard
                `takeCtx`(`ctx`)
            )
          )
    let effectFits =
      if isOpenParamType(hookEffect) or mentionsAnyIdent(hookEffect, genericNames):
        newLit(true)
      else:
        quote do:
          compiles(
            (
              block:
                proc `takeEffect`(x: `hookEffect`) = discard
                `takeEffect`(`effect`)
            )
          )
    let argsFit = infix(ctxFits, "and", effectFits)
    let hookEvent = types[2]
    if impl.kind != nnkTemplateDef and not isOpenParamType(hookEvent) and
        not mentionsAnyIdent(hookEvent, genericNames):
      checks.add quote do:
        (
          compiles((proc(ev: `hookEvent`) = discard)) and (
            compiles(
              (
                proc(c: typeof(`ctx`), e: typeof(`effect`), ev: `hookEvent`) {.raises: [Exception].} =
                  `routine`(c, e, ev)
              )
            ) or compiles(
              (
                proc(c: var typeof(`ctx`), e: typeof(`effect`), ev: `hookEvent`) {.raises: [Exception].} =
                  `routine`(c, e, ev)
              )
            )
          )
        ) or (not compiles((proc(ev: `hookEvent`) = discard)) and (`argsFit`))
    else:
      checks.add argsFit
  let message =
    "missing `runEffect(ctx, effect)` hook for start/state/group effects; " &
    "bind the machine with `implement` or define `proc runEffect(ctx, effect)`"
  if checks.len == 0:
    error(message, ctx)
  var anyMatch = checks[0]
  for i in 1 ..< checks.len:
    anyMatch = infix(anyMatch, "or", checks[i])
  let stop = nnkPragma.newTree(nnkExprColonExpr.newTree(ident"error", newLit(message)))
  result = quote do:
    when not (`anyMatch`):
      `stop`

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
  ## Stops at the hook that `probe`, a proc with one call of the hook, calls.
  var called = probe
  if called.kind in {nnkLambda, nnkProcDef, nnkFuncDef}:
    called = called.body
  while called.kind in {nnkStmtList, nnkStmtListExpr, nnkDiscardStmt} and called.len > 0:
    called = called[^1]
  var place = called
  if called.kind in CallNodes and called.len >= 1 and called[0].kind == nnkSym:
    let impl = called[0].getImpl
    if impl.kind != nnkNilLit:
      place = impl
  error(
    "hook `" & hook & "` for context `" & ctxType.repr &
      "` is not gcsafe (for example, it accesses a global variable). " &
      "Chronos drivers invoke hooks from the event loop, so driver hooks must be gcsafe.",
    place,
  )

template refuseUnsafeHook(
    Param, C, S, G, E, Ev: typedesc, hook: static string, call: untyped
) =
  ## `Param` is the type of the parameter for the context: `C` for a guard, which
  ## gets it immutable, and `var C` for each other hook.
  when compiles(
    (
      proc(
          ctx {.inject.}: Param,
          state {.inject.}: S,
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
            ctx {.inject.}: Param,
            state {.inject.}: S,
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
              ctx {.inject.}: Param,
              state {.inject.}: S,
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
      refuseUnsafeHook(C, C, S, G, E, Ev, "holds"):
        discard holds(ctx, g, ev)
    else:
      refuseUnsafeHook(C, C, S, G, E, Ev, "holds"):
        discard holds(ctx, g)
  when hasEffects:
    refuseUnsafeHook(var C, C, S, G, E, Ev, "runEffect"):
      runEffect(ctx, e, ev)
    refuseUnsafeHook(var C, C, S, G, E, Ev, "runEffect"):
      runEffect(ctx, e)
  refuseUnsafeHook(var C, C, S, G, E, Ev, "unhandled"):
    unhandled(ctx, state, ev)

template callUnhandled*(ctx, state, event: typed) =
  ## Calls `unhandled(ctx, state, event)` if a void overload exists.
  mixin unhandled
  when compiles(unhandled(ctx, state, event)):
    when typeof(unhandled(ctx, state, event)) is void:
      unhandled(ctx, state, event)
