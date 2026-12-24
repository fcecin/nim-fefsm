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
      elif routine.kind == nnkTemplateDef:
        ident"untyped"
      else:
        nil
    for _ in 0 ..< defs.len - 2:
      result.add(paramType)

proc isVarargsType(n: NimNode): bool =
  (n.kind in {nnkIdent, nnkSym} and n.eqIdent("varargs")) or (
    n.kind == nnkBracketExpr and n.len >= 1 and
    n[0].kind in {nnkIdent, nnkSym} and n[0].eqIdent("varargs")
  )

proc threeArgParamTypes(routine: NimNode): seq[NimNode] =
  ## The first three parameter types when `routine` is callable with 3 arguments
  ## (exact 3 parameters, or 4+ where every parameter from index 3 on has a
  ## default value or `varargs`), or empty otherwise.
  var total = 0
  for defs in routine[3][1 ..^ 1]:
    let paramType =
      if defs[^2].kind != nnkEmpty:
        defs[^2]
      elif defs[^1].kind != nnkEmpty:
        defs[^1].getTypeInst
      elif routine.kind == nnkTemplateDef:
        ident"untyped"
      else:
        nil
    let optional = defs[^1].kind != nnkEmpty or isVarargsType(defs[^2])
    for _ in 0 ..< defs.len - 2:
      if total < 3:
        if paramType.isNil:
          return @[]
        result.add(paramType)
      elif not optional:
        return @[]
      inc total
  if result.len != 3:
    return @[]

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
    let types = threeArgParamTypes(impl)
    if types.len != 3:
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

proc genericNamesOf(impl: NimNode): seq[string] =
  ## The names of the generic parameters of the routine `impl`. A checked
  ## declaration can hold them as symbols and not as definitions.
  if impl[2].kind != nnkGenericParams:
    return
  for def in impl[2]:
    if def.kind in {nnkIdent, nnkSym}:
      result.add($def)
    else:
      for i in 0 ..< def.len - 2:
        if def[i].kind in {nnkIdent, nnkSym}:
          result.add($def[i])

proc collectReferencedGenericParams(
    impl: NimNode, nodes: openArray[NimNode]
): NimNode =
  ## Collects the generic parameters from `impl[2]` referenced by `nodes` (and
  ## transitively by included `nnkIdentDefs` constraints), preserving original
  ## parameter order and original `nnkSym` constraints.
  if impl[2].kind != nnkGenericParams or impl[2].len == 0:
    return newEmptyNode()
  var keep = newSeq[bool](impl[2].len)
  var roots = @nodes
  var changed = true
  while changed:
    changed = false
    for idx, def in impl[2]:
      if keep[idx]:
        continue
      var used = false
      if def.kind in {nnkIdent, nnkSym}:
        let nm = $def
        for root in roots:
          if mentionsAnyIdent(root, [nm]):
            used = true
            break
      else:
        for i in 0 ..< def.len - 2:
          if def[i].kind in {nnkIdent, nnkSym}:
            let nm = $def[i]
            for root in roots:
              if mentionsAnyIdent(root, [nm]):
                used = true
                break
            if used:
              break
      if used:
        keep[idx] = true
        changed = true
        if def.kind notin {nnkIdent, nnkSym} and def.len >= 2:
          roots.add(def[^2])
          roots.add(def[^1])
  result = newNimNode(nnkGenericParams)
  for idx, def in impl[2]:
    if keep[idx]:
      if def.kind in {nnkIdent, nnkSym}:
        result.add(def)
      else:
        result.add(def.copyNimTree)
  if result.len == 0:
    result = newEmptyNode()

proc buildSignatureProbe(impl, hookCtx, hookArg, ctx, arg: NimNode): NimNode =
  ## Builds a `compiles(...)` expression testing whether `(hookCtx, hookArg)`
  ## accepts `(typeof(ctx), typeof(arg))`, preserving `impl`'s generic params
  ## (including constrained `nnkSym` params) and template parameter matching.
  let gp = collectReferencedGenericParams(impl, [hookCtx, hookArg])
  let useTmpl = impl.kind == nnkTemplateDef
  let probeSym = genSym(if useTmpl: nskTemplate else: nskProc, "probeArgs")
  let probeDef = newNimNode(if useTmpl: nnkTemplateDef else: nnkProcDef)
  probeDef.add(
    probeSym,
    newEmptyNode(),
    gp,
    nnkFormalParams.newTree(
      newEmptyNode(),
      newIdentDefs(ident"c", hookCtx.copyNimTree),
      newIdentDefs(ident"a", hookArg.copyNimTree),
    ),
    newEmptyNode(),
    newEmptyNode(),
    newStmtList(newNimNode(nnkDiscardStmt).add(newEmptyNode())),
  )
  quote do:
    compiles(
      (
        proc(cv: typeof(`ctx`), av: typeof(`arg`)) =
          `probeDef`
          `probeSym`(cv, av)
      )
    )

proc signatureTakes(
    impl: NimNode,
    types: seq[NimNode],
    genericNames: seq[string],
    ctx, arg: NimNode,
): NimNode =
  ## Code that is true when the first two parameters of a hook take `ctx` and
  ## `arg`. An error in the body of the hook, or an event that it does not take,
  ## changes nothing here. For non-template routines, returns false when `ctx`
  ## or `arg` is open or generic so duck-typed generic hooks for other contexts
  ## do not false-positive.
  let hookCtx = if types[0].kind == nnkVarTy: types[0][0] else: types[0]
  let hookArg = if types[1].kind == nnkVarTy: types[1][0] else: types[1]
  if impl.kind != nnkTemplateDef:
    for param in [hookCtx, hookArg]:
      if isOpenParamType(param) or mentionsAnyIdent(param, genericNames):
        return newLit(false)
  buildSignatureProbe(impl, hookCtx, hookArg, ctx, arg)

proc otherEventChecks(
    hooks, ctx, arg, event: NimNode, what: string, givesValue: bool
): NimNode =
  ## Code that stops at each 3-argument hook that takes `ctx` and `arg`, but
  ## cannot be called for `event`. The compiler matches the context, so a hook
  ## of a base type, of a generic type, or of a type class counts too, and so
  ## does a `method` or `template`. A hook whose event type is open or generic
  ## counts by its `(ctx, arg)` signature or by probing a relaxed call when the
  ## call does not compile.
  result = newStmtList()
  let argType = arg.getTypeInst
  for routine in symChoices(hooks):
    let impl = routine.getImpl
    if impl.kind notin {nnkProcDef, nnkFuncDef, nnkMethodDef, nnkTemplateDef}:
      continue
    let types = threeArgParamTypes(impl)
    if types.len != 3:
      continue
    let hookEvent = if types[2].kind == nnkVarTy: types[2][0] else: types[2]
    let genericNames = genericNamesOf(impl)
    let fits = signatureTakes(impl, types, genericNames, ctx, arg)
    if isOpenParamType(hookEvent) or mentionsAnyIdent(hookEvent, genericNames):
      let openText = newLit(
        what & " takes this context and argument, but it does not compile for event type `" &
          event.getTypeInst.repr & "` (check event constraint, var mutability, raises, or hook body)"
      )
      let openStop =
        nnkPragma.newTree(nnkExprColonExpr.newTree(ident"error", openText)).withPlace(impl)
      let takesCurrent =
        if givesValue:
          quote do:
            compiles(
              (
                proc(
                    c: typeof(`ctx`), a: typeof(`arg`), ev: typeof(`event`)
                ) {.raises: [Exception].} =
                  discard `routine`(c, a, ev)
              )
            ) or compiles(
              (
                proc(
                    c: var typeof(`ctx`), a: var typeof(`arg`), ev: var typeof(`event`)
                ) {.raises: [Exception].} =
                  discard `routine`(c, a, ev)
              )
            )
        else:
          quote do:
            compiles(
              (
                proc(
                    c: typeof(`ctx`), a: typeof(`arg`), ev: typeof(`event`)
                ) {.raises: [Exception].} =
                  `routine`(c, a, ev)
              )
            ) or compiles(
              (
                proc(
                    c: var typeof(`ctx`), a: var typeof(`arg`), ev: var typeof(`event`)
                ) {.raises: [Exception].} =
                  `routine`(c, a, ev)
              )
            )
      result.add quote do:
        when `fits` or `takesCurrent`:
          `openStop`
      continue
    # An enum has no subtype, so a hook of another machine needs no probe.
    let second = if types[1].kind == nnkVarTy: types[1][0] else: types[1]
    if impl.kind != nnkTemplateDef and impl[2].kind == nnkEmpty and
        not sameType(second, argType):
      continue
    let message = newLit(
      what & " expects event type `" & hookEvent.repr & "`, got `" &
        event.getTypeInst.repr & "`"
    )
    let refusal = nnkPragma.newTree(nnkExprColonExpr.newTree(ident"error", message))
    let stop = refusal.withPlace(impl)
    let unfitText = newLit(
      what & " takes this context and this event, but the call cannot use it. A guard " &
        "hook takes the context by value, `unhandled` takes the state by value, each " &
        "hook takes the event by value, and a hook with a `var` context needs a " &
        "mutable context variable (also check raises and hook body)"
    )
    let unfit =
      nnkPragma.newTree(nnkExprColonExpr.newTree(ident"error", unfitText)).withPlace(impl)
    # Guard with `sizeof(hookEvent)` so typeclasses (e.g. `A | B`) never turn the
    # probe lambda generic, while concrete `{.requiresInit.}` event types pass.
    let takes =
      if givesValue:
        quote do:
          compiles(sizeof(`hookEvent`)) and (
            compiles(
              (
                proc(
                    c: typeof(`ctx`), a: typeof(`arg`), ev: `hookEvent`
                ) {.raises: [Exception].} =
                  discard `routine`(c, a, ev)
              )
            ) or compiles(
              (
                proc(
                    c: var typeof(`ctx`), a: var typeof(`arg`), ev: var `hookEvent`
                ) {.raises: [Exception].} =
                  discard `routine`(c, a, ev)
              )
            )
          )
      else:
        quote do:
          compiles(sizeof(`hookEvent`)) and (
            compiles(
              (
                proc(
                    c: typeof(`ctx`), a: typeof(`arg`), ev: `hookEvent`
                ) {.raises: [Exception].} =
                  `routine`(c, a, ev)
              )
            ) or compiles(
              (
                proc(
                    c: var typeof(`ctx`), a: var typeof(`arg`), ev: var `hookEvent`
                ) {.raises: [Exception].} =
                  `routine`(c, a, ev)
              )
            )
          )
    result.add quote do:
      when `fits` or `takes`:
        when typeof(`event`) isnot `hookEvent`:
          `stop`
        else:
          `unfit`

macro refuseWrongHookEvent*(
    hooks: typed, ctx, arg, event: typed, hookName: static string, isGuard: static bool
): untyped =
  ## Fails compilation when a hand-written 3-argument `runEffect` or `holds`
  ## takes `(ctx, arg)` with a different event type instead of silently
  ## falling back to the 2-argument overload (`P01-09`).
  let role = if isGuard: "guard hook" else: "transition effect hook"
  otherEventChecks(hooks, ctx, arg, event, role & " `" & hookName & "`", isGuard)

macro refuseOtherUnhandled(hooks: typed, ctx, state, event: typed): untyped =
  ## The same for an `unhandled` hook in which `refuseUnfit` finds no fault.
  otherEventChecks(hooks, ctx, state, event, "`unhandled`", givesValue = false)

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
    if impl.kind notin {nnkProcDef, nnkFuncDef, nnkMethodDef, nnkTemplateDef}:
      continue
    let types = threeArgParamTypes(impl)
    if types.len != 3:
      continue
    let genericNames = genericNamesOf(impl)
    let hookCtx = if types[0].kind == nnkVarTy: types[0][0] else: types[0]
    let hookEffect = if types[1].kind == nnkVarTy: types[1][0] else: types[1]
    let argsFit = buildSignatureProbe(impl, hookCtx, hookEffect, ctx, effect)
    let hookEvent = if types[2].kind == nnkVarTy: types[2][0] else: types[2]
    if impl.kind != nnkTemplateDef and not isOpenParamType(hookEvent) and
        not mentionsAnyIdent(hookEvent, genericNames):
      checks.add quote do:
        (
          compiles(sizeof(`hookEvent`)) and (
            compiles(
              (
                proc(
                    c: typeof(`ctx`), e: typeof(`effect`), ev: `hookEvent`
                ) {.raises: [Exception].} =
                  `routine`(c, e, ev)
              )
            ) or compiles(
              (
                proc(
                    c: var typeof(`ctx`), e: typeof(`effect`), ev: `hookEvent`
                ) {.raises: [Exception].} =
                  `routine`(c, e, ev)
              )
            )
          )
        ) or (not compiles(sizeof(`hookEvent`)) and (`argsFit`))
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
      refuseOtherUnhandled(unhandled, ctx, state, event)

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
