## Shared compile-time clause normalizer and context-hook code generator used
## by both `implement` (`fefsm/fsm_implementation`) and `drive` (`fefsm/fsm_driver`).

import std/[macros, strutils]
import ../fsm_core
import ./parts

func timerProblem*[S, T, G, E](
    m: FsmMachine[S, T, G, E], states: set[S], trigger: T
): string =
  ## Validates a state timer emitting `trigger` in `states`. Returns `""` if valid.
  for state in states:
    if m.isFinal(state):
      return "state `" & $state & "` is final and has no visit, so this timer can never fire"
    if trigger notin m.accepts(state):
      return "timer emits `" & $trigger & "`, which state `" & $state & "` does not accept"
  ""

func regionTimerProblem*[S, T, G, E](
    m: FsmMachine[S, T, G, E], regionName: string, trigger: T
): string =
  ## Validates a region-scoped timer emitting `trigger` in `regionName`.
  let idx = m.regionIndex(regionName)
  if idx < 0:
    return "unknown region `" & regionName & "`"
  let states = m.regions[idx].states
  for state in states:
    if m.isFinal(state):
      return "region `" & regionName & "` contains final state `" & $state & "`"
    if trigger notin m.accepts(state):
      return "region timer emits `" & $trigger & "`, which state `" & $state &
        "` of region `" & regionName & "` does not accept"
  ""

func activityProblem*[S, T, G, E](m: FsmMachine[S, T, G, E], state: S): string =
  ## Validates an async activity attached to `state`.
  if m.isFinal(state):
    "state `" & $state & "` is final and has no visit, so this activity can never run"
  elif m.triggers(state) == {}:
    "state `" & $state & "` has no local triggers, so this activity cannot emit a valid event"
  else:
    ""

func eventEffectProblem*[S, T, G, E](m: FsmMachine[S, T, G, E], effect: E): string =
  ## Checks that an effect referencing the event payload is never attached to
  ## start, state entry/exit, or region entry/exit (which run without an event).
  if effect in m.lifecycleEffects():
    "effect `" & $effect &
      "` reads the event, so it cannot be used as a start, state, or region entry/exit effect"
  else:
    ""

type HookBranch* = tuple[name: string, code, loc: NimNode]

const unhandledValueText* =
  "`unhandled` must not return a value; unhandled events observe only and never change state"

macro fefsmRefuse*(problem: static string, place: untyped) =
  if problem.len > 0:
    error(problem, place)

func lastExpression*(n: NimNode): NimNode =
  result = n
  while result.kind in {nnkStmtList, nnkStmtListExpr} and result.len > 0:
    result = result[^1]

macro fefsmNoValue*(code: typed): untyped =
  if code.typeKind != ntyVoid:
    let place = newLit(0)
    place.copyLineInfo(lastExpression(code))
    let chkBlock = nnkBlockStmt.newTree(
      newEmptyNode(),
      newStmtList(code.copyNimTree, nnkDiscardStmt.newTree(newEmptyNode())),
    )
    return nnkWhenStmt.newTree(
      nnkElifBranch.newTree(newCall(bindSym"compiles", chkBlock), code),
      nnkElse.newTree(newCall(bindSym"fefsmRefuse", newLit(unhandledValueText), place)),
    )
  code

proc givesState*(n: NimNode, states: openArray[string], stateType: NimNode): bool =
  case n.kind
  of nnkStmtList, nnkStmtListExpr, nnkPar:
    n.len > 0 and givesState(n[^1], states, stateType)
  of nnkBlockStmt, nnkBlockExpr:
    n.len >= 2 and givesState(n[1], states, stateType)
  of nnkIdent:
    states.hasName($n) or n.eqIdent("state")
  of nnkDotExpr:
    n[0].kind == nnkIdent and n[0].eqIdent($stateType) and
      n[1].kind == nnkIdent and states.hasName($n[1])
  of nnkIfExpr, nnkIfStmt, nnkWhenStmt, nnkCaseStmt, nnkTryStmt:
    for i, branch in n:
      if n.kind == nnkTryStmt and i == 0:
        if givesState(branch, states, stateType):
          return true
      elif branch.kind in {
          nnkElifBranch, nnkElifExpr, nnkElse, nnkElseExpr, nnkOfBranch, nnkExceptBranch
      } and givesState(branch[^1], states, stateType):
        return true
    false
  else:
    false

proc placeExports*(n, place: NimNode) =
  if n.kind == nnkStmtList:
    for child in n:
      child.placeExports(place)
  elif n.kind in RoutineNodes and n[0].kind == nnkPostfix:
    n.copyLineInfo(place)
    n[0].copyLineInfo(place)
    for part in n[0]:
      part.copyLineInfo(place)

proc immutableType(t: NimNode): NimNode =
  if t.kind == nnkVarTy:
    t[0].copyNimTree
  else:
    t.copyNimTree

proc normalizeClause*(raw: NimNode): tuple[line: NimNode, oneLine: bool] =
  ## Normalizes single-line `=` clauses (`cmd a = expr`, `cmd a, b = expr`,
  ## `cmd(a, b) = expr`, `cmd = expr`) into uniform command/call AST nodes
  ## whose final child is an `nnkStmtList`.
  if raw.kind == nnkCommand and raw.len == 2 and raw[1].kind == nnkExprEqExpr:
    return (nnkCommand.newTree(raw[0], raw[1][0], newStmtList(raw[1][1])), true)
  if raw.kind == nnkCommand and raw.len == 3 and raw[2].kind == nnkExprEqExpr:
    return (
      nnkCommand.newTree(raw[0], raw[1], raw[2][0], newStmtList(raw[2][1])), true
    )
  if raw.kind == nnkAsgn and raw[0].kind == nnkCommand and raw[0].len == 2:
    return (nnkCommand.newTree(raw[0][0], raw[0][1], newStmtList(raw[1])), true)
  if raw.kind == nnkAsgn and raw[0].kind == nnkCommand and raw[0].len == 3:
    return (
      nnkCommand.newTree(raw[0][0], raw[0][1], raw[0][2], newStmtList(raw[1])), true
    )
  if raw.kind == nnkAsgn and raw[0].kind == nnkCall and raw[0].len >= 2:
    var call = copyNimNode(raw[0])
    for ch in raw[0]:
      call.add(ch)
    call.add(newStmtList(raw[1]))
    return (call, true)
  if raw.kind == nnkAsgn and raw[0].kind == nnkIdent:
    return (nnkCall.newTree(raw[0], newStmtList(raw[1])), true)
  (raw, false)

proc gcsafeCheck*(
    closure: NimNode, what, machineName: string, atNode: NimNode
): NimNode =
  ## Emits a compile-time `gcsafe` probe pointing directly at `atNode`.
  let message =
    what & " in `drive` for `" & machineName &
    "` is not gcsafe (drivers invoke callbacks from the chronos event loop)"
  let stop = nnkPragma.newTree(nnkExprColonExpr.newTree(ident"error", newLit(message)))
  var at = atNode
  while at.kind in {nnkStmtList, nnkStmtListExpr} and at.len > 0:
    at = at[0]
  let trusted = closure.copyNimTree
  trusted.body = nnkPragmaBlock.newTree(
    nnkPragma.newTree(nnkCast.newTree(newEmptyNode(), ident"gcsafe")), trusted.body
  )
  nnkWhenStmt.newTree(
    nnkElifBranch.newTree(
      infix(
        newCall(bindSym"compiles", nnkPar.newTree(trusted)),
        "and",
        prefix(newCall(bindSym"compiles", nnkPar.newTree(closure)), "not"),
      ),
      stop.withPlace(at),
    )
  )

proc emitEventTypeCheck*(
    eventType, eventArg, triggerType: NimNode,
    machineName: string,
    refuseSym: NimNode,
): NimNode =
  ## Verifies at compile time that payload `eventType` has a `.trigger` field
  ## matching `triggerType`. Works for `{.requiresInit.}` and `not nil` types.
  let message =
    "event type `" & eventType.repr & "` for `" & machineName &
    "` must have a `trigger` field of type `" & $triggerType & "`"
  let stop = newCall(refuseSym, newLit(message), eventArg[0])
  let evSym = genSym(nskParam, "ev")
  let hasField = nnkPar.newTree(
    nnkLambda.newTree(
      newEmptyNode(),
      newEmptyNode(),
      newEmptyNode(),
      nnkFormalParams.newTree(
        newEmptyNode(),
        nnkIdentDefs.newTree(evSym, eventType.copyNimTree, newEmptyNode()),
      ),
      newEmptyNode(),
      newEmptyNode(),
      newStmtList(nnkDiscardStmt.newTree(newDotExpr(evSym, ident"trigger"))),
    )
  )
  let evSym2 = genSym(nskParam, "ev")
  let rightType = nnkPar.newTree(
    nnkLambda.newTree(
      newEmptyNode(),
      newEmptyNode(),
      newEmptyNode(),
      nnkFormalParams.newTree(
        newEmptyNode(),
        nnkIdentDefs.newTree(evSym2, eventType.copyNimTree, newEmptyNode()),
      ),
      newEmptyNode(),
      newEmptyNode(),
      newStmtList(
        nnkWhenStmt.newTree(
          nnkElifBranch.newTree(
            infix(
              newCall(bindSym"typeof", newDotExpr(evSym2, ident"trigger")),
              "isnot",
              triggerType,
            ),
            nnkPragma.newTree(nnkExprColonExpr.newTree(ident"error", newLit("mismatch"))),
          )
        )
      ),
    )
  )
  nnkWhenStmt.newTree(
    nnkElifBranch.newTree(
      prefix(newCall(bindSym"compiles", hasField), "not"), stop
    ),
    nnkElifBranch.newTree(
      prefix(newCall(bindSym"compiles", rightType), "not"), stop.copyNimTree
    ),
  )

proc freshParamIdent(base: string, avoid: openArray[NimNode]): NimNode =
  var name = base
  while true:
    var clash = false
    for a in avoid:
      if a.kind in {nnkIdent, nnkSym} and eqIdent($a, name):
        clash = true
        break
    if not clash:
      return ident(name)
    name &= "_"

proc emitContextHooks*(
    machine, ctxName, ctxType, eventParam, eventType: NimNode,
    stateType, triggerType, guardType, effectType: NimNode,
    machineName: string,
    guards, effects: openArray[string],
    guardBranches, effectBranches: openArray[HookBranch],
    unhandledBody, bodyLoc: NimNode,
    withData, isType, requireGcsafe: bool,
    checkBindingSym, eventEffectProblemSym, noValueSym: NimNode,
): NimNode =
  ## Checks guard/effect completeness and emits `holds*`, 2-arg and optional
  ## 3-arg `runEffect*`, and optional `unhandled*` hooks.
  var missing: seq[string]
  for g in guards:
    var bound = false
    for (name, _, _) in guardBranches:
      if name.eqIdent(g):
        bound = true
    if not bound:
      missing.add("guard " & g)
  for e in effects:
    var bound = false
    for (name, _, _) in effectBranches:
      if name.eqIdent(e):
        bound = true
    if not bound:
      missing.add("effect " & e)
  if missing.len > 0:
    error("missing bindings for `" & machineName & "`: " & missing.join(", "), bodyLoc)

  let stateParam = ident"state"
  result = newStmtList()

  if guards.len > 0:
    let guardCtxType = immutableType(ctxType)
    if requireGcsafe:
      for (name, code, _) in guardBranches:
        let checked = code.copyNimTree
        let chkGuard = genSym(nskParam, "guard")
        result.add gcsafeCheck(
          quote do:
            proc(
                `ctxName`: `guardCtxType`, `chkGuard`: `guardType`, `eventParam`: `eventType`
            ): bool {.gcsafe.} =
              `checked`,
          "guard `" & name & "`",
          machineName,
          code,
        )
    let guardParam = genSym(nskParam, "guard")
    let helperDecls = newStmtList()
    let caseStmt = nnkCaseStmt.newTree(guardParam)
    proc stripTrailingComments(body: NimNode): NimNode =
      result = body.copyNimTree
      if result.kind == nnkStmtList:
        while result.len > 0 and result[^1].kind == nnkCommentStmt:
          result.del(result.len - 1)
    for (name, code, _) in guardBranches:
      let helperSym = genSym(nskProc, "guard_" & name)
      let helperBody = stripTrailingComments(code)
      if requireGcsafe:
        helperDecls.add quote do:
          proc `helperSym`(
              `ctxName`: `guardCtxType`, `eventParam`: `eventType`
          ): bool {.inline, gcsafe, raises: [].} =
            `helperBody`
      else:
        helperDecls.add quote do:
          proc `helperSym`(
              `ctxName`: `guardCtxType`, `eventParam`: `eventType`
          ): bool {.inline, raises: [].} =
            `helperBody`
      let callExpr = newCall(helperSym, ctxName, eventParam)
      callExpr.copyLineInfo(code)
      caseStmt.add(
        nnkOfBranch.newTree(newDotExpr(guardType, ident(name)), callExpr)
      )
    let returnCase = nnkReturnStmt.newTree(caseStmt)
    if requireGcsafe:
      result.add quote do:
        proc holds*(
            `ctxName`: `guardCtxType`, `guardParam`: `guardType`, `eventParam`: `eventType`
        ): bool {.gcsafe, raises: [].} =
          `helperDecls`
          `returnCase`
    else:
      result.add quote do:
        proc holds*(
            `ctxName`: `guardCtxType`, `guardParam`: `guardType`, `eventParam`: `eventType`
        ): bool {.raises: [].} =
          `helperDecls`
          `returnCase`

  if effects.len > 0:
    let effectParam2 = genSym(nskParam, "effect")
    let effectParam3 = freshParamIdent("fefsmEffect", [ctxName, eventParam])
    let case3 = nnkCaseStmt.newTree(effectParam3)
    let case2 = nnkCaseStmt.newTree(effectParam2)
    var anyReadsEvent = false
    for (name, code, loc) in effectBranches:
      if requireGcsafe:
        let checked = code.copyNimTree
        let chkEffect = genSym(nskParam, "effect")
        result.add gcsafeCheck(
          quote do:
            proc(
                `ctxName`: `ctxType`, `chkEffect`: `effectType`, `eventParam`: `eventType`
            ) {.gcsafe.} =
              `checked`,
          "effect `" & name & "`",
          machineName,
          code,
        )
      let efSym = newDotExpr(effectType, ident(name))
      case3.add(nnkOfBranch.newTree(efSym, code))
      if usesIdent(code, $eventParam):
        anyReadsEvent = true
        if not isType:
          result.add newCall(
            checkBindingSym,
            newCall(eventEffectProblemSym, machine, efSym.copyNimTree),
            loc,
          )
        let msg = newLit(
          "effect `" & name &
            "` reads the event `" & eventType.repr &
            "` and cannot run as a state, region, or start effect"
        )
        case2.add(
          nnkOfBranch.newTree(
            efSym.copyNimTree,
            newStmtList(newCall(bindSym"raiseAssert", msg)),
          )
        )
      else:
        case2.add(nnkOfBranch.newTree(efSym.copyNimTree, code.copyNimTree))

    if withData or anyReadsEvent:
      let plainCtxType = immutableType(ctxType)
      result.add quote do:
        template fefsmEventType*(
            _: typedesc[`plainCtxType`], _: typedesc[`effectType`]
        ): typedesc =
          `eventType`

    # Forward-declare 3-arg `runEffect` and `unhandled` before emitting bodies
    # so an effect that steps a peer instance of the same machine sees every hook.
    if anyReadsEvent or withData:
      if requireGcsafe:
        result.add quote do:
          proc runEffect*(
              `ctxName`: `ctxType`, `effectParam3`: `effectType`, `eventParam`: `eventType`
          ) {.gcsafe, raises: [].}
      else:
        result.add quote do:
          proc runEffect*(
              `ctxName`: `ctxType`, `effectParam3`: `effectType`, `eventParam`: `eventType`
          ) {.raises: [].}
    if not unhandledBody.isNil:
      if requireGcsafe:
        result.add quote do:
          proc unhandled*(
              `ctxName`: `ctxType`, `stateParam`: `stateType`, `eventParam`: `eventType`
          ) {.gcsafe, raises: [].}
      else:
        result.add quote do:
          proc unhandled*(
              `ctxName`: `ctxType`, `stateParam`: `stateType`, `eventParam`: `eventType`
          ) {.raises: [].}

    if requireGcsafe:
      result.add quote do:
        proc runEffect*(
            `ctxName`: `ctxType`, `effectParam2`: `effectType`
        ) {.gcsafe, raises: [].} =
          `case2`
      if anyReadsEvent or withData:
        result.add quote do:
          proc runEffect*(
              `ctxName`: `ctxType`, `effectParam3`: `effectType`, `eventParam`: `eventType`
          ) {.gcsafe, raises: [].} =
            `case3`
    else:
      result.add quote do:
        proc runEffect*(
            `ctxName`: `ctxType`, `effectParam2`: `effectType`
        ) {.raises: [].} =
          `case2`
      if anyReadsEvent or withData:
        result.add quote do:
          proc runEffect*(
              `ctxName`: `ctxType`, `effectParam3`: `effectType`, `eventParam`: `eventType`
          ) {.raises: [].} =
            `case3`

  if not unhandledBody.isNil:
    if requireGcsafe:
      let checked = unhandledBody.copyNimTree
      result.add gcsafeCheck(
        quote do:
          proc(
              `ctxName`: `ctxType`, `stateParam`: `stateType`, `eventParam`: `eventType`
          ) {.gcsafe.} =
            `checked`,
        "`unhandled`",
        machineName,
        unhandledBody,
      )
    let code = newCall(noValueSym, unhandledBody)
    if requireGcsafe:
      result.add quote do:
        proc unhandled*(
            `ctxName`: `ctxType`, `stateParam`: `stateType`, `eventParam`: `eventType`
        ) {.gcsafe, raises: [].} =
          `code`
    else:
      result.add quote do:
        proc unhandled*(
            `ctxName`: `ctxType`, `stateParam`: `stateType`, `eventParam`: `eventType`
        ) {.raises: [].} =
          `code`
