## Context hook binding (`implement`) and binding-consistency checks.
##
## `implement` binds a machine (or machine type) to a context type by
## generating `holds`, `runEffect`, and optional `unhandled` hooks with
## `{.raises: [].}`. It has no dependency on `chronos`.
##
## ```nim
## implement turnstile(booth: Booth):
##   effect Alarm = echo "  alarm"
##   effect Thanks = inc booth.coins
## ```
##
## For async chronos drivers (activities, timers, lifecycle callbacks, and a
## real exported `proc newFoo*(...)` constructor), use `drive` from
## `fefsm/fsm_driver`.

import std/macros
import ./private/[hookgen, parts]

macro fefsmRefuse*(problem: static string, place: untyped) =
  if problem.len > 0:
    error(problem, place)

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

template fefsmCheckBinding*(problem: string, place: untyped) =
  ## Fails compilation at `place` if `problem` is non-empty and statically
  ## evaluable; otherwise raises `AssertionDefect` at runtime initialization.
  when compiles(static(problem)):
    fefsmRefuse(problem, place)
  else:
    let text = problem
    if text.len > 0:
      raiseAssert text

macro implementFor(
    machine: typed, context, eventArg: untyped, body: untyped
): untyped =
  let ctxName = ident($context[0])
  let ctxType = context[1]
  let place = newEmptyNode()
  place.copyLineInfo(machine)
  let isType = isMachineTypeDesc(machine)
  let args = machineArgs(machine)
  let (stateType, triggerType, guardType, effectType) = (args[0], args[1], args[2], args[3])
  let states = enumNames(args[0], machine)
  let guards = enumNames(args[2], machine)
  let effects = enumNames(args[3], machine)
  let machineName = machine.repr

  let withData = eventArg.kind == nnkExprColonExpr
  let eventParam = if withData: ident($eventArg[0]) else: ident"event"
  let eventType = if withData: eventArg[1] else: triggerType

  const reserved = ["state", "guard", "effect", "result"]
  if reserved.hasName($ctxName) or (not withData and ctxName.eqIdent("event")):
    error("`" & $ctxName & "` is reserved in `implement`; choose another context name", context[0])
  if withData and (reserved.hasName($eventParam) or eventParam.eqIdent($ctxName)):
    error("`" & $eventParam & "` is reserved or conflicts with context name", eventArg[0])

  var guardBranches, effectBranches: seq[HookBranch]
  var unhandledBody: NimNode

  proc bodyOf(line: NimNode): NimNode =
    if line[^1].kind != nnkStmtList:
      error("expected block or `= expression` for `" & $line[0] & "`", line)
    line[^1]

  proc nameOf(line: NimNode, what, example: string): (string, NimNode) =
    if line.len != 3 or line[1].kind != nnkIdent:
      let art = if what.len > 0 and what[0] in {'a', 'e', 'i', 'o', 'u'}: "an " else: "a "
      error("`" & $line[0] & "` expects " & art & what & " name, e.g. `" & example & "`", line[0])
    ($line[1], line[1])

  for raw in body:
    if raw.kind == nnkCommentStmt:
      continue
    if raw.kind == nnkDiscardStmt and raw[0].kind == nnkEmpty:
      continue
    let (line, _) = normalizeClause(raw)
    let head =
      if line.kind in {nnkCommand, nnkCall} and line[0].kind == nnkIdent: $line[0] else: ""
    case head
    of "guard":
      let (name, loc) = line.nameOf("guard", "guard Ready = expr")
      if not guards.hasName(name):
        error("`" & name & "` is not a guard of `" & machineName & "`", loc)
      for (other, _, _) in guardBranches:
        if other.eqIdent(name):
          error("duplicate binding for guard `" & name & "`", loc)
      guardBranches.add((name, bodyOf(line), loc))
    of "effect":
      let (name, loc) = line.nameOf("effect", "effect Beep = code")
      if not effects.hasName(name):
        error("`" & name & "` is not an effect of `" & machineName & "`", loc)
      for (other, _, _) in effectBranches:
        if other.eqIdent(name):
          error("duplicate binding for effect `" & name & "`", loc)
      effectBranches.add((name, bodyOf(line), loc))
    of "unhandled":
      if line.kind != nnkCall or line.len != 2 or line[1].kind != nnkStmtList:
        error("`unhandled` syntax is `unhandled:` or `unhandled = code`", line)
      if not unhandledBody.isNil:
        error("duplicate `unhandled` binding", line[0])
      unhandledBody = bodyOf(line)
      if givesState(unhandledBody, states, stateType):
        error(unhandledValueText, unhandledBody)
    else:
      error(
        "expected `guard`, `effect`, or `unhandled` in `implement` (use `drive` from `fefsm/fsm_driver` for activities and timers)",
        line,
      )

  result = newStmtList()
  if withData:
    result.add emitEventTypeCheck(eventType, eventArg, triggerType, machineName, bindSym"fefsmRefuse")
  result.add emitContextHooks(
    machine, ctxName, ctxType, eventParam, eventType,
    stateType, triggerType, guardType, effectType,
    machineName, guards, effects, guardBranches, effectBranches,
    unhandledBody, body, withData, isType, requireGcsafe = false,
    bindSym"fefsmCheckBinding", bindSym"eventEffectProblem", bindSym"fefsmNoValue",
  )
  result.placeExports(place)

macro implement*(head, body: untyped): untyped =
  ## Binds a machine (or machine type) to a context for standalone `step`/`start`
  ## execution:
  ##
  ## * `implement turnstile(booth: Booth):` — events are bare triggers (`event` in scope)
  ## * `implement door(hall: Hall, attempt: Attempt):` — events carry payload data
  ## * `implement FetchMachine(job: Job):` — binds to a parameterized machine type
  if head.kind notin {nnkCall, nnkObjConstr} or head.len notin {2, 3} or
      head[1].kind != nnkExprColonExpr or head[1][0].kind != nnkIdent or
      (head.len == 3 and (head[2].kind != nnkExprColonExpr or head[2][0].kind != nnkIdent)):
    error(
      "expected `implement machine(ctx: Type):` or `implement machine(ctx: Type, ev: EventType):`",
      head,
    )
  newCall(
    bindSym"implementFor",
    head[0],
    head[1],
    (if head.len == 3: head[2] else: newEmptyNode()),
    body,
  )
