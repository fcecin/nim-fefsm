## The code generator of `drive`: the parser of the block, and the emitters of
## the activity procs, the timers, the callbacks and the driver constructor.
## `fefsm/fsm_driver` has the macro and the run-time side.
##
## Invariants:
## * `parseDrive` reads the whole block into a `DriveSpec` before `emitDrive`
##   makes any code. The first error ends the macro, so the order of the checks
##   decides which message a wrong block gives.
## * `fefsm/fsm_driver` imports this module, so the symbols of that module come
##   in as bound symbols in `DriveSyms`. Each other symbol is bound here, so a
##   module that imports only `drive` needs no other name.
## * The code of the user goes into procs of the module of the user, so it can
##   use the private names there. The hooks, the activities and the callbacks
##   take the context from `FsmLiveBox` and not from the driver, because a
##   callback that holds its driver is a reference cycle.
## * Each delay and each event of a timer is evaluated one time, when a driver
##   is constructed. A deadline (`at`) is evaluated when a visit opens.
## * A check runs when the module compiles if the machine is a constant, and
##   when a driver is constructed if it is not.

import std/macros
import chronos/[asyncloop, timer]
import ../fsm_core
import ./[hookgen, identuse, nodes, parts, scheduler, shared, subsets]

const constructorPrefix* = "new" ## `drive send(...)` declares `newSend`.

# --- Validators and conversions that the generated code calls -------------------

func timerStatesProblem*[S, T, G, E](
    m: FsmMachine[S, T, G, E], states: set[S]
): string =
  ## Validates only the target states of a state timer (independent of its trigger).
  for state in setMembers(states):
    if fsm_core.isFinal(m, state):
      return "state `" & system.`$`(state) &
        "` is final and has no visit, so this timer can never fire"
  ""

func timerProblem*[S, T, G, E](
    m: FsmMachine[S, T, G, E], states: set[S], trigger: T
): string =
  ## Validates a state timer emitting `trigger` in `states`. Returns `""` if valid.
  for state in setMembers(states):
    if fsm_core.isFinal(m, state):
      return "state `" & system.`$`(state) &
        "` is final and has no visit, so this timer can never fire"
    if not has(fsm_core.accepts(m, state), trigger):
      return "timer emits `" & system.`$`(trigger) & "`, which state `" &
        system.`$`(state) & "` does not accept"
  ""

func unknownGroupText*[S, T, G, E](m: FsmMachine[S, T, G, E], name: string): string =
  ## The message for a group name that `m` does not have, with the names it has.
  result = "unknown group `" & name & "`"
  let groups = fsm_core.groups(m)
  for i, group in system.pairs(groups):
    system.add(result, (if i == 0: " (groups: " else: ", ") & group.name)
  if system.len(groups) > 0:
    system.add(result, ")")

func groupSubjectProblem*[S, T, G, E](
    m: FsmMachine[S, T, G, E], groupName: string
): string =
  ## Validates only the group name and final-state membership of a group timer.
  let idx = fsm_core.groupIndex(m, groupName)
  if idx < 0:
    return drivegen.unknownGroupText(m, groupName)
  for state in setMembers(fsm_core.groups(m)[idx].states):
    if fsm_core.isFinal(m, state):
      return "group `" & groupName & "` contains final state `" & system.`$`(state) & "`"
  ""

func groupTimerProblem*[S, T, G, E](
    m: FsmMachine[S, T, G, E], groupName: string, trigger: T
): string =
  ## Validates a group timer emitting `trigger` in `groupName`.
  let idx = fsm_core.groupIndex(m, groupName)
  if idx < 0:
    return drivegen.unknownGroupText(m, groupName)
  let states = fsm_core.groups(m)[idx].states
  for state in setMembers(states):
    if fsm_core.isFinal(m, state):
      return "group `" & groupName & "` contains final state `" & system.`$`(state) & "`"
    if not has(fsm_core.accepts(m, state), trigger):
      return "group timer emits `" & system.`$`(trigger) & "`, which state `" &
        system.`$`(state) & "` of group `" & groupName & "` does not accept"
  ""

func groupInStateTimer*[S, T, G, E](
    m: FsmMachine[S, T, G, E], name, clause: string
): string =
  ## Refuses the name of a group in `after` and `at`. The group has a set of
  ## states with its name, so the clause would compile and give each state a timer
  ## of its own, which starts again at each move inside the group.
  if fsm_core.groupIndex(m, name) < 0:
    ""
  else:
    "`" & name & "` is a group; write `" & clause & "Group " & name &
      ", ...` for one timer over the group, or `" & clause &
      " {State, ...}, ...` for one in each state"

func activityProblem*[S, T, G, E](m: FsmMachine[S, T, G, E], state: S): string =
  ## Validates an async activity attached to `state`.
  if fsm_core.isFinal(m, state):
    "state `" & system.`$`(state) &
      "` is final and has no visit, so this activity can never run"
  elif setEmpty(fsm_core.triggers(m, state)):
    "state `" & system.`$`(state) &
      "` has no local triggers, so this activity cannot emit a valid event"
  else:
    ""

{.push raises: [].}

func checkBindingRuntime*(problem: string) =
  if problem.len > 0:
    raiseAssert problem

func asTimerStates*[S: enum](state: S): set[S] {.inline.} =
  {state}

func asTimerStates*[S: enum](states: set[S]): set[S] {.inline.} =
  states

func asTimerEvent*[Ev, V](val: V, _: typedesc[Ev]): Ev {.inline.} =
  when V is Ev:
    val
  elif Ev is tuple:
    result.trigger = val
  else:
    Ev(trigger: val)

func asTimerTrigger*[Ev, T](val: Ev, _: typedesc[T]): T {.inline.} =
  when Ev is T:
    val
  else:
    val.trigger

{.pop.}

# --- What a `drive` block says ----------------------------------------------------

type
  DriveSyms* = object
    ## Symbols of `fefsm/fsm_driver`, bound there.
    driverType*: NimNode ## `FsmDriver`
    handoffMode*: NimNode ## `FsmHandoffMode`
    clockType*: NimNode ## `FsmClock`
    newDriver*: NimNode ## `newFsmDriver`
    liveCtxBox*: NimNode ## `fefsmLiveCtxBox`
    activityStates*: NimNode ## `fefsmActivityStates`
    after*, at*, afterGroup*, atGroup*: NimNode

  MachineForm = enum
    ## What the head names. It decides when a check can read the machine.
    mfConst ## A constant: a check can read it when the module compiles.
    mfLet ## A `let`: each driver shares one machine, made when the module starts.
    mfVar ## A `var` or an expression: each construction of a driver reads it.
    mfType ## A machine type: the caller gives a machine to the constructor.

  ActivityClause = object
    state: string
    code: NimNode
    oneLine: bool ## `activity State = future`; a block is the body of an `async` proc.
    place: NimNode
    routine: NimNode ## The name of the generated proc.

  TimerKind = enum
    tkAfter = "after"
    tkAt = "at"

  TimerClause = object
    ## `after states, time, trigger` or `at states, time, trigger`, and the same
    ## with `afterGroup` and `atGroup` and the name of a group.
    kind: TimerKind
    isGroup: bool
    subject: NimNode ## A state or a set of states, or a string literal: the group.
    time: NimNode ## The delay or the deadline.
    trigger, place: NimNode

  CallbackKind = enum
    ## The callback clauses, in the order in which the constructor sets them.
    cbOnStep = "onStep"
    cbOnDrop = "onDrop"
    cbOnPause = "onPause"
    cbOnResume = "onResume"
    cbOnClose = "onClose"
    cbOnAbort = "onAbort"
    cbOnInvalidEvent = "onInvalidEvent"
    cbOnHandoffStall = "onHandoffStall"

  CallbackClause = object
    params: NimNode ## The formal parameters of the callback.
    body: NimNode ## `nil` when the block has no such clause.

  DriveSpec* = object
    ## A parsed `drive` block, and the names that the generated code shares.
    target: HookTarget
    form: MachineForm
    constructor: string
    syms: DriveSyms
    clauses: HookClauses
    externalHooks: NimNode ## The `hooks external` line, or `nil`.
    handoff: NimNode ## The value of the `handoff` line, or `nil`.
    activities: seq[ActivityClause]
    timers: seq[TimerClause]
    callbacks: array[CallbackKind, CallbackClause]
    driver: NimNode ## The driver, which the code of the user can name.
    sharedMachine: NimNode
      ## The shared machine that the wiring of a driver reads: the `let` of the
      ## module for `mfConst` and `mfLet`, a parameter for `mfVar` and `mfType`.
    liveBox: NimNode ## The heap cell that holds the context of the driver.

func isBuiltPerDriver(form: MachineForm): bool =
  ## True when the machine is known only in the constructor of a driver.
  form in {mfVar, mfType}

func machineForm(target: HookTarget): MachineForm =
  if target.isType:
    mfType
  elif target.machine.kind == nnkSym and target.machine.symKind == nskConst:
    mfConst
  elif target.machine.kind == nnkSym and target.machine.symKind == nskLet:
    mfLet
  else:
    mfVar

proc driverTypeOf(spec: DriveSpec): NimNode =
  let target = spec.target
  nnkBracketExpr.newTree(
    spec.syms.driverType, target.stateType, target.triggerType, target.guardType,
    target.effectType, target.ctxType, target.eventType,
  )

proc overMachineTypes(generic: NimNode, target: HookTarget): NimNode =
  ## `generic[State, Trigger, Guard, Effect]`
  nnkBracketExpr.newTree(
    generic, target.stateType, target.triggerType, target.guardType, target.effectType
  )

proc machineValue(spec: DriveSpec): NimNode =
  ## The machine, as the code that wires a driver reads it.
  if spec.form == mfConst:
    spec.target.machine.copyNimTree
  else:
    newCall(bindSym"machineOf", spec.sharedMachine)

# --- The parser of the block ------------------------------------------------------

proc once(earlier, line: NimNode) =
  ## Stops at `line` when a clause of the same kind came before it.
  if not earlier.isNil:
    error("duplicate `" & $line[0] & "` line in `drive`", line[0])

func hasParams(line: NimNode, count: int): bool =
  ## True when `count` names stand between the keyword of a clause and its body.
  if line.len != count + 2:
    return false
  for i in 1 .. count:
    if line[i].kind != nnkIdent:
      return false
  true

proc addActivity(spec: var DriveSpec, line: NimNode, oneLine: bool) =
  let (state, place) = line.clauseName("state", "activity Asking = future")
  if not spec.target.states.hasName(state):
    error("`" & state & "` is not a state of `" & spec.target.machineName & "`", place)
  for other in spec.activities:
    if other.state.eqIdent(state):
      error("duplicate `activity` for state `" & state & "`", place)
  spec.activities.add(
    ActivityClause(
      state: state,
      code: clauseBody(line),
      oneLine: oneLine,
      place: place,
      routine: genSym(nskProc, "activity" & state),
    )
  )

proc addTimer(spec: var DriveSpec, kind: TimerKind, isGroup: bool, line: NimNode) =
  ## Reads a timer clause. The name of a group stands with or without quotes.
  let head = $kind & (if isGroup: "Group" else: "")
  if line.len != 4:
    let what = if isGroup: "groupName" else: "StateOrSet"
    let time = if kind == tkAt: "deadline" else: "delay"
    error("`" & head & "` syntax is `" & head & " " & what & ", " & time & ", Trigger`", line)
  var subject = line[1]
  if isGroup and subject.kind != nnkStrLit:
    if subject.kind != nnkIdent:
      error("`" & head & "` expects the name of a group", subject)
    subject = newLit(subject.strVal).withPlace(subject)
  elif not isGroup and subject.kind == nnkStrLit:
    error(
      "`" & head & "` expects a state or a set of states; name a group with `" & head &
        "Group " & subject.repr & ", ...`",
      subject,
    )
  spec.timers.add(
    TimerClause(
      kind: kind, isGroup: isGroup, subject: subject, time: line[2], trigger: line[3],
      place: line[0],
    )
  )

proc setCallback(spec: var DriveSpec, kind: CallbackKind, line: NimNode) =
  ## Reads a callback clause. `onPause`, `onResume` and `onClose` always get the
  ## state. A clause that does not name it, such as `onPause:`, ignores it.
  once(spec.callbacks[kind].body, line)
  let stateType = spec.target.stateType
  let eventType = spec.target.eventType
  let firedType = overMachineTypes(bindSym"FsmFiredTransition", spec.target)
  var callback =
    CallbackClause(params: nnkFormalParams.newTree(newEmptyNode()))
  case kind
  of cbOnStep:
    if line.hasParams(1):
      callback.params.add(
        newIdentDefs(genSym(nskParam, "fefsmEv"), eventType),
        newIdentDefs(line[1], firedType),
      )
    elif line.hasParams(2):
      callback.params.add(
        newIdentDefs(line[1], eventType), newIdentDefs(line[2], firedType)
      )
    else:
      error("expected `onStep fired:` or `onStep(ev, fired):`", line)
  of cbOnDrop:
    if not line.hasParams(1):
      error("expected `onDrop ev:`", line)
    callback.params.add(newIdentDefs(line[1], eventType))
  of cbOnAbort:
    if not line.hasParams(1):
      error("expected `onAbort state:`", line)
    callback.params.add(newIdentDefs(line[1], stateType))
  of cbOnHandoffStall:
    if not line.hasParams(2):
      error("expected `onHandoffStall(state, endingCount):`", line)
    callback.params.add(newIdentDefs(line[1], stateType), newIdentDefs(line[2], bindSym"int"))
  of cbOnInvalidEvent:
    if not line.hasParams(2):
      error("expected `onInvalidEvent(state, ev):`", line)
    callback.params.add(
      newIdentDefs(line[1], stateType), newIdentDefs(line[2], eventType)
    )
  of cbOnPause, cbOnResume, cbOnClose:
    if line.hasParams(1) and line[2].kind == nnkStmtList:
      callback.params.add(newIdentDefs(line[1], stateType))
    elif line.kind == nnkCall and line.len == 2 and line[1].kind == nnkStmtList:
      callback.params.add(newIdentDefs(genSym(nskParam, "fefsmState"), stateType))
    else:
      let hook = $kind
      error(
        "expected `" & hook & ":`, `" & hook & " = code`, `" & hook & " state:`, or `" &
          hook & " state = code`",
        line,
      )
  callback.body = clauseBody(line)
  spec.callbacks[kind] = callback

proc refuseOldClause(line: NimNode) =
  ## Stops at a clause that had another name before 2.0.0.
  let advice =
    case line.clauseHead
    of "afterRegion", "atRegion": "use `afterGroup` / `atGroup` in 2.0.0"
    of "onStop": "use `onPause` in 2.0.0, and `onClose` for the end of the driver"
    else: return
  error("`" & line.clauseHead & "` was renamed; " & advice, line)

proc parseClause(spec: var DriveSpec, line: NimNode, oneLine: bool) =
  let head = line.clauseHead
  case head
  of "hooks":
    if line.len != 2 or not line[1].eqIdent("external"):
      error("expected `hooks external`", line)
    if not spec.externalHooks.isNil:
      error("duplicate `hooks external` line in `drive`", line)
    spec.externalHooks = line
  of "handoff":
    if line.len != 2 or line[1].kind != nnkIdent or
        not (line[1].eqIdent("Sequential") or line[1].eqIdent("Concurrent")):
      error("expected `handoff Sequential` or `handoff Concurrent`", line)
    once(spec.handoff, line)
    spec.handoff = newDotExpr(spec.syms.handoffMode, ident($line[1])).withPlace(line[1])
  of "guard":
    spec.clauses.addGuardClause(spec.target, line)
  of "effect":
    spec.clauses.addEffectClause(spec.target, line)
  of "unhandled":
    if line.kind != nnkCall or line.len != 2 or line[1].kind != nnkStmtList:
      error("expected `" & head & ":` or `" & head & " = code`", line)
    once(spec.clauses.unhandled, line)
    spec.clauses.setUnhandledClause(spec.target, line)
  of "activity":
    spec.addActivity(line, oneLine)
  of "after", "afterGroup":
    spec.addTimer(tkAfter, isGroup = head == "afterGroup", line)
  of "at", "atGroup":
    spec.addTimer(tkAt, isGroup = head == "atGroup", line)
  of "onStep":
    spec.setCallback(cbOnStep, line)
  of "onDrop":
    spec.setCallback(cbOnDrop, line)
  of "onPause":
    spec.setCallback(cbOnPause, line)
  of "onResume":
    spec.setCallback(cbOnResume, line)
  of "onClose":
    spec.setCallback(cbOnClose, line)
  of "onAbort":
    spec.setCallback(cbOnAbort, line)
  of "onHandoffStall":
    spec.setCallback(cbOnHandoffStall, line)
  of "onInvalidEvent":
    spec.setCallback(cbOnInvalidEvent, line)
  else:
    refuseOldClause(line)
    error(
      "expected `guard`, `effect`, `activity`, `after`, `at`, `afterGroup`, `atGroup`, `onStep`, `onDrop`, `onPause`, `onResume`, `onClose`, `onAbort`, `onInvalidEvent`, `onHandoffStall`, `unhandled`, `handoff`, or `hooks external`",
      line,
    )

proc parseDrive*(
    target: HookTarget, constructor: string, body: NimNode, syms: DriveSyms
): DriveSpec =
  ## Reads the block of a `drive` that declares the proc `constructor`.
  result = DriveSpec(
    target: target,
    constructor: constructor,
    syms: syms,
    driver: ident"driver",
    liveBox: genSym(nskLet, "liveBox"),
  )
  for raw in body:
    if raw.isBlankClause:
      continue
    let (line, oneLine) = normalizeClause(raw)
    result.parseClause(line, oneLine)
  let clauses = result.clauses
  if not result.externalHooks.isNil and
      (clauses.guards.len > 0 or clauses.effects.len > 0 or not clauses.unhandled.isNil):
    error(
      "`hooks external` cannot be combined with inline `guard`, `effect`, or `unhandled` clauses in `drive`",
      result.externalHooks,
    )
  # The compiler gives a new node the place of the node whose `kind` was read
  # last. This read comes after the block, so that place is the head.
  result.form = machineForm(target)
  result.sharedMachine =
    if result.form.isBuiltPerDriver:
      genSym(nskParam, "fefsmInitShared")
    else:
      genSym(nskLet, "shared" & constructor)

# --- Shared parts of the generated code -------------------------------------------

proc callbackProc(params, code: NimNode): NimNode =
  ## `proc(params) {.gcsafe, raises: [].} = code`, the form of each closure that
  ## the event loop calls.
  result = quote:
    proc() {.gcsafe, raises: [].} =
      `code`
  result.params = params.copyNimTree

proc withLiveCtx(spec: DriveSpec, body: NimNode): NimNode =
  ## Runs `body` with the context that the driver holds now. A hook that takes the
  ## context as `var` can replace it, also when it is a `ref`. So a closure reads it
  ## from the live cell, and not from the parameter of the constructor.
  let ctxName = spec.target.ctxName
  let held = newDotExpr(spec.liveBox, ident"value")
  quote:
    let `ctxName` {.used.} = `held`
    `body`

proc runtimeCheck(problem: NimNode): NimNode =
  ## Stops the construction of a driver when `problem` gives a text.
  newCall(bindSym"checkBindingRuntime", problem)

# --- Activities -------------------------------------------------------------------

proc activityFuture(spec: DriveSpec): NimNode =
  ## `Raising(Future[Event], [CancelledError])`
  newCall(
    bindSym"Raising",
    nnkBracketExpr.newTree(bindSym"Future", spec.target.eventType),
    nnkBracket.newTree(bindSym"CancelledError"),
  )

proc emitActivityProc(spec: DriveSpec, activity: ActivityClause): NimNode =
  ## The proc of one activity. Both forms see the context and nothing else.
  let ctxName = spec.target.ctxName
  let ctxType = spec.target.ctxType
  let routine = activity.routine
  let code = activity.code
  if activity.oneLine:
    let future = spec.activityFuture
    let probe = gcsafeCheck(
      callbackProc(nnkFormalParams.newTree(future), code.copyNimTree),
      "activity `" & activity.state & "`",
      spec.target.machineName,
      code,
    )
    return quote do:
      proc `routine`(`ctxName`: `ctxType`): `future` {.gcsafe, raises: [].} =
        `probe`
        return `code`
  let raisesCancelled = nnkTupleConstr.newTree(
    nnkExprColonExpr.newTree(
      ident"raises", nnkBracket.newTree(bindSym"CancelledError")
    )
  )
  result = nnkProcDef.newTree(
    routine,
    newEmptyNode(),
    newEmptyNode(),
    nnkFormalParams.newTree(
      nnkBracketExpr.newTree(bindSym"Future", spec.target.eventType),
      newIdentDefs(ctxName, ctxType),
    ),
    nnkPragma.newTree(nnkExprColonExpr.newTree(bindSym"async", raisesCancelled)),
    newEmptyNode(),
    code,
  )
  result.copyLineInfo(activity.place)

proc activityCheck(spec: DriveSpec, activity: ActivityClause): NimNode =
  ## Checks that a visit of the state can run the activity and take its result.
  let state = newDotExpr(spec.target.stateType, ident(activity.state))
  let problemOf = bindSym"activityProblem"
  case spec.form
  of mfConst, mfLet:
    newCall(
      bindSym"fefsmCheckBinding",
      newCall(problemOf, spec.target.machine.copyNimTree, state),
      activity.place,
    )
  of mfVar:
    runtimeCheck(newCall(problemOf, spec.machineValue, state))
  of mfType:
    # A machine of the type can leave the state out.
    let isPart =
      newCall(bindSym"has", newCall(bindSym"states", spec.machineValue), state)
    let check = runtimeCheck(newCall(problemOf, spec.machineValue, state.copyNimTree))
    quote:
      if `isPart`:
        `check`

proc emitActivityDispatch(spec: DriveSpec): NimNode =
  ## Sets the `activity` of the driver to a proc that starts the activity of a state.
  let stateParam = ident"state"
  let dispatch = nnkCaseStmt.newTree(stateParam)
  let covered = nnkCurly.newTree()
  for activity in spec.activities:
    let stNode = newDotExpr(spec.target.stateType, ident(activity.state))
    covered.add(stNode)
    let start = newCall(activity.routine, spec.target.ctxName)
    dispatch.add(
      nnkOfBranch.newTree(
        stNode.copyNimTree,
        newStmtList(nnkReturnStmt.newTree(start)),
      )
    )
  dispatch.add(nnkElse.newTree(newStmtList(nnkReturnStmt.newTree(newNilLit()))))
  let routine = genSym(nskProc, "dispatchActivity")
  let stateType = spec.target.stateType
  let future = spec.activityFuture
  let body = spec.withLiveCtx(dispatch)
  let driver = spec.driver
  let declare = newCall(spec.syms.activityStates, driver, covered)
  quote:
    proc `routine`(`stateParam`: `stateType`): `future` {.gcsafe, raises: [].} =
      `body`
    `driver`.activity = `routine`
    `declare`

# --- Timers -----------------------------------------------------------------------

type TimerCode = object
  ## The parts of a timer that its check and its registration share.
  timer: TimerClause
  event: NimNode ## The event expression.
  eventVar: NimNode ## The `let` that holds its value.
  time: NimNode ## The delay, or the proc that gives the deadline.
  register: NimNode ## The proc of the driver that takes the timer.
  problemOf: NimNode ## The func that validates the subject and the trigger.

proc timerCode(spec: DriveSpec, timer: TimerClause): TimerCode =
  let target = spec.target
  let trigger = qualified(timer.trigger, target.triggers, target.triggerType)
  TimerCode(
    timer: timer,
    event:
      if target.withData:
        newCall(bindSym"asTimerEvent", trigger, target.eventType)
      else:
        trigger,
    eventVar: genSym(nskLet, "timerEv"),
    time:
      case timer.kind
      of tkAfter:
        # Wrap in a block so locals in a delay expression cannot hide the context
        # or collide with later timer clauses.
        newBlockStmt(timer.time.copyNimTree)
      of tkAt:
        callbackProc(
          nnkFormalParams.newTree(bindSym"Moment"),
          spec.withLiveCtx(newBlockStmt(timer.time.copyNimTree)),
        ),
    register:
      case timer.kind
      of tkAfter:
        if timer.isGroup: spec.syms.afterGroup else: spec.syms.after
      of tkAt:
        if timer.isGroup: spec.syms.atGroup else: spec.syms.at,
    problemOf:
      if timer.isGroup: bindSym"groupTimerProblem" else: bindSym"timerProblem",
  )

proc triggerOf(spec: DriveSpec, event: NimNode): NimNode =
  ## The trigger of an event expression.
  if spec.target.withData:
    newCall(bindSym"asTimerTrigger", event.copyNimTree, spec.target.triggerType)
  else:
    event.copyNimTree

proc checkCode(
    spec: DriveSpec,
    problem, staticProblem, place: NimNode,
    staticSubjectProblem: NimNode = nil,
): NimNode =
  ## Stops the construction of a driver when `problem` gives a text. For a
  ## constant machine the compiler stops instead, at `place`, if `staticProblem`,
  ## the same problem without the locals of the constructor, is constant too.
  ## When `staticProblem` depends on the context (e.g. a payload event reading
  ## it), an optional `staticSubjectProblem` still checks the subject statically.
  let check = runtimeCheck(problem)
  if spec.form != mfConst:
    return check
  let refusal = newCall(bindSym"fefsmRefuse", staticProblem.copyNimTree, place)
  if staticSubjectProblem.isNil:
    return quote:
      when compiles(static(`staticProblem`)):
        `refusal`
      else:
        `check`
  let subjectRefusal =
    newCall(bindSym"fefsmRefuse", staticSubjectProblem.copyNimTree, place)
  quote:
    when compiles(static(`staticProblem`)):
      `refusal`
    else:
      when compiles(static(`staticSubjectProblem`)):
        `subjectRefusal`
      `check`

proc armTimer(spec: DriveSpec, code: TimerCode, subject, staticSubject: NimNode): NimNode =
  ## Evaluates the event one time, checks the timer, and gives it to the driver.
  let event = newBlockStmt(code.event.copyNimTree)
  let eventVar = code.eventVar
  let subjectCheck =
    if code.timer.isGroup:
      newCall(bindSym"groupSubjectProblem", spec.machineValue, staticSubject.copyNimTree)
    else:
      newCall(bindSym"timerStatesProblem", spec.machineValue, staticSubject.copyNimTree)
  let check = spec.checkCode(
    newCall(code.problemOf, spec.machineValue, subject, spec.triggerOf(eventVar)),
    newCall(
      code.problemOf, spec.machineValue, staticSubject.copyNimTree, spec.triggerOf(code.event)
    ),
    code.timer.place,
    subjectCheck,
  )
  let registration = newCall(
    code.register, spec.driver, subject, code.time.copyNimTree, eventVar
  )
  quote:
    let `eventVar` = `event`
    `check`
    `registration`

proc setName(spec: DriveSpec, subject: NimNode): string =
  ## The name in the subject of a state timer that names neither a state nor a
  ## field of the context: a set of states, alone or after the name of a module.
  ## Empty for each other subject.
  let name =
    case subject.kind
    of nnkIdent:
      $subject
    of nnkDotExpr:
      if subject.len == 2 and subject[0].kind == nnkIdent and
          subject[1].kind == nnkIdent and not subject[0].eqIdent(spec.target.ctxName):
        $subject[1]
      else:
        ""
    else:
      ""
  if spec.target.states.hasName(name): "" else: name

proc armStateTimer(spec: DriveSpec, code: TimerCode): NimNode =
  ## Arms a timer of states. Evaluates the subject one time.
  let target = spec.target
  let subject = code.timer.subject
  let stateSet = newCall(
    bindSym"asTimerStates", qualified(subject, target.states, target.stateType)
  )
  let stateSetExpr = newBlockStmt(stateSet.copyNimTree)
  let states = genSym(nskLet, "timerStates")
  let arm = spec.armTimer(code, states, stateSet)
  if spec.form == mfType:
    # A machine of a parameterized type can leave some of the states out.
    let known = newCall(bindSym"states", spec.machineValue)
    let inter = newCall(bindSym"setInter", stateSetExpr, known)
    let empty = newCall(bindSym"setEmpty", states)
    result = quote do:
      let `states` = `inter`
      if not `empty`:
        `arm`
  else:
    result = quote do:
      let `states` = `stateSetExpr`
      `arm`
  let name = spec.setName(subject)
  if name.len == 0:
    return
  let clause = $code.timer.kind
  let isGroup = newCall(
    bindSym"groupInStateTimer", spec.machineValue, newLit(name), newLit(clause)
  )
  var groupCheck = spec.checkCode(isGroup, isGroup, subject)
  if subject.kind == nnkDotExpr:
    # An object field can share a group name; a module qualifier has no type.
    let base = subject[0]
    let check = groupCheck
    groupCheck = quote do:
      when not compiles(typeof(`base`)):
        `check`
  let message =
    "`" & subject.repr & "` is not a state or visible state set of `" &
    target.machineName & "`; name a group with `" & clause & "Group " & name & ", ...`"
  let refusal = newCall(bindSym"fefsmRefuse", newLit(message), subject)
  let timer = result
  result = quote do:
    `groupCheck`
    when compiles(`stateSet`):
      `timer`
    else:
      `refusal`

proc emitTimer(spec: DriveSpec, timer: TimerClause): NimNode =
  result = newStmtList()
  if timer.kind == tkAt:
    result.add gcsafeCheck(
      callbackProc(nnkFormalParams.newTree(bindSym"Moment"), timer.time.copyNimTree),
      "deadline of `" & (if timer.isGroup: "atGroup" else: "at") & "`",
      spec.target.machineName,
      timer.time,
    )
  let code = spec.timerCode(timer)
  if timer.isGroup:
    result.add spec.armTimer(code, timer.subject, timer.subject)
  else:
    result.add spec.armStateTimer(code)

# --- Callbacks --------------------------------------------------------------------

func hidesContext(callback: CallbackClause, ctxName: NimNode): bool =
  ## True when a callback parameter has the same name as the `drive` context.
  for i in 1 ..< callback.params.len:
    if callback.params[i][0].kind == nnkIdent and callback.params[i][0].eqIdent($ctxName):
      return true
  false

proc emitCallback(spec: DriveSpec, kind: CallbackKind): NimNode =
  ## Sets one callback of the driver, after a probe of its code.
  let callback = spec.callbacks[kind]
  # `withLiveCtx` introduces `let <ctxName> = ...`, which would shadow a callback
  # parameter that reuses the context's identifier (e.g. `drive poll(s: Search):`
  # with `onAbort s:`). Wrapping the body in its own block also lets a callback
  # local reuse the context's name, matching `effect` and `guard` clauses.
  let code =
    if callback.hidesContext(spec.target.ctxName):
      callback.body
    else:
      spec.withLiveCtx(newBlockStmt(callback.body))
  newStmtList(
    gcsafeCheck(
      callbackProc(callback.params, callback.body.copyNimTree),
      "`" & $kind & "`",
      spec.target.machineName,
      callback.body,
    ),
    newAssignment(
      newDotExpr(spec.driver, ident($kind)),
      callbackProc(callback.params, code),
    ),
  )

# --- The constructor --------------------------------------------------------------

proc emitWiring(spec: DriveSpec): NimNode =
  ## The body of the proc that sets the activities, the timers and the
  ## callbacks of a new driver.
  result = newStmtList()
  let liveBox = spec.liveBox
  let box = newCall(spec.syms.liveCtxBox, spec.driver)
  result.add quote do:
    let `liveBox` {.used.} = `box`
  if spec.form.isBuiltPerDriver:
    for (name, code, _) in spec.clauses.effects:
      if usesIdent(code, $spec.target.eventParam):
        let effect = newDotExpr(spec.target.effectType, ident(name))
        result.add runtimeCheck(
          newCall(bindSym"eventEffectProblem", spec.machineValue, effect)
        )
    for activity in spec.activities:
      result.add spec.activityCheck(activity)
  if spec.activities.len > 0:
    result.add spec.emitActivityDispatch
  for timer in spec.timers:
    result.add spec.emitTimer(timer)
  for kind in CallbackKind:
    if not spec.callbacks[kind].body.isNil:
      result.add spec.emitCallback(kind)

proc emitTypeAliases(spec: DriveSpec): NimNode =
  ## `SendDriver` and `SendFired`, unless the module has these names.
  result = newStmtList()
  let base = spec.constructor[constructorPrefix.len .. ^1]
  let firedType = overMachineTypes(bindSym"FsmFiredTransition", spec.target)
  for (name, aliased) in [
    (base & "Driver", spec.driverTypeOf), (base & "Fired", firedType)
  ]:
    let alias = ident(name)
    let exported = postfix(ident(name), "*")
    result.add quote do:
      when not declaredInScope(`alias`):
        type `exported` = `aliased`

proc emitConstructor(spec: DriveSpec): NimNode =
  ## The exported constructor, and the proc that wires a new driver. A machine
  ## type gives two constructors: one takes a shared machine, and one takes a
  ## machine value.
  let ctxName = spec.target.ctxName
  let ctxType = spec.target.ctxType
  let eventType = spec.target.eventType
  let driver = spec.driver
  let driverType = spec.driverTypeOf
  let sharedType = overMachineTypes(bindSym"FsmSharedMachine", spec.target)
  # The machine that the constructor gives to the driver.
  let shared =
    case spec.form
    of mfConst, mfLet: spec.sharedMachine
    of mfVar: genSym(nskLet, "varShared")
    of mfType: genSym(nskParam, "fefsmShared")
  let share = newCall(bindSym"newFsmSharedMachine", spec.target.machine)

  let wireDriver = genSym(nskProc, "init" & spec.constructor)
  let wiring = spec.emitWiring
  let wireDef = quote:
    proc `wireDriver`(`driver`: `driverType`, `ctxName`: `ctxType`) =
      `wiring`
  let wireCall = newCall(wireDriver, driver, ctxName)
  if spec.form.isBuiltPerDriver:
    wireDef.params.insert(2, newIdentDefs(spec.sharedMachine, sharedType))
    wireCall.insert(2, shared)

  let constructor = ident(spec.constructor)
  let exported = postfix(ident(spec.constructor), "*")
  let newDriver = spec.syms.newDriver
  let scheduler = ident"scheduler"
  let schedulerType = bindSym"FsmScheduler"
  let handoff = ident"handoff"
  let handoffType = spec.syms.handoffMode
  let handoffDefault =
    if spec.handoff.isNil:
      newDotExpr(handoffType, ident"Sequential")
    else:
      spec.handoff
  let clock = ident"clock"
  let clockType = spec.syms.clockType
  let constructorDef = quote:
    proc `exported`(
        `ctxName`: `ctxType`,
        `scheduler`: `schedulerType` = nil,
        `handoff`: `handoffType` = `handoffDefault`,
        `clock`: `clockType` = nil,
    ): `driverType` =
      let `driver` =
        `newDriver`(`shared`, `ctxName`, `eventType`, `scheduler`, `handoff`, `clock`)
      `wireCall`
      return `driver`

  case spec.form
  of mfConst, mfLet:
    # One module-level atomically refcounted `FsmSharedMachine`: GC-safe,
    # thread-safe, zero per-thread leak, and zero table copy per driver.
    let sharedDef = quote:
      let `shared`: `sharedType` = `share`
    newStmtList(sharedDef, wireDef, constructorDef)
  of mfVar:
    constructorDef.body.insert(0, newLetStmt(shared, share))
    newStmtList(wireDef, constructorDef)
  of mfType:
    constructorDef.params.insert(1, newIdentDefs(shared, sharedType))
    let machine = genSym(nskParam, "fefsmMachine")
    let machineType = overMachineTypes(bindSym"FsmMachine", spec.target)
    let shareArg = newCall(bindSym"newFsmSharedMachine", machine)
    let fromValueDef = quote:
      proc `exported`(
          `machine`: `machineType`,
          `ctxName`: `ctxType`,
          `scheduler`: `schedulerType` = nil,
          `handoff`: `handoffType` = `handoffDefault`,
          `clock`: `clockType` = nil,
      ): `driverType` =
        return `constructor`(`shareArg`, `ctxName`, `scheduler`, `handoff`, `clock`)
    newStmtList(wireDef, constructorDef, fromValueDef)

proc emitDrive*(spec: DriveSpec, eventArg, body: NimNode): NimNode =
  ## The code of a `drive`: the hooks, the activity procs, the type aliases and
  ## the constructor. `eventArg` is the event argument of the head, and `body`
  ## is the place for the error about a missing binding.
  result = newStmtList()
  if spec.target.withData:
    result.add emitEventTypeCheck(spec.target, eventArg)
  if spec.externalHooks.isNil:
    result.add emitContextHooks(
      spec.target,
      spec.clauses,
      body,
      gcsafe = true,
      staticChecks = not spec.form.isBuiltPerDriver,
    )
  if not spec.externalHooks.isNil or (
    spec.target.guards.len == 0 and spec.target.effects.len == 0 and
    spec.clauses.unhandled.isNil
  ):
    # This block binds no hooks, but the constructor below makes the instance of
    # `newFsmDriver` (and `step`) that each later block with these types gets.
    result.add emitBindOnce(spec.target, body, hasHooks = false)
  for activity in spec.activities:
    result.add spec.emitActivityProc(activity)
  if not spec.form.isBuiltPerDriver:
    for activity in spec.activities:
      result.add spec.activityCheck(activity)
  result.add spec.emitTypeAliases
  result.add spec.emitConstructor
