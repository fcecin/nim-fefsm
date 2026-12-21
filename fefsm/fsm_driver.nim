## Asynchronous Chronos driver (`FsmDriver`, `FsmScheduler`, `drive`).
##
## A `FsmDriver` runs a `FsmMachine` for a context on the `chronos` event loop:
##
## * **Visits:** Each non-final state entry opens a state visit running its
##   `activity` and per-state `after`/`at` timers. Internal transitions keep
##   the visit and its timers alive.
## * **Group visits:** Entering a `FsmGroup` opens a group visit running its
##   `afterGroup`/`atGroup` timers. Transitions between states inside the
##   same group keep group timers alive without restarting them.
## * **Lifecycle:** `start` runs the start transition of a fresh driver, one time.
##   `pause` keeps the state and `resume` goes on from there, both with no effect
##   of the machine. `close` ends the driver for good. `phase` tells where a
##   driver is (`FsmDriverPhase`).
## * **Handoff:** By default (`FsmHandoffMode.Sequential`), leaving a state waits
##   for the cancelled previous activity's `finally` cleanup to complete before
##   launching the next state's activity, preventing overlapping async activities
##   (transitions, effects, and timers still run immediately).
##   Opt into `FsmHandoffMode.Concurrent` if you want immediate activity overlap.
## * **Contract safety:** If an activity returns a trigger not in
##   `machine.triggers(state)`, the driver counts it in `invalidEvents`, invokes
##   `onInvalidEvent`, and halts the activity for that visit instead of
##   spinning in a loop. An activity result that the state accepts but that
##   fires no transition (possible only on a machine that `verify` does not
##   pass) is stepped as an unhandled event, and it also halts the activity
##   for that visit.
## * **Shared machines:** Drivers hold a `FsmSharedMachine` reference, avoiding
##   per-driver copies of transition tables and source metadata.
## * **Cascades:** Drivers sharing a `FsmScheduler` execute cascades in FIFO order
##   matching `fefsm/fsm_composition`, bounded by `FsmMaxCascadeSteps`. A cascade
##   over the bound is a livelock: the scheduler drops its events, counts it in
##   `livelocks`, calls `onLivelock`, and each driver recovers by itself. An activity
##   whose own events keep beginning one halts for the visit.
## * **`drive` macro:** Binds hooks, activities, and timers in one block and
##   emits a real exported `proc newFoo*(...)` constructor (not a template),
##   preserving full cross-module encapsulation of private context fields and
##   helpers.

{.push raises: [].}

import std/[macros, sequtils, strutils]
import chronos/[asyncloop, timer]
import ./[fsm_core, fsm_implementation]
import ./private/[drivegen, futures, hookgen, hooks, modelops, parts, scheduler]
from ./fsm_erasure import toModel
from ./private/circuit import FsmCircuit, validateCircuit

export asyncloop, timer, fsm_implementation.implement
export
  scheduler.FsmScheduler, scheduler.new, scheduler.cascade, scheduler.limit,
  scheduler.`limit=`, scheduler.livelocks, scheduler.FsmLivelock,
  scheduler.FsmLivelockKind

type
  Job = FsmSchedulerJob

  FsmLiveBox[C] = ref object
    # The heap cell with the live context of a driver. The callbacks that
    # `drive` generates hold this cell and not the driver, which would be a
    # reference cycle. The generated code reads `value` in the module of the
    # user, so the field is exported.
    value*: C

  FsmHandoffMode* {.pure.} = enum
    ## Policy controlling whether leaving a state waits for a cancelled
    ## activity's teardown before starting the next state's activity.
    Sequential
      ## Default. Waits for a cancelled previous activity's teardown to finish
      ## before starting the next state's activity. State transitions, cascades,
      ## and timers still run immediately.
    Concurrent
      ## Starts the next state's activity immediately without waiting for the
      ## previous activity's cancel cleanup to finish. `pause` and `close` still
      ## wait for all cancelled activities.

  FsmDriverPhase* {.pure.} = enum
    ## Where a driver is in its life. `start`, `resume`, `pause`, `pauseAt`,
    ## `restore`, `close` and a final state are all that moves it.
    Fresh ## Not started yet. `start` runs the start transition.
    Starting
      ## `start` or `resume` was called, and the scheduler has not run it yet. Only
      ## a `cascade` block or a hook can see this phase.
    Running ## Events step the machine, and the visits of its state are open.
    Paused
      ## The driver has started or was restored. The state is kept, and nothing
      ## runs. `resume` goes on.
    Final ## The machine is in a final state.
    Closed ## `close` was called. The driver never runs again.

  Deadline = proc(): Moment {.gcsafe, raises: [].}

  PauseRequest[S] = object
    state: S
    grace: Duration
    done: Future[void].Raising([CancelledError])

  FsmDriverSnapshot*[S] = object
    ## The condition of a driver at one moment, as plain values for a log line or
    ## a metric (see `snapshot`). The counts of timers and activities leave out
    ## the futures that have finished.
    state*: S
    phase*: FsmDriverPhase
    visit*: uint64 ## The number of the current state visit.
    armedTimers*: int ## Timers of the state visit.
    armedGroupTimers*: int ## Timers of all group visits.
    activityActive*: bool ## The activity of the state runs.
    activityHalted*: bool
      ## The activity does not start again in this visit: it was cancelled from
      ## outside, or its last event was invalid, fired nothing or began a livelock.
    endingActivities*: int ## Cancelled activities whose cleanup still runs.
    endingTimers*: int ## Cancelled timers that have not finished.
    waitingHandoff*: bool
      ## The activity of the state waits for `endingActivities` to finish.
    dropped*: int
    aborted*: int
    invalidEvents*: int

  ActivityHandle = object
    # An activity, and the callback that tells the driver of its end. `close`
    # takes the callback off an activity that outlives the driver.
    future: FutureBase
    callback: CallbackFunc

  Visit = object
    # One visit of a state or of a group.
    number: uint64 # Counts visits. A timer of an older visit is dropped.
    open: bool # The timers of the visit are armed.
    timers: seq[FutureBase]

  FsmDriver*[S, T, G, E, C, Ev] = ref object
    ## Asynchronous Chronos runtime for a `FsmMachine[S, T, G, E]` and context `C`.
    ## Owns the active state, visit generation, async activities, state/group
    ## timers, lifecycle hooks, and cascade `FsmScheduler` binding.
    shared: FsmSharedMachine[S, T, G, E]
    ctxBox: FsmLiveBox[C]
    state: S
    scheduler: FsmScheduler
    handoff: FsmHandoffMode
    doStart: proc(
      m: FsmSharedMachine[S, T, G, E], ctx: var C, state: var S
    ) {.nimcall, gcsafe, raises: [].}
    doStep: proc(
      m: FsmSharedMachine[S, T, G, E],
      ctx: var C,
      state: var S,
      event: Ev,
      accepted: set[T],
    ): FsmFiredTransition[S, T, G, E] {.nimcall, gcsafe, raises: [].}
    activity*: proc(state: S): Future[Ev].Raising([CancelledError]) {.gcsafe, raises: [].}
      ## Returns the async activity for a visit of `state`, or `nil`.
    onStep*: proc(event: Ev, fired: FsmFiredTransition[S, T, G, E]) {.gcsafe, raises: [].}
      ## Called after each accepted step (handled or unhandled).
    onDrop*: proc(event: Ev) {.gcsafe, raises: [].}
      ## Called for an event that the driver drops when its turn comes: the driver
      ## is not `Running`, the visit of the timer or of the activity is over, a
      ## `pause` took back the start that the event waited for, or the phase does not
      ## fit `start(event)` or `resume(event)`. A livelock calls it for each event
      ## that it drops from the queues.
      ##
      ## Three kinds of lost events do not get here. An event for a closed driver, or
      ## one from `onDrop` while a livelock drops events, only counts in `dropped`. The
      ## queued events of a cascade that a defect ends, and of a `cascade` block that
      ## an exception leaves, are gone with no count, because no hook runs then.
    onPause*: proc(state: S) {.gcsafe, raises: [].}
      ## Called when a running driver pauses in `state`.
    onResume*: proc(state: S) {.gcsafe, raises: [].}
      ## Called when a paused or restored driver goes on in `state`, before its
      ## visits open.
    onClose*: proc(state: S) {.gcsafe, raises: [].}
      ## Called one time, by `close`, for a driver that has started or was
      ## restored and is not in a final state. `onPause` is not called for a
      ## `close`. Each of these three hooks gets the state, so it needs no
      ## capture of the driver, which would be a reference cycle under `--mm:arc`.
    onAbort*: proc(state: S) {.gcsafe, raises: [].}
      ## Called when an activity is cancelled externally (not by the driver).
    onInvalidEvent*: proc(state: S, event: Ev) {.gcsafe, raises: [].}
      ## Called when an activity returns a trigger outside `machine.triggers(state)`.
      ## Halts the activity for the remainder of the visit.
    handoffGrace*: Duration
      ## How long a sequential handoff can take before `onHandoffStall` reports
      ## it: 30 seconds, if you set nothing else. No timer runs for it while
      ## `onHandoffStall` is nil, and `InfiniteDuration` reports nothing.
    onHandoffStall*: proc(state: S, endingCount: int) {.gcsafe, raises: [].}
      ## Called at most one time in a visit, when the activity of `state` waited
      ## for `handoffGrace` and `endingCount` cancelled activities still clean
      ## up. The driver goes on waiting. Set it before the wait begins.
    dropped*: int
    aborted*: int
    invalidEvents*: int
    # The order of the fields is the order in which a driver destroys them.
    #
    # `start` and `resume` set `life` to `Starting` at once and queue a job on the
    # scheduler. The job sets `Running` and then runs the start transition or
    # `onResume`. `phase` reads `life`, and it knows a job that was lost.
    life: FsmDriverPhase
    origin: FsmDriverPhase # Where `Starting` came from: `Fresh` or `Paused`.
    begun: bool # The start transition ran, or `restore` set the state.
    inStep: bool # The machine runs hooks now, so `pause` and `close` defer theirs.
    owesPause: bool # A `pause` in the step owes `onPause`.
    owesClose: bool # A `close` in the step owes `onClose` and the release.
    startedInStart: bool
      # `start(event)` came from a start effect of another driver. An event that
      # a start effect posts then goes behind the start event too.
    queuedStart: StartStamp
      # When the start job was queued. If the scheduler lost it since then, the
      # driver is where it was before. A livelock keeps the job, so the driver
      # stays `Starting`.
    startGen: uint64
      # Counts each start, resume, pause and close. A queued start job or start
      # event with an older value belongs to a start that was taken back.
    pendingStartEvents: int
      # The events of `start(event)` and `resume(event)` that wait for the start
      # job. While there are any, `post` queues behind them, so the events keep
      # their order.

    # The visit of the current state, and the futures that it owns.
    activityHalted: bool # The activity does not start again in this visit.
    ownCascade: bool # The running cascade began with an event of the activity,
    ownState: S # which ran in this state.
    livelocked: bool # The last event of an activity began a livelock.
    waitingHandoff: bool # The activity of the visit waits for `blocker`.
    current: ActivityHandle # The running activity.
    endingActivities: seq[ActivityHandle] # Cancelled and not finished; `pause` waits.
    endingTimers: seq[FutureBase]
    stateVisit: Visit
    delays: array[S, seq[(Duration, Ev)]]
    deadlines: array[S, seq[(Deadline, Ev)]]

    # The same for each group, by the index of the group in the machine.
    groupVisits: seq[Visit]
    groupDelays: seq[seq[(Duration, Ev)]]
    groupDeadlines: seq[seq[(Deadline, Ev)]]

    requests: seq[PauseRequest[S]] # The open futures of `pauseAt`.
    waiters: seq[Future[void].Raising([CancelledError])] # And of `waitFinal`.
    pausing: seq[Future[void].Raising([CancelledError])]
      # The futures of `pauseAt` that reached their state and wait for the teardown.
    bound: bool # `bindCircuit` wired this driver, which it does one time.
    blocker: FutureBase
      # The cancelled activity whose end calls `settle`. It outlives the visit
      # that waits for it, so a driver recovers also when a defect ended the
      # cascade that would have opened the next visit.
    stallTimers: seq[FutureBase] # The timer of `handoffGrace`, if one is armed.
    when E isnot FsmNoEffect:
      effectWires: ref array[E, seq[Job]] # Nil until the first `wire`.

proc newFsmDriver*[S, T, G, E, C](
    shared: FsmSharedMachine[S, T, G, E],
    ctx: C,
    Ev: typedesc,
    scheduler: FsmScheduler = nil,
    handoff = FsmHandoffMode.Sequential,
): FsmDriver[S, T, G, E, C, Ev] =
  ## Creates a driver sharing `shared` (zero copy of transition tables).
  # Never runs. The compiler checks the body, so a wrong `unhandled` hook is an
  # error here, before the generic code below reports it at a library line.
  if false:
    proc probe(c: var C, state: S, event: Ev) {.used.} =
      refuseUnhandledResult(c, state, event)
      refuseUnfitUnhandled(c, state, event)
  refuseUnsafeHooks(C, S, G, E, Ev, G isnot FsmNoGuard, E isnot FsmNoEffect)
  when E isnot FsmNoEffect:
    mixin runEffect
    when not compiles((proc(c: var C, e: E) = runEffect(c, e))):
      if fsm_core.machineOf(shared).lifecycleEffects() != {}:
        raiseAssert "machine has start, state, or group effects, which require a 2-argument proc `runEffect(ctx, effect)`"
  let groupCount = fsm_core.machineOf(shared).groups.len
  result = FsmDriver[S, T, G, E, C, Ev](
    shared: shared,
    ctxBox: FsmLiveBox[C](value: ctx),
    state: fsm_core.machineOf(shared).initial,
    scheduler: if system.isNil(scheduler): newFsmScheduler() else: scheduler,
    handoff: handoff,
    handoffGrace: timer.seconds(30),
    doStart: proc(
        m: FsmSharedMachine[S, T, G, E], ctx: var C, state: var S
    ) {.nimcall, gcsafe, raises: [].} =
      fsm_core.start(fsm_core.machineOf(m), ctx, state),
    doStep: proc(
        m: FsmSharedMachine[S, T, G, E],
        ctx: var C,
        state: var S,
        event: Ev,
        accepted: set[T],
    ): FsmFiredTransition[S, T, G, E] {.nimcall, gcsafe, raises: [].} =
      fsm_core.step(fsm_core.machineOf(m), ctx, state, event, accepted),
    groupVisits: newSeq[Visit](groupCount),
    groupDelays: newSeq[seq[(Duration, Ev)]](groupCount),
    groupDeadlines: newSeq[seq[(Deadline, Ev)]](groupCount),
  )

proc newFsmDriver*[S, T, G, E, C](
    machine: FsmMachine[S, T, G, E],
    ctx: C,
    Ev: typedesc,
    scheduler: FsmScheduler = nil,
    handoff = FsmHandoffMode.Sequential,
): FsmDriver[S, T, G, E, C, Ev] =
  ## Creates a driver from a `FsmMachine` value (wraps it once into a `FsmSharedMachine`).
  fsm_driver.newFsmDriver(
    newFsmSharedMachine(machine), ctx, Ev, scheduler, handoff
  )

proc machineOf*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
): lent FsmMachine[S, T, G, E] {.inline.} =
  ## Read-only view of the driver's machine (zero copy).
  fsm_core.machineOf(d.shared)

# The generic code of this module is compiled in the module of the caller, where
# a call of an overloaded name also finds the overloads of the caller. So such a
# name has its module in front of it here, and a name with one meaning needs none.

func isFinalState[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], state: S
): bool {.inline.} =
  fsm_core.isFinal(fsm_core.machineOf(d.shared), state)

proc ctx*[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]): C {.inline.} =
  ## Context handle bound to `d`.
  d.ctxBox.value

proc fefsmLiveCtxBox[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
): FsmLiveBox[C] {.inline.} =
  ## Internal helper used by `drive` to share the live context cell with hooks
  ## without creating a reference cycle back to `d`.
  d.ctxBox

proc state*[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]): S {.inline.} =
  ## Current state of `d` (read-only; transitions advance state via `step`).
  d.state

proc scheduler*(d: FsmDriver): FsmScheduler {.inline.} =
  ## `FsmScheduler` coordinating FIFO event cascades for `d`.
  d.scheduler

proc handoff*(d: FsmDriver): FsmHandoffMode {.inline.} =
  ## Active activity-cancellation handoff policy of `d`.
  d.handoff

func phase*(d: FsmDriver): FsmDriverPhase =
  ## Where `d` is in its life. A start that a defect of a hook, or an exception in
  ## a `cascade` block, cut off before it ran leaves the driver `Fresh` or `Paused`,
  ## as it was.
  if d.life == FsmDriverPhase.Starting and d.scheduler.isStartLost(d.queuedStart):
    d.origin
  else:
    d.life

func isRunning*(d: FsmDriver): bool {.inline.} =
  ## True in the phase `Running`: started or resumed, and neither paused, closed
  ## nor in a final state.
  d.life == FsmDriverPhase.Running

func isPaused*(d: FsmDriver): bool {.inline.} =
  ## True in the phase `Paused`, also after `restore`.
  fsm_driver.phase(d) == FsmDriverPhase.Paused

func isFinal*(d: FsmDriver): bool {.inline.} =
  ## True once the driver has started (or been restored) into a final state. A
  ## `close` after that changes the phase and not this answer.
  d.life == FsmDriverPhase.Final or
    (d.life == FsmDriverPhase.Closed and d.begun and d.isFinalState(d.state))

func isClosed*(d: FsmDriver): bool {.inline.} =
  ## True from the moment that `close` is called, also while it still waits.
  d.life == FsmDriverPhase.Closed

func unfinishedCount(futures: openArray[FutureBase]): int =
  for f in futures:
    if not asyncloop.finished(f):
      inc result

func unfinishedActivities(d: FsmDriver): int =
  ## The cancelled activities whose cleanup still runs.
  for activity in d.endingActivities:
    if not asyncloop.finished(activity.future):
      inc result

func groupSlot(d: FsmDriver, name: string): int =
  ## The index of the group `name`, which the machine must have.
  result = fsm_core.groupIndex(fsm_driver.machineOf(d), name)
  if result < 0:
    raiseAssert unknownGroupText(fsm_driver.machineOf(d), name)

func inGroup*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], name: string
): bool =
  ## True when the current state of `d` is in the group `name`, in each phase.
  ## Raises `AssertionDefect` when the machine has no such group.
  d.state in fsm_driver.machineOf(d).groups[d.groupSlot(name)].states

func snapshot*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
): FsmDriverSnapshot[S] =
  ## The condition of `d` now. It changes nothing in the driver, so it is safe
  ## in each hook. `$` gives one line for a log.
  result = FsmDriverSnapshot[S](
    state: d.state, phase: fsm_driver.phase(d), visit: d.stateVisit.number,
    armedTimers: unfinishedCount(d.stateVisit.timers),
    activityActive:
      not system.isNil(d.current.future) and not asyncloop.finished(d.current.future),
    activityHalted: d.activityHalted, waitingHandoff: d.waitingHandoff,
    endingTimers: unfinishedCount(d.endingTimers),
    dropped: d.dropped, aborted: d.aborted, invalidEvents: d.invalidEvents,
  )
  for visit in d.groupVisits:
    result.armedGroupTimers += unfinishedCount(visit.timers)
  result.endingActivities = d.unfinishedActivities

func `$`*[S](s: FsmDriverSnapshot[S]): string =
  ## One line with each field, for a log.
  "state=" & $s.state & " phase=" & system.`$`(s.phase) & " visit=" & $s.visit &
    " timers=" & $s.armedTimers & " groupTimers=" & $s.armedGroupTimers &
    " activity=" & $s.activityActive &
    " halted=" & $s.activityHalted & " waitingHandoff=" & $s.waitingHandoff &
    " endingActivities=" & $s.endingActivities & " endingTimers=" & $s.endingTimers &
    " dropped=" & $s.dropped & " aborted=" & $s.aborted &
    " invalidEvents=" & $s.invalidEvents

proc completeWaiters(d: FsmDriver) =
  ## Completes each future of `waitFinal`.
  for waiter in d.waiters:
    waiter.cancelCallback = nil
    if not asyncloop.finished(waiter):
      asyncloop.complete(waiter)
  d.waiters.setLen(0)

proc cancelRequests(d: FsmDriver) =
  ## Cancels each future of `pauseAt`: the driver is final or closed, so it never
  ## enters another state.
  let requests = move(d.requests)
  for request in requests:
    request.done.cancelCallback = nil
    if not asyncloop.finished(request.done):
      request.done.cancelAndSchedule()

proc restore*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], state: S
): FsmDriver[S, T, G, E, C, Ev] =
  ## Puts a fresh driver into a saved `state`, where it is `Paused` (or `Final`,
  ## for a final state). `resume` goes on from there: it runs `onResume`, and no
  ## start or entry effect. Raises `AssertionDefect` for a driver that is not
  ## fresh. A closed driver stays as it is.
  if d.life == FsmDriverPhase.Closed:
    return d
  if fsm_driver.phase(d) != FsmDriverPhase.Fresh:
    raiseAssert "`restore` must be called before the driver's first `start`"
  if state notin fsm_driver.machineOf(d).states:
    raiseAssert "`restore` state `" & $state & "` is not part of this machine configuration"
  d.state = state
  d.begun = true
  inc d.startGen
  if d.isFinalState(state):
    d.life = FsmDriverPhase.Final
    d.completeWaiters()
    d.cancelRequests()
  else:
    d.life = FsmDriverPhase.Paused
  d

proc after*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], states: set[S], delay: Duration, event: Ev
) =
  ## Fires `event` when a visit of any state in `states` lasts `delay`
  ## (`InfiniteDuration` disables the timer).
  if d.life == FsmDriverPhase.Closed:
    return
  for state in states:
    d.delays[state].add((delay, event))

proc after*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], state: S, delay: Duration, event: Ev
) =
  ## Fires `event` when a visit of `state` lasts `delay` (`InfiniteDuration`
  ## disables the timer). In `drive`, `delay` and `event` are evaluated once at
  ## driver construction; use `at` for dynamic per-visit deadlines.
  fsm_driver.after(d, {state}, delay, event)

proc at*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev],
    states: set[S],
    deadline: proc(): Moment {.gcsafe, raises: [].},
    event: Ev,
) =
  ## Fires `event` at `deadline()` (evaluated when each visit opens; returning
  ## `Moment.high` skips scheduling a timer for that visit) in `states`.
  if d.life == FsmDriverPhase.Closed:
    return
  if system.isNil(deadline):
    raiseAssert "`at` deadline callback must not be nil"
  for state in states:
    d.deadlines[state].add((deadline, event))

proc at*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev],
    state: S,
    deadline: proc(): Moment {.gcsafe, raises: [].},
    event: Ev,
) =
  ## Fires `event` at `deadline()` (evaluated when each visit opens; returning
  ## `Moment.high` skips scheduling a timer for that visit) in `state`.
  fsm_driver.at(d, {state}, deadline, event)

proc afterGroup*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], groupName: string, delay: Duration, event: Ev
) =
  ## Fires `event` when a visit of the group `groupName` lasts `delay`
  ## (`InfiniteDuration` disables the timer). Survives transitions between
  ## states inside the group. Raises `AssertionDefect` when the machine has no
  ## such group.
  if d.life == FsmDriverPhase.Closed:
    return
  d.groupDelays[d.groupSlot(groupName)].add((delay, event))

proc atGroup*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev],
    groupName: string,
    deadline: proc(): Moment {.gcsafe, raises: [].},
    event: Ev,
) =
  ## Fires `event` at `deadline()` (evaluated once when entering `groupName`
  ## or resuming inside it; returning `Moment.high` skips scheduling). Survives
  ## transitions inside the group. Raises `AssertionDefect` when the machine has
  ## no such group.
  if d.life == FsmDriverPhase.Closed:
    return
  if system.isNil(deadline):
    raiseAssert "`atGroup` deadline callback must not be nil"
  d.groupDeadlines[d.groupSlot(groupName)].add((deadline, event))

proc heldCallback[P: proc](callback: P): P {.inline.} =
  ## A reference to `callback` for the time of a call. The code of a callback can
  ## call `close`, which clears the field of the driver that holds it. Without
  ## this reference the closure would be freed while it runs.
  callback

proc drop[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], event: Ev) =
  inc d.dropped
  if d.life != FsmDriverPhase.Closed and not system.isNil(d.onDrop):
    heldCallback(d.onDrop)(event)

proc dropJob[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], event: Ev): Job =
  result = proc() {.gcsafe, raises: [].} = d.drop(event)

proc pruneEnding(d: FsmDriver) =
  ## Removes the finished futures from the lists of the teardown.
  d.endingActivities.keepItIf(not asyncloop.finished(it.future))
  d.endingTimers.keepItIf(not asyncloop.finished(it))

const stateSlot = -1
  ## The slot of the visit of the current state. The slot of a group visit is
  ## the index of the group.

func visitAt(d: FsmDriver, slot: int): var Visit {.inline.} =
  if slot == stateSlot:
    result = d.stateVisit
  else:
    result = d.groupVisits[slot]

proc endVisit(d: FsmDriver, slot: int) =
  ## Ends the visit in `slot` and cancels its timers. The next visit has another
  ## number, so a job of this one that is queued already drops its event.
  inc d.visitAt(slot).number
  d.visitAt(slot).open = false
  for timer in d.visitAt(slot).timers:
    cancelFuture(d.endingTimers, timer)
  d.visitAt(slot).timers.setLen(0)

proc closeGroupVisit(d: FsmDriver, idx: int) =
  ## Ends the visit of group `idx`, if one is open.
  if d.groupVisits[idx].open or d.groupVisits[idx].timers.len > 0:
    d.endingTimers.keepItIf(not asyncloop.finished(it))
    d.endVisit(idx)

proc closeAllGroups(d: FsmDriver) =
  for i in 0 ..< d.groupVisits.len:
    d.closeGroupVisit(i)

proc endHandoff(d: FsmDriver) =
  ## Ends the wait for the cancelled activities and cancels its stall timer.
  d.waitingHandoff = false
  for timer in d.stallTimers:
    cancelFuture(d.endingTimers, timer)
  d.stallTimers.setLen(0)

proc cancelActivity(d: FsmDriver, activity: ActivityHandle) =
  ## Cancels `activity`, and keeps it when its cleanup needs more time.
  if not asyncloop.finished(activity.future):
    asyncloop.cancelSoon(activity.future)
    if not asyncloop.finished(activity.future):
      d.endingActivities.add(activity)

proc releaseActivity(d: FsmDriver, ended: FutureBase) =
  ## Forgets the callback of an activity that ended. The callback holds the
  ## driver, so a driver that kept it would be a reference cycle.
  d.endingActivities.keepItIf(it.future != ended)
  if d.current.future == ended:
    d.current.callback = nil

proc endStateVisit(d: FsmDriver) =
  ## Ends the visit of the current state, and cancels its timers and its
  ## activity.
  d.endHandoff()
  d.activityHalted = false
  d.pruneEnding()
  d.endVisit(stateSlot)
  if not system.isNil(d.current.future):
    d.cancelActivity(move(d.current))

proc handleEvent[S, T, G, E, C, Ev](
  d: FsmDriver[S, T, G, E, C, Ev], event: Ev, own: bool
) {.gcsafe, raises: [].}

proc timerJob[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], slot: int, number: uint64, event: Ev
): Job =
  ## Handles the event of a timer, unless the visit that armed it is over.
  result = proc() {.gcsafe, raises: [].} =
    if fsm_driver.isRunning(d) and d.visitAt(slot).open and d.visitAt(slot).number == number:
      d.handleEvent(event, own = false)
    else:
      d.drop(event)

proc startVisitTimer[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], slot: int, delay: Duration, event: Ev
) =
  let job = d.timerJob(slot, d.visitAt(slot).number, event)
  d.visitAt(slot).timers.startTimer(delay, d.scheduler, job, d.dropJob(event))

proc activityJob[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], future: FutureBase, event: Ev
): Job =
  ## Handles the event that the activity `future` returned, unless the driver
  ## has another activity now.
  result = proc() {.gcsafe, raises: [].} =
    if fsm_driver.isRunning(d) and d.current.future == future:
      d.current = default(ActivityHandle)
      d.handleEvent(event, own = true)
    else:
      d.drop(event)

proc abortJob[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], future: FutureBase
): Job =
  ## Reports that something other than the driver cancelled the activity `future`.
  result = proc() {.gcsafe, raises: [].} =
    if fsm_driver.isRunning(d) and d.current.future == future:
      d.current = default(ActivityHandle)
      d.activityHalted = true
      inc d.aborted
      if not system.isNil(d.onAbort):
        heldCallback(d.onAbort)(d.state)

proc settle[S, T, G, E, C, Ev](
  d: FsmDriver[S, T, G, E, C, Ev]
) {.gcsafe, raises: [].}

proc settleJob[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
): Job {.gcsafe, raises: [].} =
  result = proc() {.gcsafe, raises: [].} =
    d.settle()

proc requestSettle[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  ## Queues a `settle` of `d` for the end of the cascade, or of a cascade of its
  ## own when none runs.
  d.scheduler.postSettle(d.settleJob())
  d.scheduler.drain()

proc startActivity[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  ## Starts the activity of the current state. The code of an activity runs up
  ## to its first `await` here, and it can pause the driver or end the visit.
  ## The new future is then cancelled at once.
  if system.isNil(d.activity) or d.activityHalted:
    return
  let number = d.stateVisit.number
  let future = heldCallback(d.activity)(d.state)
  if system.isNil(future):
    return
  let base = FutureBase(future)
  if d.life == FsmDriverPhase.Closed:
    # The start of the activity closed the driver. No callback: it would hold a
    # driver that has nothing left to tell.
    d.cancelActivity(ActivityHandle(future: base))
    return
  let scheduler = d.scheduler
  let state = d.state
  let callback = proc(udata: pointer) {.gcsafe, raises: [].} =
    if d.life == FsmDriverPhase.Closed:
      return
    d.releaseActivity(base)
    # Cleared before the post, which runs hooks: one of them can end the cascade
    # with a defect, and the next activity must start all the same.
    let ended = d.blocker == base
    if ended:
      d.blocker = nil
    var posted = false
    try:
      if asyncloop.completed(future):
        let event = asyncloop.value(future)
        let livelocks = scheduler.livelocks
        d.ownCascade = true
        d.ownState = state
        scheduler.postExternal(d.activityJob(base, event), d.dropJob(event))
        d.livelocked = scheduler.livelocks != livelocks
      else:
        scheduler.postExternal(d.abortJob(base))
      posted = true
    finally:
      d.ownCascade = false
      if ended and not posted:
        # The settle job starts an activity. That is async code, and it must not
        # run while the defect is in flight, so it gets a callback of its own.
        asyncloop.callSoon(
          proc(udata: pointer) {.gcsafe, raises: [].} =
            d.requestSettle()
        )
    if ended:
      d.requestSettle()
  asyncloop.addCallback(base, callback)
  let activity = ActivityHandle(future: base, callback: callback)
  if fsm_driver.isRunning(d) and d.stateVisit.number == number:
    d.current = activity
  else:
    d.cancelActivity(activity)

proc watchHandoff[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  ## Waits for the cancelled activities. The end of the first one calls `settle`,
  ## which waits for the next one or starts the activity. Arms the report of a
  ## stall one time in a visit. `endingActivities` holds only unfinished ones
  ## here, and a blocker that is finished has no end to wait for.
  if system.isNil(d.blocker) or asyncloop.finished(d.blocker):
    d.blocker = d.endingActivities[0].future
  if d.waitingHandoff:
    return
  d.waitingHandoff = true
  if system.isNil(d.onHandoffStall):
    return
  let number = d.stateVisit.number
  let report = proc() {.gcsafe, raises: [].} =
    if d.waitingHandoff and d.stateVisit.number == number:
      let ending = d.unfinishedActivities
      if ending > 0 and not system.isNil(d.onHandoffStall):
        heldCallback(d.onHandoffStall)(d.state, ending)
  d.stallTimers.startTimer(d.handoffGrace, d.scheduler, report)

func delaysAt[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], slot: int
): lent seq[(Duration, Ev)] =
  if slot == stateSlot:
    result = d.delays[d.state]
  else:
    result = d.groupDelays[slot]

func deadlinesAt[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], slot: int
): seq[(Deadline, Ev)] =
  ## A copy, because a deadline is code of the user. It can add a timer to the
  ## driver, or close it, while `openVisit` goes through the list.
  if slot == stateSlot: d.deadlines[d.state] else: d.groupDeadlines[slot]

proc openVisit[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], slot: int
): bool =
  ## Opens the visit in `slot` and its timers. Returns false if a deadline
  ## paused or closed the driver, or ended the visit. All deadlines run before the
  ## first timer starts, so one that raises a defect leaves the visit closed.
  let number = d.visitAt(slot).number
  d.visitAt(slot).open = true
  var due: seq[(Moment, Ev)]
  var armed = false
  try:
    for (deadline, event) in d.deadlinesAt(slot):
      let moment = deadline()
      if not fsm_driver.isRunning(d) or d.visitAt(slot).number != number:
        return false
      due.add((moment, event))
    for (delay, event) in d.delaysAt(slot):
      d.startVisitTimer(slot, delay, event)
    for (moment, event) in due:
      d.startVisitTimer(slot, delayUntil(moment), event)
    armed = true
  finally:
    if not armed and d.visitAt(slot).number == number:
      d.visitAt(slot).open = false
  true

proc settle[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
) {.gcsafe, raises: [].} =
  ## Runs when a cascade is over: opens the visits that the current state needs
  ## and that are not open, and starts the activity. It runs again after each
  ## step, so it does nothing for a visit that is open.
  if not fsm_driver.isRunning(d):
    return
  for i in 0 ..< fsm_driver.machineOf(d).groups.len:
    if not d.groupVisits[i].open and
        d.state in fsm_driver.machineOf(d).groups[i].states:
      if not d.openVisit(i):
        return
  if not d.stateVisit.open and not d.openVisit(stateSlot):
    return
  # The recovery from a livelock that an event of the activity began. In the same
  # state the activity would give the event again, and so on in each poll. Another
  # state has another activity, which gets one chance.
  if d.ownCascade and d.scheduler.recovering and
      (d.state == d.ownState or d.livelocked):
    d.activityHalted = true
  if system.isNil(d.current.future) and not d.activityHalted:
    d.endingActivities.keepItIf(not asyncloop.finished(it.future))
    if d.handoff == FsmHandoffMode.Sequential and d.endingActivities.len > 0:
      d.watchHandoff()
    else:
      d.endHandoff()
      d.startActivity()

proc pause*[S, T, G, E, C, Ev](
  d: FsmDriver[S, T, G, E, C, Ev],
  grace: Duration = InfiniteDuration,
): Future[void] {.async: (raises: []).}
  ## Pauses a running driver: it keeps `state`, runs no exit effect, cancels the
  ## activity and the timers of its visits and calls `onPause`. `resume` goes on
  ## from there. All that happens before `pause` returns its future. A pause in an
  ## effect calls `onPause` when the step is over, after `onStep`.
  ##
  ## The future waits up to `grace` (default `InfiniteDuration`) for every
  ## cancelled activity and timer to finish teardown. Cancelling the wait ends it
  ## successfully, even if the activity has shielded its cleanup from
  ## cancellation.
  ##
  ## A start or a resume that the scheduler has not run yet is taken back, and no
  ## hook is called for it: the driver is `Fresh` or `Paused` again, as it was. In
  ## each other phase `pause` changes nothing and only waits for the teardown that
  ## is left.
  ##
  ## Do not `await d.pause()` from inside an activity owned by `d` (that waits
  ## on the activity itself and deadlocks), and note that calling `pause`
  ## synchronously before an activity's first `await` completes before that
  ## activity's future is registered.

proc pauseAtTarget[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], request: PauseRequest[S]
) =
  ## Pauses the driver for one `pauseAt`. Each request has a grace of its own, and
  ## a cancelled request ends only its own wait.
  let done = request.done
  if asyncloop.finished(done):
    return
  if d.life == FsmDriverPhase.Closed:
    done.cancelCallback = nil
    done.cancelAndSchedule()
    return
  d.pausing.add(done)
  let pausing = fsm_driver.pause(d, grace = request.grace)
  if asyncloop.finished(done): # onPause cancelled the request or closed the driver.
    d.pausing.keepItIf(it != done)
    asyncloop.cancelSoon(pausing)
    return
  done.cancelCallback = proc(udata: pointer) {.gcsafe, raises: [].} =
    # Without its callback `done` frees what this closure captured, so the code
    # after that works on copies.
    let (request, wait) = (done, pausing)
    request.cancelCallback = nil
    asyncloop.cancelSoon(wait)
    request.cancelAndSchedule()
  asyncloop.addCallback(
    pausing,
    proc(udata: pointer) {.gcsafe, raises: [].} =
      d.pausing.keepItIf(it != done)
      if not asyncloop.finished(done):
        done.cancelCallback = nil
        asyncloop.complete(done),
  )

proc pauseFor[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], state: S) =
  ## Pauses the driver if a `pauseAt` waits for `state`, and completes its future
  ## when the teardown ends. Runs after the effects of the step or of the start
  ## that entered `state`, and before a visit opens.
  var due: seq[PauseRequest[S]]
  for request in d.requests:
    if request.state == state:
      due.add(request)
  if due.len == 0:
    return
  d.requests.keepItIf(it.state != state)
  for request in due:
    d.pauseAtTarget(request)

proc leaveMachine(d: FsmDriver) =
  ## Ends the part of a step in which the machine runs hooks, also when one of them
  ## raised a defect. A driver whose machine has entered a final state is `Final`
  ## then, and its visits are over: a `pause` or a `resume` in a hook has no effect.
  d.inStep = false
  if d.life != FsmDriverPhase.Closed and d.isFinalState(d.state):
    d.life = FsmDriverPhase.Final
    d.endStateVisit()
    d.closeAllGroups()

proc endFinal(d: FsmDriver) =
  ## Ends the open futures of a driver that is final now: it can enter no other
  ## state.
  if d.life == FsmDriverPhase.Final:
    d.cancelRequests()
    d.completeWaiters()

func countsAsStep[S, T, G, E](
    m: FsmMachine[S, T, G, E], state: S, trigger: T, accepted: set[T]
): bool =
  ## True when the event counts as a step of the cascade (see
  ## `FsmMaxCascadeSteps`): some transition can take the trigger. This is the
  ## rule of `compose` too.
  if trigger notin accepted:
    return false
  for arrow in fsm_core.transitions(m, state):
    if trigger in arrow.triggers:
      when G isnot FsmNoGuard:
        if (arrow.guards * arrow.negated) != {}:
          continue
      return true
  false

proc firePause[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  if not system.isNil(d.onPause):
    heldCallback(d.onPause)(d.state)

proc fireClose[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  ## Calls `onClose` for a driver that has something to end: one that has begun
  ## and is not final.
  if d.begun and not d.isFinalState(d.state) and not system.isNil(d.onClose):
    heldCallback(d.onClose)(d.state)

proc disconnectDriver[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  ## Releases all that a closed driver holds of its user: the open futures, the
  ## hooks, the wires and the timers of each state. The context stays, and so do
  ## the cancelled activities that still clean up, without their callbacks. A
  ## later `close` waits for them, and they no longer hold the driver.
  d.cancelRequests()
  let pausing = move(d.pausing)
  for done in pausing:
    asyncloop.cancelSoon(done)
  if fsm_driver.isFinal(d):
    d.completeWaiters()
  let waiters = move(d.waiters)
  for waiter in waiters:
    waiter.cancelCallback = nil
    waiter.cancelAndSchedule()
  d.activity = nil
  d.onStep = nil
  d.onDrop = nil
  d.onPause = nil
  d.onResume = nil
  d.onClose = nil
  d.onAbort = nil
  d.onInvalidEvent = nil
  d.onHandoffStall = nil
  when E isnot FsmNoEffect:
    d.effectWires = nil
  reset(d.delays)
  reset(d.deadlines)
  reset(d.groupDelays)
  reset(d.groupDeadlines)
  for activity in d.endingActivities.mitems:
    if not system.isNil(activity.callback):
      asyncloop.removeCallback(activity.future, activity.callback)
      activity.callback = nil
  d.blocker = nil

proc payHooks[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], sound: bool) =
  ## Does what a `pause` and a `close` in the running step had to put off: the
  ## hooks, in the order of the two calls, and then the release of a closed
  ## driver. A step that ends in a final state owes no hook. A step that is not
  ## `sound` ends with a defect in flight. Then no hook runs, because it could
  ## start asynchronous code, and the release stays.
  let (pauses, closes) = (d.owesPause, d.owesClose)
  d.owesPause = false
  d.owesClose = false
  try:
    if sound and pauses and not fsm_driver.isFinal(d):
      d.firePause()
    if sound and closes:
      d.fireClose()
  finally:
    if closes:
      d.disconnectDriver()

proc endStep[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], sound: bool) =
  ## Ends a step or a start, after `onStep`: `payHooks`, and then the open futures
  ## of a driver that is final now.
  d.payHooks(sound)
  d.endFinal()

proc dispatchEffects[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], effects: set[E]
) =
  ## Runs the wires of `effects`. An event factory is code of the user, so a wire
  ## can add another one, or close the driver, which clears them all.
  for effect in effects:
    if d.life == FsmDriverPhase.Closed:
      return
    for i in 0 ..< d.effectWires[effect].len:
      heldCallback(d.effectWires[effect][i])()
      if d.life == FsmDriverPhase.Closed:
        return

proc dispatchEntries[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], source, target: S, starting: bool
) =
  for i in 0 .. fsm_driver.machineOf(d).groups.high:
    let group {.cursor.} = fsm_driver.machineOf(d).groups[i]
    if target in group.states and (starting or source notin group.states):
      d.dispatchEffects(group.entries)
  d.dispatchEffects(fsm_driver.machineOf(d).entryEffects(target))

proc dispatchStep[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], tr: FsmTransition[S, T, G, E]
) =
  ## Runs the wires of a fired transition, in the order of `stepEffects`. An
  ## effect that runs in two phases of the step runs its wires two times.
  if not tr.internal:
    d.dispatchEffects(fsm_driver.machineOf(d).exitEffects(tr.source))
    for i in countdown(fsm_driver.machineOf(d).groups.high, 0):
      let group {.cursor.} = fsm_driver.machineOf(d).groups[i]
      if tr.source in group.states and tr.target notin group.states:
        d.dispatchEffects(group.exits)
  d.dispatchEffects(tr.effects)
  if not tr.internal:
    d.dispatchEntries(tr.source, tr.target, false)

proc endLeftVisits[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], source: S
) =
  ## Ends the visit of `source`, which the machine has left, and the visit of each
  ## group that it left with it.
  d.endStateVisit()
  for i in 0 ..< fsm_driver.machineOf(d).groups.len:
    if source in fsm_driver.machineOf(d).groups[i].states and
        d.state notin fsm_driver.machineOf(d).groups[i].states:
      d.closeGroupVisit(i)

proc handleEvent[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], event: Ev, own: bool
) {.gcsafe, raises: [].} =
  ## Steps the machine with `event`, then ends each visit that the step left.
  ## `own` marks an event that the activity of the driver returned: it can only
  ## be a local trigger of the state. The new visits open in `settle`, when the
  ## cascade is over.
  if not fsm_driver.isRunning(d):
    d.drop(event)
    return
  let trigger: T = when Ev is T: event else: event.trigger
  if own and trigger notin fsm_driver.machineOf(d).triggers(d.state):
    d.activityHalted = true
    inc d.invalidEvents
    if not system.isNil(d.onInvalidEvent):
      heldCallback(d.onInvalidEvent)(d.state, event)
    return
  let accepted =
    if own:
      fsm_driver.machineOf(d).triggers(d.state)
    else:
      fsm_driver.machineOf(d).accepts(d.state)
  if fsm_driver.machineOf(d).countsAsStep(d.state, trigger, accepted):
    if not d.scheduler.countStep():
      # The scheduler drops the event together with the queued ones. The driver
      # keeps its state, and the recovery of the scheduler settles it.
      d.scheduler.postSettle(d.settleJob())
      return
  let prevState = d.state
  let visit = d.stateVisit.number
  var fired: FsmFiredTransition[S, T, G, E]
  var left = false # The step ends the visit of `prevState`.
  var sound = false
  d.inStep = true
  try:
    try:
      fired = d.doStep(d.shared, d.ctxBox.value, d.state, event, accepted)
      left = fired.handled and not fired.transition.internal
      # The wires are a part of the step, as in `takeStart`: a pause in an event
      # factory calls its hook after `onStep`, like a pause in an effect.
      when E isnot FsmNoEffect:
        if fired.handled and not system.isNil(d.effectWires):
          d.dispatchStep(fired.transition)
    finally:
      d.leaveMachine()
      # A hook can raise a defect when the machine is in the new state already. The
      # old visits end all the same, or their timers would fire in that state.
      if left or d.state != prevState:
        d.endLeftVisits(prevState)
    if own and not fired.handled and d.stateVisit.number == visit:
      # The state accepts the trigger, but no transition fired. The visit stays
      # open, so `settle` would start the activity again at once, and a prompt
      # activity would spin: each lap is a new external job, and the step limit
      # of the scheduler never trips. Halt the activity for this visit.
      d.activityHalted = true
    if not system.isNil(d.onStep):
      heldCallback(d.onStep)(event, fired)
    sound = true
  finally:
    d.endStep(sound)
  if left:
    d.pauseFor(d.state)
  d.scheduler.postSettle(d.settleJob())

proc handleJob[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], event: Ev): Job =
  result = proc() {.gcsafe, raises: [].} =
    d.handleEvent(event, own = false)

proc dropStartEvent[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], event: Ev, gen: uint64
) =
  ## Drops an event of `start(event)` or `resume(event)` that waited for the start.
  if d.startGen == gen and d.pendingStartEvents > 0:
    dec d.pendingStartEvents
  d.drop(event)

proc queueStartEvent[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], event: Ev) =
  ## Queues `event` behind the start job of `d`. A `pause` or a `close` that comes
  ## first takes the start back, and then the event is dropped.
  let gen = d.startGen
  inc d.pendingStartEvents
  d.scheduler.postStartEvent(
    proc() {.gcsafe, raises: [].} =
      if d.startGen != gen:
        d.drop(event)
        return
      if d.pendingStartEvents > 0:
        dec d.pendingStartEvents
      d.handleEvent(event, own = false),
    proc() {.gcsafe, raises: [].} =
      d.dropStartEvent(event, gen),
  )

proc post*[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], event: Ev) =
  ## Delivers `event` to the driver (within the active cascade if one is running).
  ## A driver that is not `Running` when the turn of the event comes drops it.
  if d.life == FsmDriverPhase.Closed or d.scheduler.discarding:
    inc d.dropped
    return
  if d.pendingStartEvents > 0 and
      fsm_driver.phase(d) == FsmDriverPhase.Starting and
      d.scheduler.hasStartEvents and
      (d.startedInStart or not d.scheduler.inStart):
    d.queueStartEvent(event)
  else:
    d.scheduler.schedule(d.handleJob(event), d.dropJob(event))

# --- Live circuits ----------------------------------------------------------------

proc addEffectWire[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], effect: E, job: Job
) =
  when E is FsmNoEffect:
    {.error: "cannot wire a machine without effects".}
  else:
    if system.isNil(d.effectWires):
      system.new(d.effectWires)
    d.effectWires[effect].add(job)

proc postOnEffect[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], event: Ev
): Job =
  result = proc() {.gcsafe, raises: [].} = d.post(event)

proc wire*[S1, T1, G1, E1, C1, Ev1, S2, T2, G2, E2, C2, Ev2](
    src: FsmDriver[S1, T1, G1, E1, C1, Ev1], effect: E1,
    dst: FsmDriver[S2, T2, G2, E2, C2, Ev2], event: Ev2
) =
  ## Posts `event` to `dst` each time `src` executes `effect`. The wires run
  ## after all effects of the start or of the step, in the order in which those
  ## ran, and the wires of one effect in the order of their registration. That is
  ## the order of `compose`. Both drivers must share a scheduler.
  if fsm_driver.isClosed(src) or fsm_driver.isClosed(dst):
    return
  doAssert src.scheduler == dst.scheduler, "wired drivers must share a scheduler"
  src.addEffectWire(effect, dst.postOnEffect(event))

proc wire*[S1, T1, G1, E1, C1, Ev1, S2; T2: enum; G2, E2, C2](
    src: FsmDriver[S1, T1, G1, E1, C1, Ev1], effect: E1,
    dst: FsmDriver[S2, T2, G2, E2, C2, T2], trigger: T2
) =
  ## Posts `trigger` to `dst` each time `src` executes `effect`, for a driver
  ## whose events are its triggers.
  fsm_driver.wire(src, effect, dst, event = trigger)

proc wire*[S1, T1, G1, E1, C1, Ev1, S2, T2, G2, E2, C2, Ev2](
    src: FsmDriver[S1, T1, G1, E1, C1, Ev1], effect: E1,
    dst: FsmDriver[S2, T2, G2, E2, C2, Ev2],
    factory: proc(): Ev2 {.gcsafe, raises: [].}
) =
  ## Posts the result of `factory` to `dst` each time `src` executes `effect`.
  ## `factory` runs after all effects of the start or of the step.
  if fsm_driver.isClosed(src) or fsm_driver.isClosed(dst):
    return
  doAssert src.scheduler == dst.scheduler, "wired drivers must share a scheduler"
  doAssert not system.isNil(factory), "wire event factory must not be nil"
  src.addEffectWire(effect, proc() {.gcsafe, raises: [].} =
    if not fsm_driver.isClosed(dst):
      dst.post(factory())
  )

type LivePart = object
  ## A driver as a part of a circuit, by the ids of its model.
  install: proc(effect: int, job: Job) {.gcsafe, raises: [].}
  delivery: proc(trigger: int): Job {.gcsafe, raises: [].}
    ## Nil for a driver with payload events: a circuit has bare triggers only.

proc livePartOf[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]): LivePart =
  # `bindCircuit` compares the machines first, so each id is a valid ordinal.
  when E isnot FsmNoEffect:
    result.install = proc(effect: int, job: Job) = d.addEffectWire(E(effect), job)
  when Ev is T:
    result.delivery = proc(trigger: int): Job = d.postOnEffect(T(trigger))

proc bindCircuit*[D: tuple](net: FsmCircuit, drivers: D) =
  ## Wires live drivers with the wires of `net`, the value that `compose` takes:
  ##
  ## ```nim
  ## doAssert verify(compose(net)).ok
  ## net.bindCircuit((client: dc, worker: dw))
  ## sched.cascade:
  ##   dc.start()
  ##   dw.start()
  ## ```
  ##
  ## `drivers` is a tuple with the names and the order of the parts. All drivers
  ## must share a scheduler and run the machines of the parts. The machines are
  ## compared without their source locations, so a machine that is declared in
  ## two places still matches.
  ##
  ## Bind each driver one time, before `start` and `restore`, and start the parts
  ## in their order in one `cascade`. A driver that is bound already or not
  ## `Fresh` raises `AssertionDefect`, as each other mistake does: the running
  ## circuit would not be the verified one. Everything is checked before the first
  ## wire is added, so a refused binding adds none.
  ##
  ## A wire of `net` carries a bare trigger. A driver with payload events can be
  ## the source of such a wire; to post to it, use `wire` with an event or a
  ## factory.
  validateCircuit(net)
  var scheduler: FsmScheduler
  var parts: seq[LivePart]
  var seen: seq[pointer]
  for name, driver in fieldPairs(drivers):
    let i = parts.len
    doAssert i < net.names.len and net.names[i] == name,
      "`bindCircuit` got a driver `" & name & "` where the circuit has " &
        (if i < net.names.len: "the part `" & net.names[i] & "`" else: "no part")
    doAssert not system.isNil(driver), "the driver of the part `" & name & "` is nil"
    doAssert driver.life != FsmDriverPhase.Closed,
      "the driver of the part `" & name & "` is closed"
    doAssert not driver.bound,
      "the driver of the part `" & name & "` is bound to a circuit already"
    doAssert fsm_driver.phase(driver) == FsmDriverPhase.Fresh,
      "the driver of the part `" & name &
        "` has begun; bind the circuit before `start` and `restore`"
    if i == 0:
      scheduler = driver.scheduler
    doAssert driver.scheduler == scheduler,
      "the driver of the part `" & name & "` has another scheduler than the first part"
    doAssert cast[pointer](driver) notin seen,
      "the driver of the part `" & name & "` is the driver of another part too"
    seen.add(cast[pointer](driver))
    doAssert sameMachine(
      fsm_erasure.toModel(fsm_driver.machineOf(driver)), net.parts[i]
    ),
      "the driver of the part `" & name & "` runs another machine than the circuit has"
    parts.add(livePartOf(driver))
  doAssert parts.len == net.parts.len,
    "`bindCircuit` got " & $parts.len & " drivers for " & $net.parts.len & " parts"
  for edge in net.wires:
    doAssert not system.isNil(parts[edge.toPart].delivery),
      "a circuit wire carries a bare trigger, but the driver of the part `" &
        net.names[edge.toPart] & "` takes payload events; use `wire` for it"
  for name, driver in fieldPairs(drivers):
    driver.bound = true
  for edge in net.wires:
    let job = parts[edge.toPart].delivery(edge.trigger)
    parts[edge.fromPart].install(edge.effect, job)

proc takeStart[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  ## Runs the start transition: the first start of a driver.
  d.begun = true
  var sound = false
  d.inStep = true
  try:
    try:
      d.doStart(d.shared, d.ctxBox.value, d.state)
      when E isnot FsmNoEffect:
        if not system.isNil(d.effectWires):
          d.dispatchEffects(fsm_driver.machineOf(d).startEffects)
          d.dispatchEntries(d.state, d.state, true)
    finally:
      d.leaveMachine()
    sound = true
  finally:
    d.endStep(sound)
  d.pauseFor(d.state)

proc startJob[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], gen: uint64
): Job =
  ## Makes a driver `Running`, unless something took the start back. A driver that
  ## has not begun runs the start transition, and each other one `onResume`.
  result = proc() {.gcsafe, raises: [].} =
    if d.life != FsmDriverPhase.Starting or d.startGen != gen:
      return
    d.life = FsmDriverPhase.Running
    d.startedInStart = false
    if not d.begun:
      d.takeStart()
    elif not system.isNil(d.onResume):
      heldCallback(d.onResume)(d.state)
    d.scheduler.postSettle(d.settleJob())

proc leavePhase(d: FsmDriver, phase: FsmDriverPhase) =
  ## Moves the driver to `phase`, and takes back what waits for an older start.
  d.life = phase
  inc d.startGen
  d.pendingStartEvents = 0
  d.startedInStart = false

proc queueStart[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  ## Queues the job that makes a `Fresh` or `Paused` driver `Running`.
  d.origin = fsm_driver.phase(d)
  d.leavePhase(FsmDriverPhase.Starting)
  d.queuedStart = d.scheduler.startStamp
  d.scheduler.postStart(d.startJob(d.startGen))

proc startWith[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], source: FsmDriverPhase, event: Ev
) =
  ## `start(event)` and `resume(event)`: starts a driver that is in `source`, and
  ## delivers `event` when the starts and all that they cause are over.
  if d.scheduler.discarding:
    inc d.dropped
    return
  let phase = fsm_driver.phase(d)
  if phase == source:
    d.scheduler.cascade:
      d.queueStart()
      d.startedInStart = d.scheduler.inStart
      d.queueStartEvent(event)
  elif phase == FsmDriverPhase.Starting:
    if d.scheduler.inStart:
      d.startedInStart = true
    d.queueStartEvent(event)
  elif phase == FsmDriverPhase.Running:
    d.post(event)
  else:
    d.drop(event)

proc start*[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  ## Starts a `Fresh` driver: runs the start transition with its start and entry
  ## effects, and then opens the visits of the state.
  ##
  ## In each other phase it starts nothing. It does not resume a `Paused` driver:
  ## that is `resume`. On a `Running` driver it only opens what is missing after a
  ## defect of a hook cut off a cascade. A call from `onDrop` while the scheduler
  ## drops the events of a livelock does nothing.
  if d.scheduler.discarding:
    return
  case fsm_driver.phase(d)
  of FsmDriverPhase.Fresh:
    d.queueStart()
  of FsmDriverPhase.Running:
    d.requestSettle()
  else:
    discard

proc start*[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], event: Ev) =
  ## Starts a `Fresh` driver and steps with `event` once start cascades have
  ## settled (before opening the visit). A driver that is `Starting` or `Running`
  ## already gets the event as from `post`, behind the events of earlier starts. A
  ## `Paused`, `Final` or `Closed` driver drops it.
  d.startWith(FsmDriverPhase.Fresh, event)

proc resume*[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  ## Goes on with a `Paused` driver, also after `restore`: calls `onResume` with
  ## the state, and then opens the visits of the state. It runs no start or entry
  ## effect. A driver whose start was paused before it ran is `Fresh`, and `start`
  ## is the call for it.
  ##
  ## In each other phase it does nothing, and so does a call from `onDrop` while
  ## the scheduler drops the events of a livelock.
  if d.scheduler.discarding:
    return
  if fsm_driver.phase(d) == FsmDriverPhase.Paused:
    d.queueStart()

proc resume*[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], event: Ev) =
  ## Goes on with a `Paused` driver and steps with `event` once `onResume` and what
  ## it causes have settled (before opening the visit). A driver that is `Starting`
  ## or `Running` already gets the event as from `post`. A `Fresh`, `Final` or
  ## `Closed` driver drops it.
  d.startWith(FsmDriverPhase.Paused, event)

proc endingFutures[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
): seq[FutureBase] =
  ## The activities and the timers that are cancelled and not finished.
  d.pruneEnding()
  for activity in d.endingActivities:
    result.add(activity.future)
  result.add(d.endingTimers)

proc beginPause[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
): seq[FutureBase] =
  ## Does all of a `pause` but the wait, and gives the futures to wait for.
  if d.life == FsmDriverPhase.Starting:
    # Nothing has run and no visit is open, so the driver only goes back.
    d.leavePhase(d.origin)
  elif d.life == FsmDriverPhase.Running:
    d.leavePhase(FsmDriverPhase.Paused)
    d.endStateVisit()
    d.closeAllGroups()
    if d.inStep:
      d.owesPause = true
    else:
      d.firePause()
  d.endingFutures()

proc pause*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev],
    grace: Duration = InfiniteDuration,
): Future[void] {.async: (raises: []).} =
  let pending = d.beginPause()
  await waitEnding(pending, grace)
  d.pruneEnding()

proc beginClose[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
): seq[FutureBase] =
  ## Does all of a `close` but the wait, and gives the futures to wait for.
  if d.life != FsmDriverPhase.Closed:
    d.leavePhase(FsmDriverPhase.Closed)
    d.endStateVisit()
    d.closeAllGroups()
    if d.inStep or d.owesPause:
      # In a step, and in its `onStep` when the step owes `onPause`, the hook and
      # the release wait for `payHooks`.
      d.owesClose = true
    else:
      try:
        d.fireClose()
      finally:
        d.disconnectDriver()
  d.endingFutures()

proc close*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], grace: Duration = InfiniteDuration
): Future[void] {.async: (raises: []).} =
  ## Ends the driver for good and releases what it holds of its user, so that
  ## no reference cycle through a hook, a timer or a wire stays under
  ## `--mm:arc`. `close` cancels the activity and the timers, calls `onClose` (see
  ## there; it does not call `onPause`), clears each hook, timer registration and
  ## outgoing wire, cancels the open futures of `pauseAt` and `waitFinal`, and
  ## waits for the teardown by the rules of `pause`: up to `grace`, and a cancelled
  ## wait ends successfully.
  ##
  ## A closed driver does not run again. `start`, `resume`, `restore`, `after`,
  ## `at`, `afterGroup`, `atGroup` and `wire` do nothing, and an event is only
  ## counted in `dropped`. `bindCircuit` raises, because a circuit without one of
  ## its parts is another circuit.
  ##
  ## An activity that is still in its cleanup when `grace` ends stays in
  ## `snapshot.endingActivities`, and another `close` waits for it. The context
  ## stays readable, so a context that holds the driver is a cycle that its owner
  ## must break.
  ##
  ## Do not `await d.close()` from inside an activity owned by `d`.
  let pending = d.beginClose()
  await waitEnding(pending, grace)
  d.pruneEnding()

proc startCircuit*[D: tuple](drivers: D) =
  ## Starts each driver of `drivers`, the tuple that `bindCircuit` takes, in one
  ## `cascade`: all start transitions run before the first event that one of them
  ## posts. That is the start that `compose` computes. `start` tells what the call
  ## does to a driver that is not `Fresh`.
  ##
  ## Raises `AssertionDefect` when a driver is nil or has another scheduler than
  ## the first one, and then it starts none.
  var shared: FsmScheduler
  for name, driver in fieldPairs(drivers):
    doAssert not system.isNil(driver), "the driver of the part `" & name & "` is nil"
    if system.isNil(shared):
      shared = driver.scheduler
    doAssert driver.scheduler == shared,
      "the driver of the part `" & name & "` has another scheduler than the first part"
  if system.isNil(shared):
    return # A tuple with no driver.
  shared.cascade:
    for driver in fields(drivers):
      fsm_driver.start(driver)

proc closeCircuit*[D: tuple](
    drivers: D, grace: Duration = InfiniteDuration
): Future[void] {.async: (raises: []).} =
  ## Closes each driver of `drivers`, the tuple that `bindCircuit` takes, in its
  ## order, and then waits for all of them together: `grace` is the bound of the
  ## whole wait. `close` tells what happens to one driver, and the drivers can be in
  ## any phase and on any scheduler. A nil driver is left out.
  ##
  ## The drivers of a circuit hold each other through their wires. Under `--mm:arc`
  ## this call is what frees them.
  var pending: seq[FutureBase]
  for driver in fields(drivers):
    if not system.isNil(driver):
      pending.add(driver.beginClose())
  await waitEnding(pending, grace)
  for driver in fields(drivers):
    if not system.isNil(driver):
      driver.pruneEnding()

proc pauseAt*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev],
    state: S,
    grace: Duration = InfiniteDuration,
): Future[void].Raising([CancelledError]) =
  ## Pauses the driver the next time a non-internal transition (or the start)
  ## enters `state`, after entry effects and before opening the visit. The future
  ## completes when the teardown is over, or after `grace` (default
  ## `InfiniteDuration`).
  ##
  ## The future is cancelled (`CancelledError`) when the driver is in a final state
  ## or closed, now or before it gets to `state`. So it never completes for a
  ## `state` that is final itself: use `waitFinal` there.
  let done = Future[void].Raising([CancelledError]).init(
      "fefsm.pauseAt", {FutureFlag.OwnCancelSchedule}
    )
  if fsm_driver.phase(d) in {FsmDriverPhase.Final, FsmDriverPhase.Closed}:
    done.cancelAndSchedule()
    return done
  done.cancelCallback = proc(udata: pointer) {.gcsafe, raises: [].} =
    let (driver, request) = (d, done) # Copies, as in `pauseAtTarget`.
    request.cancelCallback = nil
    driver.requests.keepItIf(it.done != request)
    request.cancelAndSchedule()
  d.requests.add(PauseRequest[S](state: state, grace: grace, done: done))
  done

proc waitFinal*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
): Future[void].Raising([CancelledError]) =
  ## Completes once the driver reaches any final state, or at once when it is in
  ## one, closed or not. A closed driver that is not final cancels it.
  let waiter = Future[void].Raising([CancelledError]).init("fefsm.waitFinal")
  if fsm_driver.isFinal(d):
    asyncloop.complete(waiter)
    return waiter
  if d.life == FsmDriverPhase.Closed:
    waiter.cancelAndSchedule()
    return waiter
  waiter.cancelCallback = proc(udata: pointer) {.gcsafe, raises: [].} =
    let (driver, wait) = (d, waiter) # Copies, as in `pauseAtTarget`.
    wait.cancelCallback = nil
    driver.waiters.keepItIf(it != wait)
  d.waiters.add(waiter)
  waiter

# --- The `drive` macro --------------------------------------------------------------

const reservedNames =
  ["state", "guard", "effect", "driver", "scheduler", "handoff", "result"]
  ## The names that the code of `drive` uses for its own parameters.

macro driveFor(
    machine: typed,
    context, eventArg: untyped,
    constructor: static string,
    body: untyped,
): untyped =
  if context[1].kind == nnkVarTy:
    error(
      "`drive` requires a reference/value handle context (not `var`); use `implement` for stack-allocated `var` contexts",
      context[1],
    )
  let place = newEmptyNode()
  place.copyLineInfo(machine)
  let target = hookTargetOf(
    machine, context, eventArg, "drive", reservedNames, withTriggers = true
  )
  let spec = parseDrive(
    target,
    constructor,
    body,
    DriveSyms(
      driverType: bindSym"FsmDriver",
      handoffMode: bindSym"FsmHandoffMode",
      newDriver: bindSym"newFsmDriver",
      liveCtxBox: bindSym"fefsmLiveCtxBox",
      after: bindSym"after",
      at: bindSym"at",
      afterGroup: bindSym"afterGroup",
      atGroup: bindSym"atGroup",
    ),
  )
  result = emitDrive(spec, eventArg, body)
  result.placeExports(place)

proc isQualIdentNode(n: NimNode): bool =
  case n.kind
  of nnkIdent, nnkSym:
    true
  of nnkDotExpr:
    n.len == 2 and isQualIdentNode(n[0]) and n[1].kind in {nnkIdent, nnkSym}
  else:
    false

macro drive*(head, body: untyped): untyped =
  ## Binds a machine (or machine type) to a context for asynchronous `chronos`
  ## execution, generating `gcsafe` hooks, an exported `proc newName*(...)`
  ## driver constructor, and (when not already declared in scope) exported
  ## `NameDriver*` and `NameFired*` type aliases:
  ##
  ## * `drive send(t: Task):` → `proc newSend*(t: Task, scheduler = nil, handoff = ...)`
  ## * `drive poll(s: Search, r: Reply):` → payload event type `Reply`
  ## * `drive FetchMachine(job: Job):` → `proc newFetchMachine*(m, job, ...)`
  ##
  ## The timers `after` and `at` take a state or a set of states, and `afterGroup`
  ## and `atGroup` take the name of a group, bare or in quotes. A name that the
  ## machine does not have is an error: of the compiler for a constant machine, and
  ## an `AssertionDefect` in the constructor for each other one.
  ##
  ## `onPause`, `onResume` and `onClose` take the state (`onPause st:`) or nothing
  ## (`onPause:`). Neither form holds the driver, so there is no cycle under
  ## `--mm:arc`. `onHandoffStall(state, count):` reports a handoff that takes longer
  ## than the `handoffGrace` of the driver.
  ##
  ## For `const` and module-level `let` machines, the generated constructor is
  ## `{.gcsafe.}` and shares one atomically refcounted `FsmSharedMachine` across all
  ## drivers and threads. Driving a mutable `var` machine reads the current `var` on
  ## each construction (inherently non-gcsafe).
  checkHead(head, "drive")
  var base = head[0]
  if base.kind == nnkBracketExpr and base.len >= 1:
    base = base[0]
  if not isQualIdentNode(base):
    error("expected machine name (e.g. `send`, `mymodule.send`, or `MyMachine[S]`)", head[0])
  let name = if base.kind == nnkDotExpr: base[1] else: base
  let machineName = $name
  let constructor =
    constructorPrefix & machineName[0].toUpperAscii & machineName[1 .. ^1]
  newStmtList(
    topLevelCheck("drive", head),
    newCall(
      bindSym"driveFor",
      head[0],
      head[1],
      (if head.len == 3: head[2] else: newEmptyNode()),
      newLit(constructor),
      body,
    ),
  )
