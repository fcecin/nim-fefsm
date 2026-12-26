## Asynchronous Chronos driver (`FsmDriver`, `FsmScheduler`, `drive`).
##
## Note: `fefsm/fsm_driver` is an optional, evolving runtime layer (the core
## `fefsm` transition-table and verification API is SemVer-frozen at 3.x).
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
##   fires no transition (only on a machine that `verify` does not pass, or when
##   the guards break a constraint in a build that does not check it) is stepped
##   as an unhandled event, and it also halts the activity for that visit.
## * **Shared machines:** Drivers hold a `FsmSharedMachine` reference, avoiding
##   per-driver copies of transition tables and source metadata.
## * **Cascades:** Drivers sharing a `FsmScheduler` execute cascades in FIFO order
##   matching `fefsm/fsm_composition`, bounded by `FsmMaxCascadeSteps`. A cascade
##   over the bound is a livelock: the scheduler drops its events, takes back
##   queued starts, pauses every running driver that stepped in the failed
##   cascade (`onPause`), counts it in `livelocks`, and calls `onLivelock` with
##   `FsmLivelock.refused` naming the refused step. The owner decides whether to
##   `resume` or `close` each driver. `restore` takes a fresh driver only, so a
##   saved state needs a new one.
## * **`drive` macro:** Binds hooks, activities, and timers in one block and
##   emits a real exported `proc newFoo*(...)` constructor (not a template),
##   preserving full cross-module encapsulation of private context fields and
##   helpers.

{.push raises: [].}

import std/[macros, sequtils, strutils]
import chronos/[asyncloop, timer]
import ./[fsm_core, fsm_implementation]
import ./private/[drivegen, futures, hookgen, hooks, modelops, parts, scheduler, subsets]
import ./private/shared as shared_box
from ./fsm_erasure import toModel
from ./private/circuit import
  FsmCircuit, FsmVerifiedCircuit, circuitOf, isVerified, validateCircuit

export asyncloop, timer, fsm_implementation.implement
export shared_box
export FsmVerifiedCircuit, circuitOf, isVerified
export
  scheduler.FsmScheduler, scheduler.new, scheduler.cascade, scheduler.limit,
  scheduler.`limit=`, scheduler.livelocks, scheduler.FsmLivelock,
  scheduler.FsmLivelockKind
export futures.FsmClockDomain, futures.FsmClock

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
    ## `restore`, `close`, a final state, and a livelock are all that move it.
    Fresh ## Not started yet. `start` runs the start transition.
    Starting
      ## `start` or `resume` was called, and the scheduler has not run it yet. Only
      ## a `cascade` closure or a hook that a running cascade calls can see this phase.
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
    visitOpenedAt*: Moment
      ## Monotonic moment when the current state visit opened (or the last
      ## visit with unfinished `endingActivities`), meaningful when
      ## `hasVisitOpenedAt` is true.
    hasVisitOpenedAt*: bool
      ## True when a state visit is currently open or cancelled activities from
      ## the last opened visit are still ending.
    armedTimers*: int ## Timers of the state visit.
    armedGroupTimers*: int ## Timers of all group visits.
    activityActive*: bool ## The activity of the state runs.
    activityHalted*: bool
      ## The activity does not start again in this visit: it was cancelled from
      ## outside, or its last event was invalid or fired nothing.
    endingActivities*: int ## Cancelled activities whose cleanup still runs.
    endingTimers*: int ## Cancelled timers that have not finished.
    waitingHandoff*: bool
      ## The activity of the state waits for `endingActivities` to finish.
    dropped*: int
    aborted*: int
    invalidEvents*: int
    unhandledEvents*: int
    skippedActivities*: int

  ActivityHandle = object
    # An activity, and the callback that tells the driver of its end. `close`
    # takes the callback off an activity that outlives the driver.
    future: FutureBase
    callback: CallbackFunc
    cancelledAt: Moment
    reported: bool

  Visit = object
    # One visit of a state or of a group.
    number: uint64 # Counts visits. A timer of an older visit is dropped.
    open: bool # The timers of the visit are armed.
    openedAt: Moment # Monotonic moment when this visit opened (for `visitOpenedAt`).
    hasOpenedAt: bool
    timers: seq[FutureBase]

  FsmDriver*[S, T, G, E, C, Ev] = ref object
    ## Asynchronous Chronos runtime for a `FsmMachine[S, T, G, E]` and context `C`.
    ## Owns the active state, visit generation, async activities, state/group
    ## timers, lifecycle hooks, and cascade `FsmScheduler` binding.
    shared: FsmSharedMachine[S, T, G, E]
    ctxBox: FsmLiveBox[C]
    state: S
    scheduler: FsmScheduler
    clockVal: FsmClock
    handoff: FsmHandoffMode
    doStart: proc(
      m: FsmSharedMachine[S, T, G, E], ctx: var C, state: var S
    ) {.nimcall, gcsafe, raises: [].}
    doStep: proc(
      m: FsmSharedMachine[S, T, G, E],
      ctx: var C,
      state: var S,
      event: Ev,
    ): FsmFiredTransition[S, T, G, E] {.nimcall, gcsafe, raises: [].}
    triggerOf: proc(event: Ev): T {.nimcall, gcsafe, raises: [].}
      # Extracts the trigger of an event in the constructor's module, so a private
      # `trigger` field on a payload event still works when another module drives it.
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
      ## queued events of a cascade that a defect ends, and of a `cascade` batch that a
      ## defect leaves when no other cascade runs, are gone with no count, because no
      ## hook runs then. A hook that a running cascade calls keeps the batch when it
      ## catches the defect of its own `cascade`.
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
      ## Called when a cancelled activity's teardown exceeds `handoffGrace`
      ## (measured from cancellation across visits) while a sequential handoff
      ## is waiting; each stalled activity triggers at most one report. The
      ## driver goes on waiting. Set it before the wait begins.
    droppedCount: int
    abortedCount: int
    invalidEventsCount: int
    unhandledEventsCount: int
    skippedActivitiesCount: int
    settleQueued: bool
    settleAbortGen: uint64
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
    owesDeferredPause: bool # A livelock or `live.pause` moved `d` to `Paused` and owes `onPause`.
    owesDeferredClose: bool # `live.close` moved `d` to `Closed` and owes `onClose`/disconnect.
    steppedCascade: uint64 # Last `scheduler.cascadeGen` in which this driver registered.
    startedInStart: bool
      # `start(event)` came from a start effect of another driver. An event that
      # a start effect posts then goes behind the start event too.
    queuedStart: StartStamp
      # When the start job was queued. A defect and a livelock both drop queued
      # starts, making this stamp stale; a driver still in `Starting` reverts to
      # its prior phase, and queued start events are gone too.
    startGen: uint64
      # Counts each start, resume, pause and close. A queued start job or start
      # event with an older value belongs to a start that was taken back.
    pendingStartEvents: int
      # Events of `start(event)` and `resume(event)` (or batched/queued posts
      # behind them) that still wait and were not taken back by `pause`.
    tiedEventWaits: bool
      # One of them is the event of the call that queued the current start. A
      # `pause` takes it back. The others wait on.
    startEventAbortGen: uint64
      # `scheduler.abortGen` when `pendingStartEvents` was last updated. A defect
      # or livelock increments `abortGen` and clears queues without callbacks,
      # invalidating stale counts.
    startEventJob: uint64
      # `scheduler.jobGen` of the job in which an event was queued behind the start
      # events, or in which a `cascade` batch of a hook posted, so a later `post` in
      # the same hook preserves call order. It holds also after a `pause`.

    # The visit of the current state, and the futures that it owns.
    activityHalted: bool # The activity does not start again in this visit.
    waitingHandoff: bool # The activity of the visit waits for `blocker`.
    skipsActivity: bool # True when the waiting state can launch an activity.
    activityStates: set[S]
      # States that may have an activity (`drive` narrows this to states with an
      # `activity` clause; manually wired drivers default to all states).
    declaredActivity: pointer
      # Code pointer of the `activity` set by `drive`, or nil. `activityStates`
      # applies only while `d.activity` still points to that proc.
    current: ActivityHandle # The running activity.
    endingActivities: seq[ActivityHandle] # Cancelled and not finished; `pause` waits.
    endingTimers: seq[FutureBase]
    stateVisit: Visit
    delays: seq[(S, Duration, Ev, FsmClockDomain)]
    deadlines: seq[(S, Deadline, Ev, FsmClockDomain)]
    closedTriggers: set[T] # Wired triggers of a closed circuit that timers cannot emit.

    # The same for each group, by the index of the group in the machine.
    groupVisits: seq[Visit]
    groupDelays: seq[seq[(Duration, Ev, FsmClockDomain)]]
    groupDeadlines: seq[seq[(Deadline, Ev, FsmClockDomain)]]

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
    clock: FsmClock = nil,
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
      if not setEmpty(fsm_core.lifecycleEffects(shared_box.machineOf(shared))):
        raiseAssert "machine has start, state, or group effects, which require a 2-argument proc `runEffect(ctx, effect)`"
  let groupCount = system.len(fsm_core.groups(shared_box.machineOf(shared)))
  result = FsmDriver[S, T, G, E, C, Ev](
    shared: shared,
    ctxBox: FsmLiveBox[C](value: ctx),
    state: shared_box.machineOf(shared).initial,
    scheduler: if system.isNil(scheduler): newFsmScheduler() else: scheduler,
    clockVal: clock,
    handoff: handoff,
    handoffGrace: timer.seconds(30),
    activityStates: {system.low(S) .. system.high(S)},
    doStart: proc(
        m: FsmSharedMachine[S, T, G, E], ctx: var C, state: var S
    ) {.nimcall, gcsafe, raises: [].} =
      fsm_core.start(shared_box.machineOf(m), ctx, state),
    doStep: proc(
        m: FsmSharedMachine[S, T, G, E],
        ctx: var C,
        state: var S,
        event: Ev,
    ): FsmFiredTransition[S, T, G, E] {.nimcall, gcsafe, raises: [].} =
      fsm_core.step(shared_box.machineOf(m), ctx, state, event),
    triggerOf: proc(event: Ev): T {.nimcall, gcsafe, raises: [].} =
      (when Ev is T: event else: event.trigger),
    groupVisits: system.newSeq[Visit](groupCount),
    groupDelays: system.newSeq[seq[(Duration, Ev, FsmClockDomain)]](groupCount),
    groupDeadlines: system.newSeq[seq[(Deadline, Ev, FsmClockDomain)]](groupCount),
  )

proc newFsmDriver*[S, T, G, E, C](
    machine: FsmMachine[S, T, G, E],
    ctx: C,
    Ev: typedesc,
    scheduler: FsmScheduler = nil,
    handoff = FsmHandoffMode.Sequential,
    clock: FsmClock = nil,
): FsmDriver[S, T, G, E, C, Ev] =
  ## Creates a driver from a `FsmMachine` value (wraps it once into a `FsmSharedMachine`).
  fsm_driver.newFsmDriver(
    newFsmSharedMachine(machine), ctx, Ev, scheduler, handoff, clock
  )

func clock*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
): FsmClock {.inline.} =
  ## The injected `FsmClock` of `d`, or `nil` when using the default Chronos clock.
  d.clockVal

proc machineOf*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
): lent FsmMachine[S, T, G, E] {.inline.} =
  ## Read-only view of the driver's machine (zero copy).
  shared_box.machineOf(d.shared)

# The generic code of this module is compiled in the module of the caller, where
# a call of an overloaded name also finds the overloads of the caller. So such a
# name has its module in front of it here, and a name with one meaning needs none.

func isFinalState[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], state: S
): bool {.inline.} =
  fsm_core.isFinal(shared_box.machineOf(d.shared), state)

func dropped*(d: FsmDriver): int {.inline.} =
  ## Count of events dropped by `d` (closed, paused, stale visit, livelock, etc.).
  d.droppedCount

func aborted*(d: FsmDriver): int {.inline.} =
  ## Count of async activities cancelled externally (not by `d`).
  d.abortedCount

func invalidEvents*(d: FsmDriver): int {.inline.} =
  ## Count of activity results outside the state's local `triggers(state)`.
  d.invalidEventsCount

func unhandledEvents*(d: FsmDriver): int {.inline.} =
  ## Count of steps where no transition fired (`not fired.handled`): an event
  ## that the state does not accept, or an accepted one for which no guard
  ## matched. `unhandled` sees the same events.
  d.unhandledEventsCount

func skippedActivities*(d: FsmDriver): int {.inline.} =
  ## Count of state visits that ended while still waiting on sequential handoff
  ## before the visit's activity ever started. For `drive` blocks, counts only
  ## states declaring an `activity`; for manually assigned `d.activity`, counts
  ## any state waiting on handoff.
  d.skippedActivitiesCount

proc ctx*[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]): C {.inline.} =
  ## Context handle bound to `d`.
  d.ctxBox.value

proc fefsmLiveCtxBox[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
): FsmLiveBox[C] {.inline.} =
  ## Internal helper used by `drive` to share the live context cell with hooks
  ## without creating a reference cycle back to `d`.
  d.ctxBox

proc fefsmActivityStates[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], states: set[S]
) {.inline.} =
  ## Internal helper used by `drive` to record which states declare an `activity`.
  ## `drive` calls it right after setting `d.activity`.
  d.activityStates = states
  d.declaredActivity = system.rawProc(d.activity)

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
  ## Where `d` is in its life. A start that a defect of a hook or of a `cascade`
  ## batch cut off before it ran leaves the driver `Fresh` or `Paused`, as it was.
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
    (d.life == FsmDriverPhase.Closed and d.begun and fsm_driver.isFinalState(d, d.state))

func isClosed*(d: FsmDriver): bool {.inline.} =
  ## True from the moment that `close` is called, also while it still waits.
  d.life == FsmDriverPhase.Closed

func unfinishedCount(futures: openArray[FutureBase]): int =
  for f in futures:
    if not asyncloop.finished(f):
      inc result

func unfinishedActivities(d: FsmDriver): int =
  ## The cancelled activities whose cleanup still runs.
  for activity in system.items(d.endingActivities):
    if not asyncloop.finished(activity.future):
      inc result

func groupSlot(d: FsmDriver, name: string): int =
  ## The index of the group `name`, which the machine must have.
  result = fsm_core.groupIndex(fsm_driver.machineOf(d), name)
  if result < 0:
    raiseAssert drivegen.unknownGroupText(fsm_driver.machineOf(d), name)

func inGroup*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], name: string
): bool =
  ## True when the current state of `d` is in the group `name`, in each phase.
  ## Raises `AssertionDefect` when the machine has no such group.
  has(
    fsm_core.groups(fsm_driver.machineOf(d))[fsm_driver.groupSlot(d, name)].states,
    d.state,
  )

func snapshot*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
): FsmDriverSnapshot[S] =
  ## The condition of `d` now. It changes nothing in the driver, so it is safe
  ## in each hook. `$` gives one line for a log.
  result = FsmDriverSnapshot[S](
    state: d.state, phase: fsm_driver.phase(d), visit: d.stateVisit.number,
    armedTimers: fsm_driver.unfinishedCount(d.stateVisit.timers),
    activityActive:
      not system.isNil(d.current.future) and not asyncloop.finished(d.current.future),
    activityHalted: d.activityHalted, waitingHandoff: d.waitingHandoff,
    endingTimers: fsm_driver.unfinishedCount(d.endingTimers),
    dropped: d.droppedCount, aborted: d.abortedCount, invalidEvents: d.invalidEventsCount,
    unhandledEvents: d.unhandledEventsCount, skippedActivities: d.skippedActivitiesCount,
  )
  for visit in system.items(d.groupVisits):
    result.armedGroupTimers += fsm_driver.unfinishedCount(visit.timers)
  result.endingActivities = fsm_driver.unfinishedActivities(d)
  if d.stateVisit.hasOpenedAt and
      (d.stateVisit.open or result.endingActivities > 0):
    result.hasVisitOpenedAt = true
    result.visitOpenedAt = d.stateVisit.openedAt

func `$`*[S](s: FsmDriverSnapshot[S]): string =
  ## One line with each field, for a log.
  "state=" & system.`$`(s.state) & " phase=" & system.`$`(s.phase) & " visit=" & $s.visit &
    " timers=" & $s.armedTimers & " groupTimers=" & $s.armedGroupTimers &
    " activity=" & $s.activityActive &
    " halted=" & $s.activityHalted & " waitingHandoff=" & $s.waitingHandoff &
    " endingActivities=" & $s.endingActivities & " endingTimers=" & $s.endingTimers &
    " dropped=" & $s.dropped & " aborted=" & $s.aborted &
    " invalidEvents=" & $s.invalidEvents &
    " unhandledEvents=" & $s.unhandledEvents &
    " skippedActivities=" & $s.skippedActivities

proc completeWaiters(d: FsmDriver) =
  ## Completes each future of `waitFinal`.
  for waiter in system.items(d.waiters):
    waiter.cancelCallback = nil
    if not asyncloop.finished(waiter):
      asyncloop.complete(waiter)
  system.setLen(d.waiters, 0)

proc cancelRequests(d: FsmDriver) =
  ## Cancels each future of `pauseAt`: the driver is final or closed, so it never
  ## enters another state.
  let requests = move(d.requests)
  for request in system.items(requests):
    request.done.cancelCallback = nil
    if not asyncloop.finished(request.done):
      asyncloop.cancelAndSchedule(request.done)

proc restore*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], state: S
): FsmDriver[S, T, G, E, C, Ev] {.discardable.} =
  ## Puts a fresh driver into a saved `state`, where it is `Paused` (or `Final`,
  ## for a final state). `resume` goes on from there: it runs `onResume`, and no
  ## start or entry effect. Raises `AssertionDefect` for a driver that is not
  ## fresh. A closed driver stays as it is.
  if d.life == FsmDriverPhase.Closed:
    return d
  if fsm_driver.phase(d) != FsmDriverPhase.Fresh:
    raiseAssert "`restore` must be called before the driver's first `start`"
  if not has(fsm_core.states(fsm_driver.machineOf(d)), state):
    raiseAssert "`restore` state `" & system.`$`(state) & "` is not part of this machine configuration"
  d.state = state
  d.begun = true
  inc d.startGen
  if fsm_driver.isFinalState(d, state):
    d.life = FsmDriverPhase.Final
    fsm_driver.completeWaiters(d)
    fsm_driver.cancelRequests(d)
  else:
    d.life = FsmDriverPhase.Paused
  d

proc checkClosedTimer[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], event: Ev
) =
  let trigger = d.triggerOf(event)
  if has(d.closedTriggers, trigger):
    raiseAssert "cannot register timer for wired trigger `" & system.`$`(trigger) &
      "` on a closed circuit; set `open = true` or remove the timer"

proc after*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev],
    states: set[S],
    delay: Duration,
    event: Ev,
    domain = FsmClockDomain.Monotonic,
) =
  ## Fires `event` when a visit of any state in `states` lasts `delay`
  ## (`InfiniteDuration` disables the timer). The timer is armed when a visit
  ## opens; a visit that is already open at the time of the call does not get it.
  if d.life == FsmDriverPhase.Closed:
    return
  fsm_driver.checkClosedTimer(d, event)
  for state in setMembers(states):
    system.add(d.delays, (state, delay, event, domain))

proc after*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev],
    state: S,
    delay: Duration,
    event: Ev,
    domain = FsmClockDomain.Monotonic,
) =
  ## Fires `event` when a visit of `state` lasts `delay` (`InfiniteDuration`
  ## disables the timer). The timer is armed when a visit opens; a visit that is
  ## already open at the time of the call does not get it. In `drive`, `delay`
  ## and `event` are evaluated once at driver construction; use `at` for dynamic
  ## per-visit deadlines.
  fsm_driver.after(d, {state}, delay, event, domain)

proc at*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev],
    states: set[S],
    deadline: proc(): Moment {.gcsafe, raises: [].},
    event: Ev,
    domain = FsmClockDomain.Monotonic,
) =
  ## Fires `event` at `deadline()` (evaluated when each visit opens; returning
  ## `Moment.high` skips scheduling a timer for that visit) in `states`.
  if d.life == FsmDriverPhase.Closed:
    return
  if system.isNil(deadline):
    raiseAssert "`at` deadline callback must not be nil"
  fsm_driver.checkClosedTimer(d, event)
  for state in setMembers(states):
    system.add(d.deadlines, (state, deadline, event, domain))

proc at*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev],
    state: S,
    deadline: proc(): Moment {.gcsafe, raises: [].},
    event: Ev,
    domain = FsmClockDomain.Monotonic,
) =
  ## Fires `event` at `deadline()` (evaluated when each visit opens; returning
  ## `Moment.high` skips scheduling a timer for that visit) in `state`.
  fsm_driver.at(d, {state}, deadline, event, domain)

proc afterGroup*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev],
    groupName: string,
    delay: Duration,
    event: Ev,
    domain = FsmClockDomain.Monotonic,
) =
  ## Fires `event` when a visit of the group `groupName` lasts `delay`
  ## (`InfiniteDuration` disables the timer). The timer is armed when a visit
  ## opens; a visit that is already open at the time of the call does not get it.
  ## Survives transitions between states inside the group. Raises
  ## `AssertionDefect` when the machine has no such group.
  if d.life == FsmDriverPhase.Closed:
    return
  fsm_driver.checkClosedTimer(d, event)
  system.add(
    d.groupDelays[fsm_driver.groupSlot(d, groupName)], (delay, event, domain)
  )

proc atGroup*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev],
    groupName: string,
    deadline: proc(): Moment {.gcsafe, raises: [].},
    event: Ev,
    domain = FsmClockDomain.Monotonic,
) =
  ## Fires `event` at `deadline()` (evaluated once when entering `groupName`
  ## or resuming inside it; returning `Moment.high` skips scheduling). Survives
  ## transitions inside the group. Raises `AssertionDefect` when the machine has
  ## no such group.
  if d.life == FsmDriverPhase.Closed:
    return
  if system.isNil(deadline):
    raiseAssert "`atGroup` deadline callback must not be nil"
  fsm_driver.checkClosedTimer(d, event)
  system.add(
    d.groupDeadlines[fsm_driver.groupSlot(d, groupName)],
    (deadline, event, domain),
  )

proc drop[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], event: Ev) =
  inc d.droppedCount
  if d.life != FsmDriverPhase.Closed and not system.isNil(d.onDrop):
    heldCallback(d.onDrop)(event)

proc dropJob[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], event: Ev): Job =
  result = proc() {.gcsafe, raises: [].} = fsm_driver.drop(d, event)

proc pruneEnding(d: FsmDriver) =
  ## Removes the finished futures from the lists of the teardown.
  sequtils.keepItIf(d.endingActivities, not asyncloop.finished(it.future))
  sequtils.keepItIf(d.endingTimers, not asyncloop.finished(it))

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
  inc fsm_driver.visitAt(d, slot).number
  fsm_driver.visitAt(d, slot).open = false
  for timer in system.items(fsm_driver.visitAt(d, slot).timers):
    futures.cancelFuture(d.endingTimers, timer)
  system.setLen(fsm_driver.visitAt(d, slot).timers, 0)

proc closeGroupVisit(d: FsmDriver, idx: int) =
  ## Ends the visit of group `idx`, if one is open.
  if d.groupVisits[idx].open or system.len(d.groupVisits[idx].timers) > 0:
    sequtils.keepItIf(d.endingTimers, not asyncloop.finished(it))
    fsm_driver.endVisit(d, idx)

proc closeAllGroups(d: FsmDriver) =
  for i in 0 ..< system.len(d.groupVisits):
    fsm_driver.closeGroupVisit(d, i)

proc endHandoff(d: FsmDriver) =
  ## Ends the wait for the cancelled activities and cancels its stall timer.
  d.waitingHandoff = false
  for timer in system.items(d.stallTimers):
    futures.cancelFuture(d.endingTimers, timer)
  system.setLen(d.stallTimers, 0)

proc cancelActivity(d: FsmDriver, activity: ActivityHandle) =
  ## Cancels `activity`, and keeps it when its cleanup needs more time.
  if not asyncloop.finished(activity.future):
    asyncloop.cancelSoon(activity.future)
    if not asyncloop.finished(activity.future):
      var ending = activity
      ending.cancelledAt = futures.clockNow(d.clockVal)
      system.add(d.endingActivities, ending)

proc releaseActivity(d: FsmDriver, ended: FutureBase) =
  ## Forgets the callback of an activity that ended. The callback holds the
  ## driver, so a driver that kept it would be a reference cycle.
  sequtils.keepItIf(d.endingActivities, it.future != ended)
  if d.current.future == ended:
    d.current.callback = nil

proc endStateVisit(d: FsmDriver) =
  ## Ends the visit of the current state, and cancels its timers and its
  ## activity.
  if d.waitingHandoff and d.skipsActivity:
    inc d.skippedActivitiesCount
  fsm_driver.endHandoff(d)
  d.activityHalted = false
  fsm_driver.pruneEnding(d)
  fsm_driver.endVisit(d, stateSlot)
  if not system.isNil(d.current.future):
    fsm_driver.cancelActivity(d, move(d.current))

proc handleEvent[S, T, G, E, C, Ev](
  d: FsmDriver[S, T, G, E, C, Ev], event: Ev, own: bool
) {.gcsafe, raises: [].}

proc timerJob[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], slot: int, number: uint64, event: Ev
): Job =
  ## Handles the event of a timer, unless the visit that armed it is over.
  result = proc() {.gcsafe, raises: [].} =
    if fsm_driver.isRunning(d) and fsm_driver.visitAt(d, slot).open and
        fsm_driver.visitAt(d, slot).number == number:
      fsm_driver.handleEvent(d, event, own = false)
    else:
      fsm_driver.drop(d, event)

proc startVisitTimer[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev],
    slot: int,
    delay: Duration,
    event: Ev,
    domain: FsmClockDomain,
) =
  let job = fsm_driver.timerJob(d, slot, fsm_driver.visitAt(d, slot).number, event)
  futures.startTimer(
    fsm_driver.visitAt(d, slot).timers,
    delay,
    d.scheduler,
    job,
    fsm_driver.dropJob(d, event),
    d.clockVal,
    domain,
  )

proc activityJob[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], future: FutureBase, event: Ev
): Job =
  ## Handles the event that the activity `future` returned, unless the driver
  ## has another activity now.
  result = proc() {.gcsafe, raises: [].} =
    if fsm_driver.isRunning(d) and d.current.future == future:
      d.current = system.default(ActivityHandle)
      fsm_driver.handleEvent(d, event, own = true)
    else:
      fsm_driver.drop(d, event)

proc abortJob[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], future: FutureBase
): Job =
  ## Reports that something other than the driver cancelled the activity `future`.
  result = proc() {.gcsafe, raises: [].} =
    if fsm_driver.isRunning(d) and d.current.future == future:
      d.current = system.default(ActivityHandle)
      d.activityHalted = true
      inc d.abortedCount
      if not system.isNil(d.onAbort):
        heldCallback(d.onAbort)(d.state)

proc settle[S, T, G, E, C, Ev](
  d: FsmDriver[S, T, G, E, C, Ev]
) {.gcsafe, raises: [].}

proc settleJob[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
): Job {.gcsafe, raises: [].} =
  result = proc() {.gcsafe, raises: [].} =
    fsm_driver.settle(d)

proc queueSettle[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
) {.gcsafe, raises: [].} =
  ## Posts at most one pending settle job per driver until it runs or the
  ## active cascade aborts (defect or livelock).
  if d.settleQueued and d.settleAbortGen == scheduler.abortGen(d.scheduler):
    return
  d.settleQueued = true
  d.settleAbortGen = scheduler.abortGen(d.scheduler)
  scheduler.postSettle(d.scheduler, fsm_driver.settleJob(d))

proc requestSettle[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
) {.gcsafe, raises: [].} =
  ## Queues a `settle` of `d` for the end of the cascade, or of a cascade of its
  ## own when none runs.
  fsm_driver.queueSettle(d)
  scheduler.drain(d.scheduler)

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
    fsm_driver.cancelActivity(d, ActivityHandle(future: base))
    return
  let sched = d.scheduler
  let callback = proc(udata: pointer) {.gcsafe, raises: [].} =
    if d.life == FsmDriverPhase.Closed:
      return
    fsm_driver.releaseActivity(d, base)
    # Cleared before the post, which runs hooks: one of them can end the cascade
    # with a defect, and the next activity must start all the same.
    let ended = d.blocker == base
    if ended:
      d.blocker = nil
    var posted = false
    try:
      if asyncloop.completed(future):
        let event = asyncloop.value(future)
        scheduler.postExternal(
          sched, fsm_driver.activityJob(d, base, event), fsm_driver.dropJob(d, event)
        )
      else:
        scheduler.postExternal(sched, fsm_driver.abortJob(d, base))
      posted = true
    finally:
      if ended and not posted:
        # The settle job starts an activity. That is async code, and it must not
        # run while the defect is in flight, so it gets a callback of its own.
        asyncloop.callSoon(
          proc(udata: pointer) {.gcsafe, raises: [].} =
            fsm_driver.requestSettle(d)
        )
    if ended:
      fsm_driver.requestSettle(d)
  asyncloop.addCallback(base, callback)
  let activity = ActivityHandle(future: base, callback: callback)
  if fsm_driver.isRunning(d) and d.stateVisit.number == number:
    d.current = activity
  else:
    fsm_driver.cancelActivity(d, activity)

proc watchHandoff[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  ## Waits for the cancelled activities. The end of the first one calls `settle`,
  ## which waits for the next one or starts the activity. Measures `handoffGrace`
  ## from the oldest unreported cancelled activity so rapid state visits cannot
  ## silently mask a hung cleanup, and reports each stuck activity at most once.
  if system.isNil(d.blocker) or asyncloop.finished(d.blocker):
    d.blocker = d.endingActivities[0].future
  if d.waitingHandoff:
    return
  d.waitingHandoff = true
  d.skipsActivity =
    not system.isNil(d.activity) and (
      system.rawProc(d.activity) != d.declaredActivity or
      has(d.activityStates, d.state)
    )
  if system.isNil(d.onHandoffStall):
    return
  var oldest = -1
  for i in 0 ..< system.len(d.endingActivities):
    if not d.endingActivities[i].reported:
      oldest = i
      break
  if oldest < 0:
    return
  let remaining =
    futures.graceLeft(d.handoffGrace, d.endingActivities[oldest].cancelledAt, d.clockVal)
  let report = proc() {.gcsafe, raises: [].} =
    # The visit may already have advanced; grace is measured from cancellation,
    # so any visit still waiting on an overdue unreported activity reports once.
    if d.waitingHandoff:
      var overdue = false
      var ending = 0
      for act in system.items(d.endingActivities):
        if not asyncloop.finished(act.future):
          inc ending
          if not act.reported and
              futures.graceLeft(d.handoffGrace, act.cancelledAt, d.clockVal) <= ZeroDuration:
            overdue = true
      if overdue and not system.isNil(d.onHandoffStall):
        for act in system.mitems(d.endingActivities):
          if not asyncloop.finished(act.future):
            act.reported = true
        heldCallback(d.onHandoffStall)(d.state, ending)
  futures.startTimer(d.stallTimers, remaining, d.scheduler, report, nil, d.clockVal)

func deadlinesAt[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], slot: int
): seq[(Deadline, Ev, FsmClockDomain)] =
  ## A copy, because a deadline is code of the user. It can add a timer to the
  ## driver, or close it, while `openVisit` goes through the list.
  if slot == stateSlot:
    for (state, deadline, event, domain) in system.items(d.deadlines):
      if system.ord(state) == system.ord(d.state):
        system.add(result, (deadline, event, domain))
  else:
    result = d.groupDeadlines[slot]

proc openVisit[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], slot: int
): bool =
  ## Opens the visit in `slot` and its timers. Returns false if a deadline
  ## paused or closed the driver, or ended the visit. All deadlines run before the
  ## first timer starts, so one that raises a defect leaves the visit closed.
  let number = fsm_driver.visitAt(d, slot).number
  let prevOpenedAt = d.stateVisit.openedAt
  let prevHasOpenedAt = d.stateVisit.hasOpenedAt
  fsm_driver.visitAt(d, slot).open = true
  if slot == stateSlot:
    d.stateVisit.openedAt = futures.clockNow(d.clockVal)
    d.stateVisit.hasOpenedAt = true
  var due: seq[(Moment, Ev, FsmClockDomain)]
  var armed = false
  try:
    for (deadline, event, domain) in system.items(fsm_driver.deadlinesAt(d, slot)):
      let moment = deadline()
      if not fsm_driver.isRunning(d) or fsm_driver.visitAt(d, slot).number != number:
        return false
      system.add(due, (moment, event, domain))
    if slot == stateSlot:
      for (state, delay, event, domain) in system.items(d.delays):
        if system.ord(state) == system.ord(d.state):
          fsm_driver.startVisitTimer(d, slot, delay, event, domain)
    else:
      for (delay, event, domain) in system.items(d.groupDelays[slot]):
        fsm_driver.startVisitTimer(d, slot, delay, event, domain)
    for (moment, event, domain) in system.items(due):
      fsm_driver.startVisitTimer(
        d, slot, futures.delayUntil(moment, d.clockVal, domain), event, domain
      )
    armed = true
  finally:
    if not armed and fsm_driver.visitAt(d, slot).number == number:
      fsm_driver.visitAt(d, slot).open = false
      if slot == stateSlot:
        d.stateVisit.openedAt = prevOpenedAt
        d.stateVisit.hasOpenedAt = prevHasOpenedAt
  true

proc markStepped[S, T, G, E, C, Ev](
  d: FsmDriver[S, T, G, E, C, Ev]
) {.gcsafe, raises: [].}

proc settle[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
) {.gcsafe, raises: [].} =
  ## Runs when a cascade is over: opens the visits that the current state needs
  ## and that are not open, and starts the activity. It runs again after each
  ## step, so it does nothing for a visit that is open.
  d.settleQueued = false
  if not fsm_driver.isRunning(d):
    return
  fsm_driver.markStepped(d)
  let groups = fsm_core.groups(fsm_driver.machineOf(d))
  for i in 0 ..< system.len(groups):
    if not d.groupVisits[i].open and has(groups[i].states, d.state):
      if not fsm_driver.openVisit(d, i):
        return
  if not d.stateVisit.open and not fsm_driver.openVisit(d, stateSlot):
    return
  if system.isNil(d.current.future) and not d.activityHalted:
    sequtils.keepItIf(d.endingActivities, not asyncloop.finished(it.future))
    if d.handoff == FsmHandoffMode.Sequential and system.len(d.endingActivities) > 0:
      fsm_driver.watchHandoff(d)
    else:
      fsm_driver.endHandoff(d)
      fsm_driver.startActivity(d)

proc beginPause[S, T, G, E, C, Ev](
  d: FsmDriver[S, T, G, E, C, Ev]
): seq[FutureBase] {.gcsafe, raises: [].}

proc waitTeardown[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev],
    pending: seq[FutureBase],
    grace: Duration,
): Future[void] {.async: (raises: []).} =
  await futures.waitEnding(pending, grace, d.clockVal)
  fsm_driver.pruneEnding(d)

proc attachPauseRequest[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev],
    request: PauseRequest[S],
    pending: seq[FutureBase],
) =
  ## Attaches one `pauseAt` request to `pending` teardown with its own grace
  ## and independent cancellation.
  let done = request.done
  if asyncloop.finished(done):
    sequtils.keepItIf(d.pausing, it != done)
    return
  if d.life == FsmDriverPhase.Closed:
    sequtils.keepItIf(d.pausing, it != done)
    done.cancelCallback = nil
    asyncloop.cancelAndSchedule(done)
    return
  let pausing = fsm_driver.waitTeardown(d, pending, request.grace)
  done.cancelCallback = proc(udata: pointer) {.gcsafe, raises: [].} =
    # Without its callback `done` frees what this closure captured, so the code
    # after that works on copies.
    let (request, wait) = (done, pausing)
    request.cancelCallback = nil
    asyncloop.cancelSoon(wait)
    asyncloop.cancelAndSchedule(request)
  asyncloop.addCallback(
    pausing,
    proc(udata: pointer) {.gcsafe, raises: [].} =
      sequtils.keepItIf(d.pausing, it != done)
      if not asyncloop.finished(done):
        done.cancelCallback = nil
        asyncloop.complete(done),
  )

proc pauseFor[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], state: S) =
  ## Pauses the driver if one or more `pauseAt` requests wait for `state`, and
  ## completes each future when teardown ends. Calls `beginPause` once so an
  ## `onPause` hook that resumes the driver is not cancelled by a second waiter.
  var due: seq[PauseRequest[S]]
  for request in system.items(d.requests):
    if system.ord(request.state) == system.ord(state) and
        not asyncloop.finished(request.done):
      system.add(due, request)
  if system.len(due) == 0:
    return
  sequtils.keepItIf(d.requests, system.ord(it.state) != system.ord(state))
  if d.life == FsmDriverPhase.Closed:
    for request in system.items(due):
      request.done.cancelCallback = nil
      asyncloop.cancelAndSchedule(request.done)
    return
  for request in system.items(due):
    system.add(d.pausing, request.done)
  var paused = false
  try:
    let pending = fsm_driver.beginPause(d)
    paused = true
    for request in system.items(due):
      fsm_driver.attachPauseRequest(d, request, pending)
  finally:
    if not paused:
      # A defect in `onPause` ended the pause. Return unserved requests so a
      # later entry of `state`, a final state, or `close` resolves or cancels them.
      for request in system.items(due):
        sequtils.keepItIf(d.pausing, it != request.done)
        if not asyncloop.finished(request.done):
          system.add(d.requests, request)
      if d.life == FsmDriverPhase.Closed:
        fsm_driver.cancelRequests(d)

proc leaveMachine(d: FsmDriver) =
  ## Ends the part of a step in which the machine runs hooks, also when one of them
  ## raised a defect. A driver whose machine has entered a final state is `Final`
  ## then, and its visits are over: a `pause` or a `resume` in a hook has no effect.
  d.inStep = false
  if d.life != FsmDriverPhase.Closed and fsm_driver.isFinalState(d, d.state):
    d.life = FsmDriverPhase.Final
    fsm_driver.endStateVisit(d)
    fsm_driver.closeAllGroups(d)

proc endFinal(d: FsmDriver) =
  ## Ends the open futures of a driver that is final now: it can enter no other
  ## state.
  if d.life == FsmDriverPhase.Final:
    fsm_driver.cancelRequests(d)
    fsm_driver.completeWaiters(d)

func countsAsStep[S, T, G, E](
    m: FsmMachine[S, T, G, E], state: S, trigger: T, accepted: set[T]
): bool =
  ## True when the event counts as a step of the cascade (see
  ## `FsmMaxCascadeSteps`): some transition can take the trigger. This is the
  ## rule of `compose` too.
  if not has(accepted, trigger):
    return false
  for arrow in system.items(fsm_core.transitions(m, state)):
    if has(arrow.triggers, trigger):
      when G isnot FsmNoGuard:
        if not setEmpty(setInter(arrow.guards, arrow.negated)):
          continue
      return true
  false

proc firePause[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  if not system.isNil(d.onPause):
    heldCallback(d.onPause)(d.state)

proc payDeferredPause[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  ## Delivers a deferred `onPause` hook (from livelock or `live.pause`) if still
  ## owed (including when another driver's `onPause` resumes `d` before the loop
  ## reaches `d`).
  if d.owesDeferredPause:
    d.owesDeferredPause = false
    if d.life == FsmDriverPhase.Paused:
      fsm_driver.firePause(d)

proc fireClose[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  ## Calls `onClose` for a driver that has something to end: one that has begun
  ## and is not final.
  if d.begun and not fsm_driver.isFinalState(d, d.state) and not system.isNil(d.onClose):
    heldCallback(d.onClose)(d.state)

proc disconnectDriver[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  ## Releases all that a closed driver holds of its user: the open futures, the
  ## hooks, the wires and the timers of each state. The context stays, and so do
  ## the cancelled activities that still clean up, without their callbacks. A
  ## later `close` waits for them, and they no longer hold the driver.
  fsm_driver.cancelRequests(d)
  let pausing = move(d.pausing)
  for done in system.items(pausing):
    asyncloop.cancelSoon(done)
  if fsm_driver.isFinal(d):
    fsm_driver.completeWaiters(d)
  let waiters = move(d.waiters)
  for waiter in system.items(waiters):
    waiter.cancelCallback = nil
    asyncloop.cancelAndSchedule(waiter)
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
  system.reset(d.delays)
  system.reset(d.deadlines)
  system.reset(d.groupDelays)
  system.reset(d.groupDeadlines)
  for activity in system.mitems(d.endingActivities):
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
      fsm_driver.firePause(d)
    if sound and closes:
      fsm_driver.fireClose(d)
  finally:
    if closes:
      fsm_driver.disconnectDriver(d)

proc endStep[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], sound: bool) =
  ## Ends a step or a start, after `onStep`: `payHooks`, and then the open futures
  ## of a driver that is final now.
  fsm_driver.payHooks(d, sound)
  fsm_driver.endFinal(d)

proc dispatchEffects[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], effects: set[E]
) =
  ## Runs the wires of `effects`. An event factory is code of the user, so a wire
  ## can add another one, or close the driver, which clears them all.
  for effect in setMembers(effects):
    if d.life == FsmDriverPhase.Closed:
      return
    for i in 0 ..< system.len(d.effectWires[effect]):
      heldCallback(d.effectWires[effect][i])()
      if d.life == FsmDriverPhase.Closed:
        return

proc dispatchEntries[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], source, target: S, starting: bool
) =
  let groups = fsm_core.groups(fsm_driver.machineOf(d))
  for i in 0 .. system.high(groups):
    let group {.cursor.} = groups[i]
    if has(group.states, target) and (starting or not has(group.states, source)):
      fsm_driver.dispatchEffects(d, group.entries)
  fsm_driver.dispatchEffects(d, fsm_core.entryEffects(fsm_driver.machineOf(d), target))

proc dispatchStep[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], tr: FsmTransition[S, T, G, E]
) =
  ## Runs the wires of a fired transition, in the order of `stepEffects`. An
  ## effect that runs in two phases of the step runs its wires two times.
  if not tr.internal:
    fsm_driver.dispatchEffects(
      d, fsm_core.exitEffects(fsm_driver.machineOf(d), tr.source)
    )
    let groups = fsm_core.groups(fsm_driver.machineOf(d))
    for i in countdown(system.high(groups), 0):
      let group {.cursor.} = groups[i]
      if has(group.states, tr.source) and not has(group.states, tr.target):
        fsm_driver.dispatchEffects(d, group.exits)
  fsm_driver.dispatchEffects(d, tr.effects)
  if not tr.internal:
    fsm_driver.dispatchEntries(d, tr.source, tr.target, false)

proc endLeftVisits[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], source: S
) =
  ## Ends the visit of `source`, which the machine has left, and the visit of each
  ## group that it left with it.
  fsm_driver.endStateVisit(d)
  let groups = fsm_core.groups(fsm_driver.machineOf(d))
  for i in 0 ..< system.len(groups):
    if has(groups[i].states, source) and not has(groups[i].states, d.state):
      fsm_driver.closeGroupVisit(d, i)

proc leavePhase(d: FsmDriver, phase: FsmDriverPhase) {.gcsafe, raises: [].}

proc markStepped[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  ## Registers `d` on the active cascade so a livelock pauses it cleanly
  ## (preventing half-executed circuits and spinning activities from running on).
  let gen = scheduler.cascadeGen(d.scheduler)
  if d.steppedCascade == gen:
    return
  d.steppedCascade = gen
  scheduler.registerStepped(
    d.scheduler,
    SteppedHook(
      pauseState: proc() {.gcsafe, raises: [].} =
        if d.life == FsmDriverPhase.Running:
          fsm_driver.leavePhase(d, FsmDriverPhase.Paused)
          fsm_driver.endStateVisit(d)
          fsm_driver.closeAllGroups(d)
          d.owesDeferredPause = true,
      fireHook: proc() {.gcsafe, raises: [].} =
        fsm_driver.payDeferredPause(d),
      clearHook: proc() {.gcsafe, raises: [].} =
        d.owesDeferredPause = false,
    ),
  )

proc handleEvent[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], event: Ev, own: bool
) {.gcsafe, raises: [].} =
  ## Steps the machine with `event`, then ends each visit that the step left.
  ## `own` marks an event that the activity of the driver returned: it can only
  ## be a local trigger of the state. The new visits open in `settle`, when the
  ## cascade is over.
  if not fsm_driver.isRunning(d):
    fsm_driver.drop(d, event)
    return
  let trigger = d.triggerOf(event)
  if own and not has(fsm_core.triggers(fsm_driver.machineOf(d), d.state), trigger):
    d.activityHalted = true
    inc d.invalidEventsCount
    if not system.isNil(d.onInvalidEvent):
      heldCallback(d.onInvalidEvent)(d.state, event)
    return
  let accepted =
    if own:
      fsm_core.triggers(fsm_driver.machineOf(d), d.state)
    else:
      fsm_core.accepts(fsm_driver.machineOf(d), d.state)
  fsm_driver.markStepped(d)
  if fsm_driver.countsAsStep(fsm_driver.machineOf(d), d.state, trigger, accepted):
    if not scheduler.countStep(d.scheduler):
      scheduler.nameRefused(
        d.scheduler, system.`$`(d.state) & " -- " & system.`$`(trigger)
      )
      return
  let prevState = d.state
  let visit = d.stateVisit.number
  var fired: FsmFiredTransition[S, T, G, E]
  var left = false # The step ends the visit of `prevState`.
  var sound = false
  d.inStep = true
  try:
    try:
      fired = d.doStep(d.shared, d.ctxBox.value, d.state, event)
      let didFire = fsm_core.handled(fired)
      left = didFire and not fired.transition.internal
      # The wires are a part of the step, as in `takeStart`: a pause in an event
      # factory calls its hook after `onStep`, like a pause in an effect.
      when E isnot FsmNoEffect:
        if didFire and not system.isNil(d.effectWires):
          fsm_driver.dispatchStep(d, fired.transition)
    finally:
      fsm_driver.leaveMachine(d)
      # A hook can raise a defect when the machine is in the new state already. The
      # old visits end all the same, or their timers would fire in that state.
      if left or system.ord(d.state) != system.ord(prevState):
        fsm_driver.endLeftVisits(d, prevState)
    if not fsm_core.handled(fired):
      inc d.unhandledEventsCount
    if own and not fsm_core.handled(fired) and d.stateVisit.number == visit:
      # The state accepts the trigger, but no transition fired. The visit stays
      # open, so `settle` would start the activity again at once, and a prompt
      # activity would spin: each lap is a new external job, and the step limit
      # of the scheduler never trips. Halt the activity for this visit.
      d.activityHalted = true
    if not system.isNil(d.onStep):
      heldCallback(d.onStep)(event, fired)
    sound = true
  finally:
    fsm_driver.endStep(d, sound)
  if left:
    fsm_driver.pauseFor(d, d.state)
  fsm_driver.queueSettle(d)

proc handleJob[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], event: Ev): Job =
  result = proc() {.gcsafe, raises: [].} =
    fsm_driver.handleEvent(d, event, own = false)

proc syncStartEvents(d: FsmDriver) =
  ## Clears stale start-event counters after a defect or livelock cleared the queues.
  if d.pendingStartEvents > 0 and d.startEventAbortGen != scheduler.abortGen(d.scheduler):
    d.pendingStartEvents = 0
    d.tiedEventWaits = false
    d.startedInStart = false

proc dropStartEvent[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], event: Ev, gen: uint64, tied: bool
) =
  ## Drops an event of `start(event)` or `resume(event)` that waited for the start.
  fsm_driver.syncStartEvents(d)
  if (not tied or d.startGen == gen) and d.pendingStartEvents > 0:
    dec d.pendingStartEvents
    if tied:
      d.tiedEventWaits = false
  if d.pendingStartEvents == 0:
    d.startedInStart = false
  fsm_driver.drop(d, event)

proc queueStartEvent[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], event: Ev, tied: bool
) =
  ## Queues `event` behind the start job of `d`. A `tied` event is the event of
  ## the call that queued this start: a `pause` or `close` that comes first takes
  ## it back, and then it is dropped. Each other event only waits for its turn,
  ## as an event of `post` does.
  fsm_driver.syncStartEvents(d)
  let gen = d.startGen
  d.startEventAbortGen = scheduler.abortGen(d.scheduler)
  inc d.pendingStartEvents
  if tied:
    d.tiedEventWaits = true
  else:
    d.startEventJob = scheduler.jobGen(d.scheduler)
  scheduler.postStartEvent(
    d.scheduler,
    proc() {.gcsafe, raises: [].} =
      if tied:
        if d.startGen != gen:
          fsm_driver.drop(d, event)
          return
        d.tiedEventWaits = false
      d.startedInStart = false # The events that waited for the start begin now.
      if d.pendingStartEvents > 0:
        dec d.pendingStartEvents
      # Drops the event when the driver does not run.
      fsm_driver.handleEvent(d, event, own = false),
    proc() {.gcsafe, raises: [].} =
      fsm_driver.dropStartEvent(d, event, gen, tied),
  )

func awaitsStartEvent(d: FsmDriver): bool =
  ## True while a `start(event)` or `resume(event)` (or queued follow-up post)
  ## for `d` is queued. A caught defect or livelock clears scheduler queues
  ## without callbacks, incrementing `abortGen` to invalidate stale counts.
  d.pendingStartEvents > 0 and scheduler.hasStartEvents(d.scheduler) and
    d.startEventAbortGen == scheduler.abortGen(d.scheduler)

proc post*[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], event: Ev) =
  ## Delivers `event` to the driver (within the active cascade if one is running).
  ## A driver that is not `Running` when the turn of the event comes drops it.
  if d.life == FsmDriverPhase.Closed or scheduler.discarding(d.scheduler):
    inc d.droppedCount
    return
  let phase = fsm_driver.phase(d)
  # Clear any stale start-event count from an earlier defect before setting
  # `startedInStart` below, so `queueStartEvent` does not wipe the new flag.
  fsm_driver.syncStartEvents(d)
  if scheduler.batchesInJob(d.scheduler):
    # The events of the batch wait for the starts and for what these cause. A later
    # `post` of the same hook (or a later start hook) waits too, so call order holds.
    d.startEventJob = scheduler.jobGen(d.scheduler)
    if scheduler.inStart(d.scheduler):
      d.startedInStart = true
  if fsm_driver.awaitsStartEvent(d) and (
    (d.startedInStart and scheduler.inStart(d.scheduler)) or
    (phase == FsmDriverPhase.Starting and not scheduler.inStart(d.scheduler)) or
    scheduler.isInJob(d.scheduler, d.startEventJob)
  ):
    fsm_driver.queueStartEvent(d, event, tied = false)
  elif scheduler.isInJob(d.scheduler, d.startEventJob):
    fsm_driver.queueStartEvent(d, event, tied = false)
  else:
    scheduler.schedule(
      d.scheduler, fsm_driver.handleJob(d, event), fsm_driver.dropJob(d, event)
    )

# --- Live circuits ----------------------------------------------------------------

proc addEffectWire[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], effect: E, job: Job
) =
  when E is FsmNoEffect:
    {.error: "cannot wire a machine without effects".}
  else:
    if system.isNil(d.effectWires):
      system.new(d.effectWires)
    system.add(d.effectWires[effect], job)

proc postOnEffect[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], event: Ev
): Job =
  result = proc() {.gcsafe, raises: [].} = fsm_driver.post(d, event)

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
  fsm_driver.addEffectWire(src, effect, fsm_driver.postOnEffect(dst, event))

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
  fsm_driver.addEffectWire(
    src,
    effect,
    proc() {.gcsafe, raises: [].} =
      if not fsm_driver.isClosed(dst):
        fsm_driver.post(dst, factory()),
  )

type
  LivePart = object
    ## A driver as a part of a circuit, by the ids of its model.
    install: proc(effect: int, job: Job) {.gcsafe, raises: [].}
    delivery: proc(trigger: int): Job {.gcsafe, raises: [].}
      ## Nil for a driver with payload events: a circuit has bare triggers only.
    checkClosedTimers: proc(wired: openArray[int], partName: string) {.gcsafe, raises: [].}
    setClosedTriggers: proc(wired: openArray[int]) {.gcsafe, raises: [].}

  FsmLiveCircuit*[D: tuple] = object
    ## A bound live circuit produced by `bindCircuit(verifiedNet, drivers)`.
    ## Keeps the verified part tuple intact so `start`, `pause`, `resume`, and
    ## `close` operate on the exact verified circuit in part order.
    bound: bool
    driversVal: D
    schedulerVal: FsmScheduler
    clockVal: FsmClock
    circuitVal: FsmCircuit

func drivers*[D: tuple](live: FsmLiveCircuit[D]): D {.inline.} =
  ## The named driver tuple bound in `live`.
  doAssert live.bound, "FsmLiveCircuit is uninitialized; construct it with `bindCircuit`"
  live.driversVal

func scheduler*[D: tuple](live: FsmLiveCircuit[D]): FsmScheduler {.inline.} =
  ## The shared `FsmScheduler` of `live`.
  doAssert live.bound, "FsmLiveCircuit is uninitialized; construct it with `bindCircuit`"
  live.schedulerVal

func clock*[D: tuple](live: FsmLiveCircuit[D]): FsmClock {.inline.} =
  ## The shared `FsmClock` of `live`, or `nil` when using the default Chronos clock.
  doAssert live.bound, "FsmLiveCircuit is uninitialized; construct it with `bindCircuit`"
  live.clockVal

func circuitOf*[D: tuple](live: FsmLiveCircuit[D]): lent FsmCircuit {.inline.} =
  ## Read-only view of the verified `FsmCircuit` spec of `live`.
  doAssert live.bound, "FsmLiveCircuit is uninitialized; construct it with `bindCircuit`"
  live.circuitVal

proc livePartOf[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]): LivePart =
  # `bindCircuit` compares the machines first, so each id is a valid ordinal.
  when E isnot FsmNoEffect:
    result.install = proc(effect: int, job: Job) =
      fsm_driver.addEffectWire(d, E(effect), job)
  when Ev is T:
    result.delivery = proc(trigger: int): Job = fsm_driver.postOnEffect(d, T(trigger))
  result.checkClosedTimers = proc(wired: openArray[int], partName: string) =
    var closed: set[T]
    for id in system.items(wired):
      system.incl(closed, T(id))
    if setEmpty(closed):
      return
    template checkEv(ev: Ev) =
      let trig = d.triggerOf(ev)
      if has(closed, trig):
        raiseAssert "part `" & partName & "` has a timer emitting wired trigger `" &
          system.`$`(trig) & "` on a closed circuit; set `open = true` or remove the timer"
    for (_, _, ev, _) in system.items(d.delays):
      checkEv(ev)
    for (_, _, ev, _) in system.items(d.deadlines):
      checkEv(ev)
    for list in system.items(d.groupDelays):
      for (_, ev, _) in system.items(list):
        checkEv(ev)
    for list in system.items(d.groupDeadlines):
      for (_, ev, _) in system.items(list):
        checkEv(ev)
  result.setClosedTriggers = proc(wired: openArray[int]) =
    for id in system.items(wired):
      system.incl(d.closedTriggers, T(id))

proc bindCircuit*[D: tuple](
    verifiedNet: FsmVerifiedCircuit, drivers: D
): FsmLiveCircuit[D] =
  ## Binds live drivers to a `FsmVerifiedCircuit` (constructed via `verified(net)`
  ## or `verifyCircuit(net)`), returning a `FsmLiveCircuit[D]` handle:
  ##
  ## ```nim
  ## const circuit = verified(net)
  ## let live = circuit.bindCircuit((client: dc, worker: dw))
  ## live.start()
  ## await live.close()
  ## ```
  ##
  ## `drivers` is a named tuple matching the names and part order of the circuit.
  ## All drivers must be `Fresh`, unbound, non-closed, distinct, share one
  ## `FsmScheduler`, and run the exact machines of the circuit. On a closed
  ## circuit (`open = false`), drivers may not register timers emitting wired
  ## triggers. Everything is validated before any wire is installed.
  doAssert isVerified(verifiedNet),
    "`bindCircuit` requires a verified circuit from `verified(net)` or `verifyCircuit(net)`"
  let net = circuitOf(verifiedNet)
  validateCircuit(net)
  var scheduler: FsmScheduler
  var clock: FsmClock = nil
  var parts: seq[LivePart]
  var seen: seq[pointer]
  for name, driver in system.fieldPairs(drivers):
    let i = system.len(parts)
    doAssert i < system.len(net.names) and net.names[i] == name,
      "`bindCircuit` got a driver `" & name & "` where the circuit has " &
        (if i < system.len(net.names): "the part `" & net.names[i] & "`" else: "no part")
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
      clock = driver.clockVal
    doAssert driver.scheduler == scheduler,
      "the driver of the part `" & name & "` has another scheduler than the first part"
    doAssert driver.clockVal == clock,
      "the driver of the part `" & name & "` has another clock than the first part"
    doAssert not system.contains(seen, cast[pointer](driver)),
      "the driver of the part `" & name & "` is the driver of another part too"
    system.add(seen, cast[pointer](driver))
    doAssert modelops.sameMachine(
      fsm_erasure.toModel(fsm_driver.machineOf(driver)), net.parts[i]
    ),
      "the driver of the part `" & name & "` runs another machine than the circuit has"
    system.add(parts, fsm_driver.livePartOf(driver))
  doAssert system.len(parts) == system.len(net.parts),
    "`bindCircuit` got " & $system.len(parts) & " drivers for " &
      $system.len(net.parts) & " parts"
  var wiredTriggers = system.newSeq[seq[int]](system.len(net.parts))
  for edge in system.items(net.wires):
    doAssert not system.isNil(parts[edge.toPart].delivery),
      "a circuit wire carries a bare trigger, but the driver of the part `" &
        net.names[edge.toPart] & "` takes payload events; use `wire` for it"
    if not system.contains(wiredTriggers[edge.toPart], edge.trigger):
      system.add(wiredTriggers[edge.toPart], edge.trigger)
  if not net.open:
    for i in 0 ..< system.len(parts):
      parts[i].checkClosedTimers(wiredTriggers[i], net.names[i])
  for name, driver in system.fieldPairs(drivers):
    driver.bound = true
  if not net.open:
    for i in 0 ..< system.len(parts):
      parts[i].setClosedTriggers(wiredTriggers[i])
  for edge in system.items(net.wires):
    let job = parts[edge.toPart].delivery(edge.trigger)
    parts[edge.fromPart].install(edge.effect, job)
  FsmLiveCircuit[D](
    bound: true,
    driversVal: drivers,
    schedulerVal: scheduler,
    clockVal: clock,
    circuitVal: net,
  )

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
          fsm_driver.dispatchEffects(d, fsm_driver.machineOf(d).startEffects)
          fsm_driver.dispatchEntries(d, d.state, d.state, true)
    finally:
      fsm_driver.leaveMachine(d)
    sound = true
  finally:
    fsm_driver.endStep(d, sound)
  fsm_driver.pauseFor(d, d.state)

proc startJob[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], gen: uint64
): Job =
  ## Makes a driver `Running`, unless something took the start back. A driver that
  ## has not begun runs the start transition, and each other one `onResume`.
  result = proc() {.gcsafe, raises: [].} =
    if d.life != FsmDriverPhase.Starting or d.startGen != gen:
      return
    d.life = FsmDriverPhase.Running
    # What its own start posts comes before an event that a start hook of another
    # driver queued. What a later start hook posts comes behind that event.
    let behind = d.startedInStart
    d.startedInStart = false
    fsm_driver.markStepped(d)
    if not d.begun:
      fsm_driver.takeStart(d)
    elif not system.isNil(d.onResume):
      heldCallback(d.onResume)(d.state)
    if behind and fsm_driver.awaitsStartEvent(d):
      d.startedInStart = true
    fsm_driver.queueSettle(d)

proc leavePhase(d: FsmDriver, phase: FsmDriverPhase) =
  ## Moves the driver to `phase`, and takes back any event tied to an older
  ## start. Each other queued start event waits on, and `post` stays behind it.
  fsm_driver.syncStartEvents(d)
  d.life = phase
  inc d.startGen
  if d.tiedEventWaits:
    d.tiedEventWaits = false
    if d.pendingStartEvents > 0:
      dec d.pendingStartEvents
  if d.pendingStartEvents == 0:
    d.startedInStart = false

proc queueStart[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  ## Queues the job that makes a `Fresh` or `Paused` driver `Running`.
  d.origin = fsm_driver.phase(d)
  fsm_driver.leavePhase(d, FsmDriverPhase.Starting)
  d.queuedStart = scheduler.startStamp(d.scheduler)
  scheduler.postStart(d.scheduler, fsm_driver.startJob(d, d.startGen))

proc startWith[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], source: FsmDriverPhase, event: Ev
) =
  ## `start(event)` and `resume(event)`: starts a driver that is in `source`, and
  ## delivers `event` when the starts and all that they cause are over.
  if scheduler.discarding(d.scheduler):
    inc d.droppedCount
    return
  if source == FsmDriverPhase.Paused:
    fsm_driver.payDeferredPause(d)
  let phase = fsm_driver.phase(d)
  fsm_driver.syncStartEvents(d)
  if phase == source:
    scheduler.cascade(
      d.scheduler,
      proc() {.gcsafe, raises: [].} =
        fsm_driver.queueStart(d)
        if scheduler.inStart(d.scheduler):
          d.startedInStart = true
        fsm_driver.queueStartEvent(d, event, tied = true),
    )
  elif phase == FsmDriverPhase.Starting:
    if scheduler.inStart(d.scheduler):
      d.startedInStart = true
    fsm_driver.queueStartEvent(d, event, tied = false)
  elif phase == FsmDriverPhase.Running:
    if fsm_driver.awaitsStartEvent(d):
      if scheduler.inStart(d.scheduler):
        d.startedInStart = true
      fsm_driver.queueStartEvent(d, event, tied = false)
    else:
      fsm_driver.post(d, event)
  elif phase == FsmDriverPhase.Closed:
    inc d.droppedCount
  else:
    # Queue the drop via the scheduler (like `post`) so an `onDrop` calling
    # `start(event)`/`resume(event)` is bounded by the scheduler job limit
    # instead of recursing until stack overflow.
    scheduler.schedule(
      d.scheduler, fsm_driver.dropJob(d, event), fsm_driver.dropJob(d, event)
    )

proc start*[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  ## Starts a `Fresh` driver: runs the start transition with its start and entry
  ## effects, and then opens the visits of the state.
  ##
  ## In each other phase it starts nothing. It does not resume a `Paused` driver:
  ## that is `resume`. On a `Running` driver it only opens what is missing after a
  ## defect of a hook cut off a cascade. A call from `onDrop` while the scheduler
  ## drops the events of a livelock does nothing.
  if scheduler.discarding(d.scheduler):
    return
  case fsm_driver.phase(d)
  of FsmDriverPhase.Fresh:
    fsm_driver.queueStart(d)
  of FsmDriverPhase.Running:
    fsm_driver.requestSettle(d)
  else:
    discard

proc start*[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], event: Ev) =
  ## Starts a `Fresh` driver and steps with `event` once start cascades have
  ## settled (before opening the visit). A driver that is `Starting` or `Running`
  ## already gets the event as from `post`, behind the events of earlier starts. A
  ## `Paused`, `Final` or `Closed` driver drops it.
  fsm_driver.startWith(d, FsmDriverPhase.Fresh, event)

proc resume*[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  ## Goes on with a `Paused` driver, also after `restore`: calls `onResume` with
  ## the state, and then opens the visits of the state. It runs no start or entry
  ## effect. A driver whose start was paused before it ran is `Fresh`, and `start`
  ## is the call for it.
  ##
  ## In each other phase it does nothing, and so does a call from `onDrop` while
  ## the scheduler drops the events of a livelock.
  if scheduler.discarding(d.scheduler):
    return
  fsm_driver.payDeferredPause(d)
  if fsm_driver.phase(d) == FsmDriverPhase.Paused:
    fsm_driver.queueStart(d)

proc resume*[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], event: Ev) =
  ## Goes on with a `Paused` driver and steps with `event` once `onResume` and what
  ## it causes have settled (before opening the visit). A driver that is `Starting`
  ## or `Running` already gets the event as from `post`. A `Fresh`, `Final` or
  ## `Closed` driver drops it.
  fsm_driver.startWith(d, FsmDriverPhase.Paused, event)

proc endingFutures[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
): seq[FutureBase] =
  ## The activities and the timers that are cancelled and not finished.
  fsm_driver.pruneEnding(d)
  for activity in system.items(d.endingActivities):
    system.add(result, activity.future)
  system.add(result, d.endingTimers)

proc pauseStateOnly[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  ## Transitions `d` out of `Starting`/`Running` without firing `onPause` yet.
  if d.life == FsmDriverPhase.Starting:
    # Nothing has run and no visit is open, so the driver only goes back.
    fsm_driver.leavePhase(d, d.origin)
  elif d.life == FsmDriverPhase.Running:
    fsm_driver.leavePhase(d, FsmDriverPhase.Paused)
    fsm_driver.endStateVisit(d)
    fsm_driver.closeAllGroups(d)
    if d.inStep:
      d.owesPause = true
    else:
      d.owesDeferredPause = true

proc beginPause[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
): seq[FutureBase] =
  ## Does all of a `pause` but the wait, and gives the futures to wait for.
  fsm_driver.pauseStateOnly(d)
  fsm_driver.payDeferredPause(d)
  fsm_driver.endingFutures(d)

proc pause*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev],
    grace: Duration = InfiniteDuration,
): Future[void] {.async: (raises: []).} =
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
  let pending = fsm_driver.beginPause(d)
  await futures.waitEnding(pending, grace, d.clockVal)
  fsm_driver.pruneEnding(d)

proc closeStateOnly[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  ## Transitions `d` to `Closed` and ends its visits without firing `onClose` or
  ## disconnecting yet.
  if d.life != FsmDriverPhase.Closed:
    fsm_driver.leavePhase(d, FsmDriverPhase.Closed)
    fsm_driver.endStateVisit(d)
    fsm_driver.closeAllGroups(d)
    d.owesDeferredPause = false
    if d.inStep or d.owesPause:
      # In a step, and in its `onStep` when the step owes `onPause`, the hook and
      # the release wait for `payHooks`.
      d.owesClose = true
    else:
      d.owesDeferredClose = true

proc beginClose[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
): seq[FutureBase] =
  ## Does all of a `close` but the wait, and gives the futures to wait for.
  fsm_driver.closeStateOnly(d)
  if d.owesDeferredClose:
    d.owesDeferredClose = false
    try:
      fsm_driver.fireClose(d)
    finally:
      fsm_driver.disconnectDriver(d)
  fsm_driver.endingFutures(d)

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
  let pending = fsm_driver.beginClose(d)
  await futures.waitEnding(pending, grace, d.clockVal)
  fsm_driver.pruneEnding(d)

proc start*[D: tuple](live: FsmLiveCircuit[D]) =
  ## Starts every `Fresh` part and resumes every `Paused` (including `restore`d)
  ## part of `live` together in exact circuit part order inside one `cascade`,
  ## matching the start cascade that `compose` computes.
  doAssert live.bound, "FsmLiveCircuit is uninitialized; construct it with `bindCircuit`"
  scheduler.cascade(
    live.schedulerVal,
    proc() {.gcsafe, raises: [].} =
      for driver in system.fields(live.driversVal):
        if fsm_driver.isPaused(driver):
          fsm_driver.resume(driver)
        else:
          fsm_driver.start(driver),
  )

proc pause*[D: tuple](
    live: FsmLiveCircuit[D], grace: Duration = InfiniteDuration
): Future[void] {.async: (raises: []).} =
  ## Pauses every part of `live` together in part order, waiting up to `grace`
  ## for all cancelled activities and timers to finish teardown. Transitions all
  ## parts before invoking any `onPause` hook so hooks observe all parts paused.
  doAssert live.bound, "FsmLiveCircuit is uninitialized; construct it with `bindCircuit`"
  for driver in system.fields(live.driversVal):
    fsm_driver.pauseStateOnly(driver)
  var hooksDone = false
  try:
    for driver in system.fields(live.driversVal):
      fsm_driver.payDeferredPause(driver)
    hooksDone = true
  finally:
    if not hooksDone:
      for driver in system.fields(live.driversVal):
        driver.owesDeferredPause = false
  var pending: seq[FutureBase]
  for driver in system.fields(live.driversVal):
    system.add(pending, fsm_driver.endingFutures(driver))
  await futures.waitEnding(pending, grace, live.clockVal)
  for driver in system.fields(live.driversVal):
    fsm_driver.pruneEnding(driver)

proc resume*[D: tuple](live: FsmLiveCircuit[D]) =
  ## Resumes every `Paused` part of `live` together in exact circuit part order
  ## inside one `cascade`.
  doAssert live.bound, "FsmLiveCircuit is uninitialized; construct it with `bindCircuit`"
  scheduler.cascade(
    live.schedulerVal,
    proc() {.gcsafe, raises: [].} =
      for driver in system.fields(live.driversVal):
        fsm_driver.resume(driver),
  )

proc close*[D: tuple](
    live: FsmLiveCircuit[D], grace: Duration = InfiniteDuration
): Future[void] {.async: (raises: []).} =
  ## Closes every part of `live` together in part order, breaking `--mm:arc`
  ## wire reference cycles, and waits up to `grace` for all teardown futures.
  ## Transitions all parts to `Closed` before invoking any `onClose` hook.
  doAssert live.bound, "FsmLiveCircuit is uninitialized; construct it with `bindCircuit`"
  for driver in system.fields(live.driversVal):
    fsm_driver.closeStateOnly(driver)
  try:
    for driver in system.fields(live.driversVal):
      if driver.owesDeferredClose:
        driver.owesDeferredClose = false
        try:
          fsm_driver.fireClose(driver)
        finally:
          fsm_driver.disconnectDriver(driver)
  finally:
    for driver in system.fields(live.driversVal):
      if driver.owesDeferredClose:
        driver.owesDeferredClose = false
        fsm_driver.disconnectDriver(driver)
  var pending: seq[FutureBase]
  for driver in system.fields(live.driversVal):
    system.add(pending, fsm_driver.endingFutures(driver))
  await futures.waitEnding(pending, grace, live.clockVal)
  for driver in system.fields(live.driversVal):
    fsm_driver.pruneEnding(driver)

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
  if has({FsmDriverPhase.Final, FsmDriverPhase.Closed}, fsm_driver.phase(d)):
    asyncloop.cancelAndSchedule(done)
    return done
  done.cancelCallback = proc(udata: pointer) {.gcsafe, raises: [].} =
    let (driver, request) = (d, done) # Copies, as in `attachPauseRequest`.
    request.cancelCallback = nil
    sequtils.keepItIf(driver.requests, it.done != request)
    asyncloop.cancelAndSchedule(request)
  system.add(d.requests, PauseRequest[S](state: state, grace: grace, done: done))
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
    asyncloop.cancelAndSchedule(waiter)
    return waiter
  waiter.cancelCallback = proc(udata: pointer) {.gcsafe, raises: [].} =
    let (driver, wait) = (d, waiter) # Copies, as in `attachPauseRequest`.
    wait.cancelCallback = nil
    sequtils.keepItIf(driver.waiters, it != wait)
  system.add(d.waiters, waiter)
  waiter

# --- The `drive` macro --------------------------------------------------------------

const reservedNames =
  ["state", "guard", "effect", "driver", "scheduler", "handoff", "clock", "result"]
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
      clockType: bindSym"FsmClock",
      newDriver: bindSym"newFsmDriver",
      liveCtxBox: bindSym"fefsmLiveCtxBox",
      activityStates: bindSym"fefsmActivityStates",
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
  ##
  ## One module of a program binds a machine type to a context type; a second module
  ## needs its own context type (or `distinct` type) or `hooks external` to reuse
  ## the first module's hooks.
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
