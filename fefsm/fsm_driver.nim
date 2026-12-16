## Asynchronous Chronos driver (`FsmDriver`, `FsmScheduler`, `drive`).
##
## A `FsmDriver` runs a `FsmMachine` for a context on the `chronos` event loop:
##
## * **Visits:** Each non-final state entry opens a state visit running its
##   `activity` and per-state `after`/`at` timers. Internal transitions keep
##   the visit and its timers alive.
## * **Region visits:** Entering a `FsmRegion` opens a region visit running its
##   `afterRegion`/`atRegion` timers. Transitions between states inside the
##   same region keep region timers alive without restarting them.
## * **Handoff:** By default (`FsmHandoffMode.Sequential`), leaving a state waits
##   for the cancelled previous activity's `finally` cleanup to complete before
##   launching the next state's activity, preventing overlapping async activities
##   (transitions, effects, and timers still run immediately).
##   Opt into `FsmHandoffMode.Concurrent` if you want immediate activity overlap.
## * **Contract safety:** If an activity returns a trigger not in
##   `machine.triggers(state)`, the driver counts it in `invalidEvents`, invokes
##   `onInvalidEvent`, and halts the activity for that visit instead of
##   spinning in a loop.
## * **Shared machines:** Drivers hold a `FsmSharedMachine` reference, avoiding
##   per-driver copies of transition tables and source metadata.
## * **Cascades:** Drivers sharing a `FsmScheduler` execute cascades in FIFO order
##   matching `fefsm/fsm_composition`, bounded by `FsmMaxCascadeSteps`.
## * **`drive` macro:** Binds hooks, activities, and timers in one block and
##   emits a real exported `proc newFoo*(...)` constructor (not a template),
##   preserving full cross-module encapsulation of private context fields and
##   helpers.

{.push raises: [].}

import std/[macros, sequtils, strutils]
import chronos/[asyncloop, timer]
import ./[fsm_core, fsm_implementation, fsm_scheduler]
import ./private/[hookgen, hooks, livebox, parts]
import ./private/scheduler except FsmScheduler

export asyncloop, timer, fsm_scheduler, fsm_implementation.implement

type
  Job = FsmSchedulerJob

  FsmHandoffMode* {.pure.} = enum
    ## Policy controlling whether leaving a state waits for a cancelled
    ## activity's teardown before starting the next state's activity.
    Sequential
      ## Default. Waits for a cancelled previous activity's teardown to finish
      ## before starting the next state's activity. State transitions, cascades,
      ## and timers still run immediately.
    Concurrent
      ## Starts the next state's activity immediately without waiting for the
      ## previous activity's cancel cleanup to finish. `stop` still waits for
      ## all cancelled activities.

  StopRequest[S] = object
    state: S
    grace: Duration
    done: Future[void].Raising([CancelledError])

  FsmDriver*[S, T, G, E, C, Ev] = ref object
    ## Asynchronous Chronos runtime for a `FsmMachine[S, T, G, E]` and context `C`.
    ## Owns the active state, visit generation, async activities, state/region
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
      ## Called for every event discarded without stepping (driver stopped,
      ## before start, stale visit/timer, or final state).
    onStop*: proc() {.gcsafe, raises: [].}
    onStopState*: proc(state: S) {.gcsafe, raises: [].}
      ## Called on stop with the stopped state so callbacks avoid capturing
      ## `driver` (cycle-free under `--mm:arc`).
    onResume*: proc() {.gcsafe, raises: [].}
    onResumeState*: proc(state: S) {.gcsafe, raises: [].}
      ## Called on resume with the resumed state so callbacks avoid capturing
      ## `driver` (cycle-free under `--mm:arc`).
    onAbort*: proc(state: S) {.gcsafe, raises: [].}
      ## Called when an activity is cancelled externally (not by the driver).
    onInvalidEvent*: proc(state: S, event: Ev) {.gcsafe, raises: [].}
      ## Called when an activity returns a trigger outside `machine.triggers(state)`.
      ## Halts the activity for the remainder of the visit.
    dropped*: int
    aborted*: int
    invalidEvents*: int
    running: bool
    begun: bool
    active: bool
    inStep: bool
    stopRequestedInStep: bool
    startPending: bool
    startedInStart: bool
    queuedAbortGen: uint64
    startGen: uint64
    pendingStartEvents: int
    visit: uint64
    visiting: bool
    activityHalted: bool
    waitingHandoff: bool
    current: FutureBase
    endingActivities: seq[FutureBase]
    endingTimers: seq[FutureBase]
    timers: seq[FutureBase]
    delays: array[S, seq[(Duration, Ev)]]
    deadlines: array[S, seq[(proc(): Moment {.gcsafe, raises: [].}, Ev)]]
    regionVisit: seq[uint64]
    regionVisiting: seq[bool]
    regionTimers: seq[seq[FutureBase]]
    regionDelays: seq[seq[(Duration, Ev)]]
    regionDeadlines: seq[seq[(proc(): Moment {.gcsafe, raises: [].}, Ev)]]
    requests: seq[StopRequest[S]]
    waiters: seq[Future[void].Raising([CancelledError])]

proc newFsmDriver*[S, T, G, E, C](
    shared: FsmSharedMachine[S, T, G, E],
    ctx: C,
    Ev: typedesc,
    scheduler: FsmScheduler = nil,
    handoff = FsmHandoffMode.Sequential,
): FsmDriver[S, T, G, E, C, Ev] =
  ## Creates a driver sharing `shared` (zero copy of transition tables).
  if false:
    proc probe(c: var C, st: S, ev: Ev) {.used.} =
      refuseUnhandledResult(c, st, ev)
      refuseUnfitUnhandled(c, st, ev)
  refuseUnsafeHooks(C, S, G, E, Ev, G isnot FsmNoGuard, E isnot FsmNoEffect)
  when E isnot FsmNoEffect:
    mixin runEffect
    when not compiles((proc(c: var C, e: E) = runEffect(c, e))):
      if shared.machineOf.lifecycleEffects() != {}:
        raiseAssert "machine has start, state, or region effects, which require a 2-argument proc `runEffect(ctx, effect)`"
  let rCount = shared.machineOf.regions.len
  result = FsmDriver[S, T, G, E, C, Ev](
    shared: shared,
    ctxBox: FsmLiveBox[C](value: ctx),
    state: shared.machineOf.initial,
    scheduler: if scheduler.isNil: FsmScheduler.new() else: scheduler,
    handoff: handoff,
    doStart: proc(
        m: FsmSharedMachine[S, T, G, E], ctx: var C, state: var S
    ) {.nimcall, gcsafe, raises: [].} =
      m.machineOf.start(ctx, state),
    doStep: proc(
        m: FsmSharedMachine[S, T, G, E],
        ctx: var C,
        state: var S,
        event: Ev,
        accepted: set[T],
    ): FsmFiredTransition[S, T, G, E] {.nimcall, gcsafe, raises: [].} =
      m.machineOf.step(ctx, state, event, accepted),
    regionVisit: newSeq[uint64](rCount),
    regionVisiting: newSeq[bool](rCount),
    regionTimers: newSeq[seq[FutureBase]](rCount),
    regionDelays: newSeq[seq[(Duration, Ev)]](rCount),
    regionDeadlines: newSeq[seq[(proc(): Moment {.gcsafe, raises: [].}, Ev)]](rCount),
  )

proc newFsmDriver*[S, T, G, E, C](
    machine: FsmMachine[S, T, G, E],
    ctx: C,
    Ev: typedesc,
    scheduler: FsmScheduler = nil,
    handoff = FsmHandoffMode.Sequential,
): FsmDriver[S, T, G, E, C, Ev] =
  ## Creates a driver from a `FsmMachine` value (wraps it once into a `FsmSharedMachine`).
  newFsmDriver(newFsmSharedMachine(machine), ctx, Ev, scheduler, handoff)

proc machineOf*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
): lent FsmMachine[S, T, G, E] {.inline.} =
  ## Read-only view of the driver's machine (zero copy).
  d.shared.machineOf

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

proc isFinal*(d: FsmDriver): bool {.inline.} =
  ## True once the driver has started (or been restored) into a final state.
  d.begun and d.machineOf.isFinal(d.state)

proc completeWaiters(d: FsmDriver) =
  for waiter in d.waiters:
    waiter.cancelCallback = nil
    if not waiter.finished():
      waiter.complete()
  d.waiters.setLen(0)

proc cancelRequests(d: FsmDriver) =
  let requests = move(d.requests)
  d.requests = @[]
  for request in requests:
    request.done.cancelCallback = nil
    if not request.done.finished():
      request.done.cancelAndSchedule()

proc restore*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], state: S
): FsmDriver[S, T, G, E, C, Ev] =
  ## Places a not-yet-started driver directly into a saved `state`. Its first
  ## `start` behaves as a resume (runs `onResume`, skips start/entry effects).
  if d.begun or d.running:
    raiseAssert "`restore` must be called before the driver's first `start`"
  if state notin d.machineOf.states:
    raiseAssert "`restore` state `" & $state & "` is not part of this machine configuration"
  d.state = state
  d.begun = true
  if d.machineOf.isFinal(state):
    d.completeWaiters()
    d.cancelRequests()
  d

func asTimerStates[S: enum](state: S): set[S] {.inline.} =
  {state}

func asTimerStates[S: enum](states: set[S]): set[S] {.inline.} =
  states

func asTimerEvent[Ev, V](val: V, _: typedesc[Ev]): Ev {.inline.} =
  when V is Ev:
    val
  else:
    Ev(trigger: val)

func asTimerTrigger[Ev, T](val: Ev, _: typedesc[T]): T {.inline.} =
  when Ev is T:
    val
  else:
    val.trigger

proc after*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], state: S, delay: Duration, event: Ev
) =
  ## Fires `event` when a visit of `state` lasts `delay` (`InfiniteDuration`
  ## disables the timer). In `drive`, `delay` and `event` are evaluated once at
  ## driver construction; use `at` for dynamic per-visit deadlines.
  d.delays[state].add((delay, event))

proc after*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], states: set[S], delay: Duration, event: Ev
) =
  ## Fires `event` when a visit of any state in `states` lasts `delay`
  ## (`InfiniteDuration` disables the timer).
  for state in states:
    d.delays[state].add((delay, event))

proc at*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev],
    state: S,
    deadline: proc(): Moment {.gcsafe, raises: [].},
    event: Ev,
) =
  ## Fires `event` at `deadline()` (evaluated when each visit opens; returning
  ## `Moment.high` skips scheduling a timer for that visit) in `state`.
  if deadline.isNil:
    raiseAssert "`at` deadline callback must not be nil"
  d.deadlines[state].add((deadline, event))

proc at*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev],
    states: set[S],
    deadline: proc(): Moment {.gcsafe, raises: [].},
    event: Ev,
) =
  ## Fires `event` at `deadline()` (evaluated when each visit opens; returning
  ## `Moment.high` skips scheduling a timer for that visit) in `states`.
  if deadline.isNil:
    raiseAssert "`at` deadline callback must not be nil"
  for state in states:
    d.deadlines[state].add((deadline, event))

proc afterRegion*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], regionName: string, delay: Duration, event: Ev
) =
  ## Fires `event` when a visit of region `regionName` lasts `delay`
  ## (`InfiniteDuration` disables the timer). Survives transitions between
  ## states inside the region.
  let idx = d.machineOf.regionIndex(regionName)
  if idx < 0:
    raiseAssert "unknown region `" & regionName & "`"
  d.regionDelays[idx].add((delay, event))

proc atRegion*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev],
    regionName: string,
    deadline: proc(): Moment {.gcsafe, raises: [].},
    event: Ev,
) =
  ## Fires `event` at `deadline()` (evaluated once when entering `regionName`
  ## or resuming inside it; returning `Moment.high` skips scheduling). Survives
  ## intra-region transitions.
  if deadline.isNil:
    raiseAssert "`atRegion` deadline callback must not be nil"
  let idx = d.machineOf.regionIndex(regionName)
  if idx < 0:
    raiseAssert "unknown region `" & regionName & "`"
  d.regionDeadlines[idx].add((deadline, event))

proc drop[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], event: Ev) =
  inc d.dropped
  if not d.onDrop.isNil:
    d.onDrop(event)

proc cancelFuture(list: var seq[FutureBase], future: FutureBase) =
  if not future.finished():
    future.cancelSoon()
    if not future.finished():
      list.add(future)

proc closeRegionVisit(d: FsmDriver, idx: int) =
  if not d.regionVisiting[idx] and d.regionTimers[idx].len == 0:
    return
  inc d.regionVisit[idx]
  d.regionVisiting[idx] = false
  d.endingTimers.keepItIf(not it.finished())
  for timer in d.regionTimers[idx]:
    cancelFuture(d.endingTimers, timer)
  d.regionTimers[idx].setLen(0)

proc closeAllRegions(d: FsmDriver) =
  for i in 0 ..< d.regionVisiting.len:
    d.closeRegionVisit(i)

proc endStateVisit(d: FsmDriver) =
  inc d.visit
  d.visiting = false
  d.activityHalted = false
  d.endingTimers.keepItIf(not it.finished())
  d.endingActivities.keepItIf(not it.finished())
  for timer in d.timers:
    cancelFuture(d.endingTimers, timer)
  d.timers.setLen(0)
  if not d.current.isNil:
    cancelFuture(d.endingActivities, d.current)
  d.current = nil

proc handle[S, T, G, E, C, Ev](
  d: FsmDriver[S, T, G, E, C, Ev], event: Ev, own: bool
) {.gcsafe, raises: [].}

proc timerJob[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], visit: uint64, event: Ev
): Job =
  result = proc() {.gcsafe, raises: [].} =
    if d.running and d.visit == visit:
      d.handle(event, own = false)
    else:
      d.drop(event)

proc regionTimerJob[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], idx: int, rv: uint64, event: Ev
): Job =
  result = proc() {.gcsafe, raises: [].} =
    if d.running and d.regionVisiting[idx] and d.regionVisit[idx] == rv:
      d.handle(event, own = false)
    else:
      d.drop(event)

func safeGraceDuration(graceMs: int): Duration {.inline.} =
  if graceMs <= 0:
    ZeroDuration
  elif int64(graceMs) >= int64.high div 1_000_000:
    InfiniteDuration
  else:
    milliseconds(graceMs)

proc isOverflowSafeDelay(delay: Duration): bool {.inline.} =
  ## False when `delay` is infinite or adding `delay` to `Moment.now()` could
  ## overflow `int64` inside `chronos.sleepAsync` (including a 1s clock-tick margin).
  if delay == InfiniteDuration:
    return false
  let maxSafe = Moment.high - Moment.now() - seconds(1)
  delay < maxSafe

proc startStateTimer[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], delay: Duration, event: Ev
) =
  if not isOverflowSafeDelay(delay):
    return
  let timer = sleepAsync(delay)
  let base = FutureBase(timer)
  d.timers.add(base)
  let job = d.timerJob(d.visit, event)
  let scheduler = d.scheduler
  base.addCallback(
    proc(udata: pointer) {.gcsafe, raises: [].} =
      if base.completed():
        scheduler.postExternal(job)
  )

proc startRegionTimer[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], idx: int, delay: Duration, event: Ev
) =
  if not isOverflowSafeDelay(delay):
    return
  let timer = sleepAsync(delay)
  let base = FutureBase(timer)
  d.regionTimers[idx].add(base)
  let job = d.regionTimerJob(idx, d.regionVisit[idx], event)
  let scheduler = d.scheduler
  base.addCallback(
    proc(udata: pointer) {.gcsafe, raises: [].} =
      if base.completed():
        scheduler.postExternal(job)
  )

proc activityJob[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], future: FutureBase, event: Ev
): Job =
  result = proc() {.gcsafe, raises: [].} =
    if d.running and d.current == future:
      d.current = nil
      d.handle(event, own = true)
    else:
      d.drop(event)

proc abortJob[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], future: FutureBase
): Job =
  result = proc() {.gcsafe, raises: [].} =
    if d.running and d.current == future:
      d.current = nil
      d.activityHalted = true
      inc d.aborted
      if not d.onAbort.isNil:
        d.onAbort(d.state)

proc startActivity[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  if d.activity.isNil or d.activityHalted:
    return
  let visit = d.visit
  let future = d.activity(d.state)
  if future.isNil:
    return
  let base = FutureBase(future)
  let scheduler = d.scheduler
  base.addCallback(
    proc(udata: pointer) {.gcsafe, raises: [].} =
      if future.completed():
        scheduler.postExternal(d.activityJob(base, future.value()))
      else:
        scheduler.postExternal(d.abortJob(base))
  )
  if d.running and d.visit == visit:
    d.current = base
  else:
    cancelFuture(d.endingActivities, base)

proc settle[S, T, G, E, C, Ev](
  d: FsmDriver[S, T, G, E, C, Ev]
) {.gcsafe, raises: [].}

proc settleJob[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
): Job {.gcsafe, raises: [].} =
  result = proc() {.gcsafe, raises: [].} =
    d.settle()

proc openRegionVisit[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], idx: int
): bool =
  ## Opens region `idx` visit and its timers. Returns false if a deadline
  ## stopped the driver.
  d.regionVisiting[idx] = true
  let rv = d.regionVisit[idx]
  var due: seq[(Moment, Ev)]
  var armed = false
  try:
    for (deadline, event) in d.regionDeadlines[idx]:
      let moment = deadline()
      if not d.running or not d.regionVisiting[idx] or d.regionVisit[idx] != rv:
        armed = true
        return false
      due.add((moment, event))
    for (delay, event) in d.regionDelays[idx]:
      d.startRegionTimer(idx, delay, event)
    for (moment, event) in due:
      if moment == Moment.high or moment >= Moment.high - seconds(1):
        continue
      d.startRegionTimer(idx, max(ZeroDuration, moment - Moment.now()), event)
    armed = true
  finally:
    if not armed and d.regionVisit[idx] == rv:
      d.regionVisiting[idx] = false
  true

proc settle[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
) {.gcsafe, raises: [].} =
  if d.machineOf.isFinal(d.state):
    d.closeAllRegions()
    d.completeWaiters()
    return
  if not d.running or not d.active:
    return
  for i in 0 ..< d.machineOf.regions.len:
    if d.state in d.machineOf.regions[i].states and not d.regionVisiting[i]:
      if not d.openRegionVisit(i):
        return
  if not d.visiting:
    d.visiting = true
    let visit = d.visit
    var due: seq[(Moment, Ev)]
    var armed = false
    try:
      for (deadline, event) in d.deadlines[d.state]:
        let moment = deadline()
        if not d.running or d.visit != visit:
          armed = true
          return
        due.add((moment, event))
      for (delay, event) in d.delays[d.state]:
        d.startStateTimer(delay, event)
      for (moment, event) in due:
        if moment == Moment.high or moment >= Moment.high - seconds(1):
          continue
        d.startStateTimer(max(ZeroDuration, moment - Moment.now()), event)
      armed = true
    finally:
      if not armed and d.visit == visit:
        d.visiting = false
  if d.current.isNil and not d.activityHalted:
    d.endingActivities.keepItIf(not it.finished())
    if d.handoff == FsmHandoffMode.Sequential and d.endingActivities.len > 0:
      if not d.waitingHandoff:
        d.waitingHandoff = true
        let blocker = d.endingActivities[0]
        let scheduler = d.scheduler
        let job = d.settleJob()
        blocker.addCallback(
          proc(udata: pointer) {.gcsafe, raises: [].} =
            d.waitingHandoff = false
            scheduler.postExternal(job)
        )
    else:
      d.startActivity()

proc stop*[S, T, G, E, C, Ev](
  d: FsmDriver[S, T, G, E, C, Ev],
  grace: Duration = InfiniteDuration,
): Future[void] {.async: (raises: []).}
  ## Stops the driver, keeping `state` without running exit effects. Waits up
  ## to `grace` (default `InfiniteDuration`) for every cancelled activity and
  ## timer to finish teardown.
  ## Do not `await d.stop()` from inside an activity owned by `d` (that waits
  ## on the activity itself and deadlocks), and note that calling `stop`
  ## synchronously before an activity's first `await` completes before that
  ## activity's future is registered.

proc stopFor[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], state: S) =
  var due: seq[StopRequest[S]]
  for request in d.requests:
    if request.state == state:
      due.add(request)
  if due.len == 0:
    return
  d.requests.keepItIf(it.state != state)
  for request in due:
    let done = request.done
    let stopping = d.stop(grace = request.grace)
    stopping.addCallback(
      proc(udata: pointer) {.gcsafe, raises: [].} =
        done.cancelCallback = nil
        if not done.finished():
          done.complete()
    )

proc entered[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], state: S) =
  if d.machineOf.isFinal(state):
    d.running = false
    d.active = false
    d.closeAllRegions()
  d.stopFor(state)
  if d.machineOf.isFinal(state):
    d.cancelRequests()
    d.completeWaiters()

func counts[S, T, G, E](
    m: FsmMachine[S, T, G, E], state: S, trigger: T, accepted: set[T]
): bool =
  if trigger notin accepted:
    return false
  for arrow in m.transitions(state):
    if trigger in arrow.triggers:
      when G isnot FsmNoGuard:
        if (arrow.guards * arrow.negated) != {}:
          continue
      return true
  false

proc fireOnStop[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  let stoppedState = d.state
  if not d.onStop.isNil:
    d.onStop()
  if not d.running and not d.onStopState.isNil:
    d.onStopState(stoppedState)

proc flushDeferredStop[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  if d.stopRequestedInStep:
    d.stopRequestedInStep = false
    if not (d.begun and d.machineOf.isFinal(d.state)):
      d.fireOnStop()

proc handle[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], event: Ev, own: bool
) {.gcsafe, raises: [].} =
  if not d.running or not d.begun or d.machineOf.isFinal(d.state):
    d.drop(event)
    return
  let trigger: T = when Ev is T: event else: event.trigger
  if own and trigger notin d.machineOf.triggers(d.state):
    d.activityHalted = true
    inc d.invalidEvents
    if not d.onInvalidEvent.isNil:
      d.onInvalidEvent(d.state, event)
    return
  let accepted =
    if own:
      d.machineOf.triggers(d.state)
    else:
      d.machineOf.accepts(d.state)
  if d.machineOf.counts(d.state, trigger, accepted):
    d.scheduler.countStep()
  let prevState = d.state
  d.inStep = true
  d.stopRequestedInStep = false
  var completedStep = false
  try:
    let fired =
      try:
        d.doStep(d.shared, d.ctxBox.value, d.state, event, accepted)
      finally:
        d.inStep = false
    if fired.handled and not fired.transition.internal:
      d.endStateVisit()
      for i in 0 ..< d.machineOf.regions.len:
        if prevState in d.machineOf.regions[i].states and
            d.state notin d.machineOf.regions[i].states:
          d.closeRegionVisit(i)
      if d.machineOf.isFinal(d.state):
        d.running = false
        d.active = false
        d.closeAllRegions()
    if not d.onStep.isNil:
      d.onStep(event, fired)
    d.flushDeferredStop()
    completedStep = true
    if fired.handled and not fired.transition.internal:
      d.entered(d.state)
  finally:
    if not completedStep:
      d.flushDeferredStop()
  d.scheduler.postSettle(d.settleJob())

proc handleJob[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], event: Ev): Job =
  result = proc() {.gcsafe, raises: [].} =
    d.handle(event, own = false)

proc startEventJob[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], event: Ev, gen: uint64
): Job =
  result = proc() {.gcsafe, raises: [].} =
    if d.startGen != gen:
      d.drop(event)
      return
    if d.pendingStartEvents > 0:
      dec d.pendingStartEvents
    d.handle(event, own = false)

proc post*[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], event: Ev) =
  ## Delivers `event` to the driver (within the active cascade if one is running).
  if d.pendingStartEvents > 0 and not d.active and
      d.scheduler.hasStartEvents and
      (d.startedInStart or not d.scheduler.inStart):
    inc d.pendingStartEvents
    d.scheduler.postStartEvent(d.startEventJob(event, d.startGen))
  else:
    d.scheduler.schedule(d.handleJob(event))

proc takeStart[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  d.begun = true
  d.active = true
  d.startPending = false
  d.startedInStart = false
  d.inStep = true
  d.stopRequestedInStep = false
  try:
    d.doStart(d.shared, d.ctxBox.value, d.state)
  finally:
    d.inStep = false
    d.flushDeferredStop()
  d.entered(d.state)

proc startJob[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], gen: uint64
): Job =
  result = proc() {.gcsafe, raises: [].} =
    if d.running and not d.begun and d.startGen == gen:
      d.takeStart()
      d.scheduler.postSettle(d.settleJob())

proc resume[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]): bool =
  d.active = true
  d.startPending = false
  d.startedInStart = false
  if not d.onResume.isNil:
    d.onResume()
  if d.running and not d.onResumeState.isNil:
    d.onResumeState(d.state)
  d.running

proc resumeJob[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], gen: uint64
): Job =
  result = proc() {.gcsafe, raises: [].} =
    if d.running and d.begun and d.startGen == gen and not d.machineOf.isFinal(d.state):
      if d.resume():
        d.scheduler.postSettle(d.settleJob())

proc queueStartJob[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev], gen: uint64
) =
  d.startPending = true
  d.queuedAbortGen = d.scheduler.abortGen
  if not d.begun:
    d.scheduler.postStart(d.startJob(gen))
  else:
    d.scheduler.postStart(d.resumeJob(gen))

proc start*[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  ## Starts or resumes the driver. First start runs the start transition and
  ## entry effects; subsequent starts (and restored drivers) run `onResume`
  ## without entry effects. Calling `start` on a driver already in a final
  ## state is a no-op.
  if d.begun and d.machineOf.isFinal(d.state):
    return
  if d.running:
    let startLost =
      not d.active and (not d.startPending or d.queuedAbortGen != d.scheduler.abortGen)
    if startLost:
      d.pendingStartEvents = 0
      d.startedInStart = false
      inc d.startGen
      d.queueStartJob(d.startGen)
    elif d.active:
      d.scheduler.postSettle(d.settleJob())
      d.scheduler.drain()
    return
  d.running = true
  inc d.startGen
  d.queueStartJob(d.startGen)

proc start*[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], event: Ev) =
  ## Starts or resumes the driver and steps with `event` once start cascades
  ## have settled (before opening the visit). If the driver is already in a
  ## final state, `event` is dropped.
  if d.begun and d.machineOf.isFinal(d.state):
    d.drop(event)
    return
  if d.running:
    let startLost =
      not d.active and (not d.startPending or d.queuedAbortGen != d.scheduler.abortGen)
    if startLost:
      d.pendingStartEvents = 0
      inc d.startGen
      let gen = d.startGen
      d.startedInStart = d.scheduler.inStart
      d.scheduler.cascade:
        d.queueStartJob(gen)
        inc d.pendingStartEvents
        d.scheduler.postStartEvent(d.startEventJob(event, gen))
    elif not d.active:
      if d.scheduler.inStart:
        d.startedInStart = true
      inc d.pendingStartEvents
      d.scheduler.postStartEvent(d.startEventJob(event, d.startGen))
    else:
      d.post(event)
    return
  d.running = true
  inc d.startGen
  let gen = d.startGen
  d.startedInStart = d.scheduler.inStart
  d.scheduler.cascade:
    d.queueStartJob(gen)
    inc d.pendingStartEvents
    d.scheduler.postStartEvent(d.startEventJob(event, gen))

proc isRunning*(d: FsmDriver): bool =
  ## True while `d` is started and has neither been stopped nor reached a final state.
  d.running

proc beginStop*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
): seq[FutureBase] =
  ## Synchronously stops the driver, cancels active activities and timers, runs
  ## `onStop`, and returns still-unfinished teardown futures.
  let wasActive = d.active
  d.running = false
  d.active = false
  d.startPending = false
  d.startedInStart = false
  d.pendingStartEvents = 0
  inc d.startGen
  d.endStateVisit()
  d.closeAllRegions()
  if wasActive and (not d.onStop.isNil or not d.onStopState.isNil):
    if d.inStep:
      d.stopRequestedInStep = true
    elif not (d.begun and d.machineOf.isFinal(d.state)):
      d.fireOnStop()
  d.endingActivities.keepItIf(not it.finished())
  d.endingTimers.keepItIf(not it.finished())
  result = d.endingActivities & d.endingTimers

proc pruneEnding*[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  ## Removes already-finished futures from the driver's teardown lists.
  d.endingActivities.keepItIf(not it.finished())
  d.endingTimers.keepItIf(not it.finished())

proc waitEnding(
    pending: seq[FutureBase], grace: Duration
): Future[void] {.async: (raises: []).} =
  var unfinished: seq[FutureBase]
  for f in pending:
    if not f.finished():
      unfinished.add(f)
  if unfinished.len == 0:
    return
  if grace != InfiniteDuration and grace <= ZeroDuration:
    return
  let done =
    Future[void].Raising([]).init("fefsm.stopWait", {FutureFlag.OwnCancelSchedule})
  done.cancelCallback = nil
  var remaining = unfinished.len
  proc onPending(udata: pointer) {.gcsafe, raises: [].} =
    dec remaining
    if remaining == 0 and not done.finished():
      done.complete()
  for f in unfinished:
    f.addCallback(onPending)
  var timer: Future[void].Raising([CancelledError]) = nil
  if isOverflowSafeDelay(grace):
    timer = sleepAsync(grace)
    let tBase = FutureBase(timer)
    if tBase.finished():
      if not done.finished():
        done.complete()
    else:
      tBase.addCallback(
        proc(udata: pointer) {.gcsafe, raises: [].} =
          if not done.finished():
            done.complete()
      )
  await noCancel done
  for f in unfinished:
    if not f.finished():
      f.removeCallback(onPending)
  if not timer.isNil and not timer.finished():
    timer.cancelSoon()

proc stop*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev],
    grace: Duration = InfiniteDuration,
): Future[void] {.async: (raises: []).} =
  let pending = d.beginStop()
  await waitEnding(pending, grace)
  d.pruneEnding()

proc stop*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev],
    graceMs: int,
): Future[void] {.async: (raises: []).} =
  ## Stops `d`, waiting at most `graceMs` milliseconds for cancelled activities
  ## and timers to finish teardown.
  await d.stop(grace = safeGraceDuration(graceMs))

proc stopAt*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev],
    state: S,
    grace: Duration = InfiniteDuration,
): Future[void].Raising([CancelledError]) =
  ## Stops the driver the next time a non-internal transition (or initial start)
  ## enters `state`, after entry effects and before opening the visit, waiting
  ## up to `grace` (default `InfiniteDuration`) for teardown.
  ## Cancels the returned future (`CancelledError`) if the driver is already in
  ## or enters a final state before reaching `state`.
  let done = Future[void].Raising([CancelledError]).init(
      "fefsm.stopAt", {FutureFlag.OwnCancelSchedule}
    )
  if d.begun and d.machineOf.isFinal(d.state):
    done.cancelAndSchedule()
    return done
  done.cancelCallback = proc(udata: pointer) {.gcsafe, raises: [].} =
    d.requests.keepItIf(it.done != done)
    done.cancelAndSchedule()
  d.requests.add(StopRequest[S](state: state, grace: grace, done: done))
  done

proc waitFinal*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev]
): Future[void].Raising([CancelledError]) =
  ## Completes once the driver reaches any final state.
  let waiter = Future[void].Raising([CancelledError]).init("fefsm.waitFinal")
  if d.begun and d.machineOf.isFinal(d.state):
    waiter.complete()
    return waiter
  waiter.cancelCallback = proc(udata: pointer) {.gcsafe, raises: [].} =
    d.waiters.keepItIf(it != waiter)
  d.waiters.add(waiter)
  waiter

# ---------------------------------------------------------------------------
# `drive` macro: compiles hooks + activities + timers into real exported procs
# ---------------------------------------------------------------------------

func checkBindingRuntime(problem: string) =
  if problem.len > 0:
    raiseAssert problem

proc readRegionsPragma(sym: NimNode): tuple[hasMeta: bool, names: seq[string]] =
  if sym.kind != nnkSym:
    return (false, @[])
  let impl = sym.getImpl()
  if impl.kind == nnkTypeDef and impl[0].kind == nnkPragmaExpr:
    for pr in impl[0][1]:
      if pr.kind in {nnkExprColonExpr, nnkCall} and pr.len >= 2 and
          pr[0].eqIdent("fefsmRegions") and pr[1].kind == nnkStrLit:
        let raw = pr[1].strVal
        if raw.len == 0:
          return (true, @[])
        return (true, raw.split('\n'))
  (false, @[])

proc declaredRegionsOf(stateType: NimNode): tuple[hasMeta: bool, names: seq[string]] =
  ## Reads compile-time `{.fefsmRegions: "...".}` metadata attached to
  ## `machine`-generated state enums — works across selective imports,
  ## `import nil`, dot-qualified aliases (`m.FooState`), generic aliases, and
  ## `typeof(...)` aliases by resolving the canonical enum via its first field.
  var impl = stateType.getTypeImpl()
  if impl.kind == nnkBracketExpr and impl.len >= 2 and impl[0].eqIdent("typeDesc"):
    impl = impl[1].getTypeImpl()
  if impl.kind == nnkEnumTy and impl.len >= 2:
    let field = if impl[1].kind == nnkEnumFieldDef: impl[1][0] else: impl[1]
    let got = readRegionsPragma(field.getTypeInst())
    if got.hasMeta:
      return got
  var sym = stateType
  if sym.kind == nnkBracketExpr and sym.len == 2 and sym[0].eqIdent("typedesc"):
    sym = sym[1]
  readRegionsPragma(sym)

proc hasDeclaredRegion(names: openArray[string], target: string): bool =
  for r in names:
    if target.len > 0 and r.len > 0 and target[0] == r[0] and
        cmpIgnoreStyle(target, r) == 0:
      return true
  false

macro driveFor(
    machine: typed,
    context, eventArg: untyped,
    constructor: static string,
    body: untyped,
): untyped =
  let ctxName = ident($context[0])
  let ctxType = context[1]
  if ctxType.kind == nnkVarTy:
    error(
      "`drive` requires a reference/value handle context (not `var`); use `implement` for stack-allocated `var` contexts",
      ctxType,
    )
  let place = newEmptyNode()
  place.copyLineInfo(machine)
  let isType = isMachineTypeDesc(machine)
  let args = machineArgs(machine)
  let (stateType, triggerType, guardType, effectType) = (args[0], args[1], args[2], args[3])
  let (hasRegionMeta, declaredRegions) = declaredRegionsOf(stateType)
  let states = enumNames(args[0], machine)
  let triggers = enumNames(args[1], machine)
  let guards = enumNames(args[2], machine)
  let effects = enumNames(args[3], machine)
  let machineName = machine.repr

  let withData = eventArg.kind == nnkExprColonExpr
  let eventParam = if withData: ident($eventArg[0]) else: ident"event"
  let eventType = if withData: eventArg[1] else: triggerType

  const reserved = ["state", "guard", "effect", "driver", "scheduler", "handoff", "result"]
  if reserved.hasName($ctxName) or (not withData and ctxName.eqIdent("event")):
    error("`" & $ctxName & "` is reserved in `drive`; choose another context name", context[0])
  if withData and (reserved.hasName($eventParam) or eventParam.eqIdent($ctxName)):
    error("`" & $eventParam & "` is reserved or conflicts with context name", eventArg[0])

  proc eventOf(trigger: NimNode): NimNode =
    if withData:
      newCall(bindSym"asTimerEvent", trigger, eventType)
    else:
      trigger

  let stateParam = ident"state"
  let d = ident"driver"

  var guardBranches, effectBranches: seq[HookBranch]
  var activities: seq[(string, NimNode, bool, NimNode)]
  var timerDecls: seq[(string, NimNode, NimNode, NimNode, NimNode)] # kind, target, delayOrDeadline, trig, loc
  var onStepBody, onStopBody, onResumeBody, onDropBody, onAbortBody, onInvalidBody, unhandledBody: NimNode
  var onStepEvName, onStepFiredName, onStopStName, onResumeStName, onDropName, onAbortName, onInvalidStName, onInvalidEvName: NimNode
  var handoffNode: NimNode
  var externalHooks = false
  var externalHooksLoc: NimNode

  proc bodyOf(line: NimNode): NimNode =
    if line[^1].kind != nnkStmtList:
      error("expected block or `= expression` for `" & $line[0] & "`", line)
    line[^1]

  proc nameOf(line: NimNode, what, example: string): (string, NimNode) =
    if line.len != 3 or line[1].kind != nnkIdent:
      let art = if what.len > 0 and what[0] in {'a', 'e', 'i', 'o', 'u'}: "an " else: "a "
      error("`" & $line[0] & "` expects " & art & what & " name, e.g. `" & example & "`", line[0])
    ($line[1], line[1])

  proc once(hook, line: NimNode) =
    if not hook.isNil:
      error("duplicate `" & $line[0] & "` line in `drive`", line[0])

  proc blockOnly(line: NimNode) =
    if line.kind != nnkCall or line.len != 2 or line[1].kind != nnkStmtList:
      error("expected `" & $line[0] & ":` or `" & $line[0] & " = code`", line)

  for raw in body:
    if raw.kind == nnkCommentStmt:
      continue
    if raw.kind == nnkDiscardStmt and raw[0].kind == nnkEmpty:
      continue
    let (line, oneLine) = normalizeClause(raw)

    let head =
      if line.kind in {nnkCommand, nnkCall} and line[0].kind == nnkIdent: $line[0] else: ""
    case head
    of "hooks":
      if line.len == 2 and line[1].eqIdent("external"):
        if externalHooks:
          error("duplicate `hooks external` line in `drive`", line)
        externalHooks = true
        externalHooksLoc = line
      else:
        error("expected `hooks external`", line)
    of "handoff":
      if line.len != 2 or line[1].kind != nnkIdent or
          not (line[1].eqIdent("Sequential") or line[1].eqIdent("Concurrent")):
        error("expected `handoff Sequential` or `handoff Concurrent`", line)
      once(handoffNode, line)
      handoffNode = newDotExpr(bindSym"FsmHandoffMode", ident($line[1])).withPlace(line[1])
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
    of "activity":
      let (name, loc) = line.nameOf("state", "activity Asking = future")
      if not states.hasName(name):
        error("`" & name & "` is not a state of `" & machineName & "`", loc)
      for (other, _, _, _) in activities:
        if other.eqIdent(name):
          error("duplicate `activity` for state `" & name & "`", loc)
      activities.add((name, bodyOf(line), oneLine, loc))
    of "after", "at":
      if line.len != 4:
        error("`" & head & "` syntax is `" & head & " StateOrRegion, delay, Trigger`", line)
      timerDecls.add((head, line[1], line[2], line[3], line[0]))
    of "onStep":
      once(onStepBody, line)
      if line.len == 3 and line[1].kind == nnkIdent:
        onStepEvName = genSym(nskParam, "fefsmEv")
        onStepFiredName = line[1]
        onStepBody = bodyOf(line)
      elif line.len == 4 and line[1].kind == nnkIdent and line[2].kind == nnkIdent:
        onStepEvName = line[1]
        onStepFiredName = line[2]
        onStepBody = bodyOf(line)
      else:
        error("expected `onStep fired:` or `onStep(ev, fired):`", line)
    of "onDrop":
      once(onDropBody, line)
      if line.len != 3 or line[1].kind != nnkIdent:
        error("expected `onDrop ev:`", line)
      onDropName = line[1]
      onDropBody = bodyOf(line)
    of "onAbort":
      once(onAbortBody, line)
      if line.len != 3 or line[1].kind != nnkIdent:
        error("expected `onAbort state:`", line)
      onAbortName = line[1]
      onAbortBody = bodyOf(line)
    of "onInvalidEvent":
      once(onInvalidBody, line)
      if line.len != 4 or line[1].kind != nnkIdent or line[2].kind != nnkIdent:
        error("expected `onInvalidEvent(state, ev):`", line)
      onInvalidStName = line[1]
      onInvalidEvName = line[2]
      onInvalidBody = bodyOf(line)
    of "onStop":
      once(onStopBody, line)
      if line.kind == nnkCall and line.len == 2 and line[1].kind == nnkStmtList:
        onStopBody = bodyOf(line)
      elif line.len == 3 and line[1].kind == nnkIdent and line[2].kind == nnkStmtList:
        onStopStName = line[1]
        onStopBody = bodyOf(line)
      else:
        error("expected `onStop:`, `onStop = code`, `onStop state:`, or `onStop state = code`", line)
    of "onResume":
      once(onResumeBody, line)
      if line.kind == nnkCall and line.len == 2 and line[1].kind == nnkStmtList:
        onResumeBody = bodyOf(line)
      elif line.len == 3 and line[1].kind == nnkIdent and line[2].kind == nnkStmtList:
        onResumeStName = line[1]
        onResumeBody = bodyOf(line)
      else:
        error("expected `onResume:`, `onResume = code`, `onResume state:`, or `onResume state = code`", line)
    of "unhandled":
      blockOnly(line)
      once(unhandledBody, line)
      unhandledBody = bodyOf(line)
      if givesState(unhandledBody, states, stateType):
        error(unhandledValueText, unhandledBody)
    else:
      error(
        "expected `guard`, `effect`, `activity`, `after`, `at`, `onStep`, `onDrop`, `onStop`, `onResume`, `onAbort`, `onInvalidEvent`, `unhandled`, `handoff`, or `hooks external`",
        line,
      )

  result = newStmtList()
  if withData:
    result.add emitEventTypeCheck(eventType, eventArg, triggerType, machineName, bindSym"fefsmRefuse")

  if externalHooks and
      (guardBranches.len > 0 or effectBranches.len > 0 or not unhandledBody.isNil):
    error(
      "`hooks external` cannot be combined with inline `guard`, `effect`, or `unhandled` clauses in `drive`",
      externalHooksLoc,
    )

  let isConstMachine = not isType and machine.kind == nnkSym and machine.symKind == nskConst
  let isLetMachine = not isType and machine.kind == nnkSym and machine.symKind == nskLet
  let isVarMachine = not isType and not isConstMachine and not isLetMachine

  if not externalHooks:
    result.add emitContextHooks(
      machine, ctxName, ctxType, eventParam, eventType,
      stateType, triggerType, guardType, effectType,
      machineName, guards, effects, guardBranches, effectBranches,
      unhandledBody, body, withData, isType or isVarMachine, requireGcsafe = true,
      bindSym"fefsmCheckBinding", bindSym"eventEffectProblem", bindSym"fefsmNoValue",
    )

  # Hygienically bind Chronos and driver runtime symbols so `drive` works under
  # selective imports (e.g. `from fefsm/fsm_driver import drive`).
  let futureSym = bindSym"Future"
  let raisingSym = bindSym"Raising"
  let cancelledSym = bindSym"CancelledError"
  let asyncSym = bindSym"async"
  let momentSym = bindSym"Moment"
  let schedulerSym = bindSym"FsmScheduler"
  let handoffSym = bindSym"FsmHandoffMode"
  let newDriverSym = bindSym"newFsmDriver"
  let newSharedSym = bindSym"newFsmSharedMachine"
  let afterSym = bindSym"after"
  let atSym = bindSym"at"
  let afterRegionSym = bindSym"afterRegion"
  let atRegionSym = bindSym"atRegion"

  # Emit activity helper procs inside the defining module (encapsulation preserved,
  # identical ctx-only scope for both one-line and block forms).
  let actCase = nnkCaseStmt.newTree(stateParam)
  for (name, code, oneLine, loc) in activities:
    let actProc = genSym(nskProc, "activity" & name)
    let retFuture = newCall(
      raisingSym,
      nnkBracketExpr.newTree(futureSym, eventType),
      nnkBracket.newTree(cancelledSym),
    )
    if oneLine:
      let checked = code.copyNimTree
      let chk = gcsafeCheck(
        quote do:
          proc(): `retFuture` {.gcsafe, raises: [].} =
            `checked`,
        "activity `" & name & "`",
        machineName,
        code,
      )
      result.add quote do:
        proc `actProc`(
            `ctxName`: `ctxType`
        ): `retFuture` {.gcsafe, raises: [].} =
          `chk`
          return `code`
    else:
      let asyncPragma = nnkPragma.newTree(
        nnkExprColonExpr.newTree(
          asyncSym,
          nnkTupleConstr.newTree(
            nnkExprColonExpr.newTree(ident"raises", nnkBracket.newTree(cancelledSym))
          ),
        )
      )
      let actDef = nnkProcDef.newTree(
        actProc,
        newEmptyNode(),
        newEmptyNode(),
        nnkFormalParams.newTree(
          nnkBracketExpr.newTree(futureSym, eventType),
          nnkIdentDefs.newTree(ctxName, ctxType, newEmptyNode()),
        ),
        asyncPragma,
        newEmptyNode(),
        code,
      )
      actDef.copyLineInfo(loc)
      result.add actDef
    actCase.add(
      nnkOfBranch.newTree(
        newDotExpr(stateType, ident(name)),
        newStmtList(nnkReturnStmt.newTree(newCall(actProc, ctxName))),
      )
    )
  actCase.add(nnkElse.newTree(newStmtList(nnkReturnStmt.newTree(newNilLit()))))

  let driverRetType = nnkBracketExpr.newTree(
    bindSym"FsmDriver", stateType, triggerType, guardType, effectType, ctxType, eventType
  )
  let firedType = nnkBracketExpr.newTree(
    bindSym"FsmFiredTransition", stateType, triggerType, guardType, effectType
  )
  let handoffVal =
    if handoffNode.isNil:
      newDotExpr(handoffSym, ident"Sequential")
    else:
      handoffNode

  # Build body of the real exported constructor proc!
  let mParam = genSym(nskParam, "fefsmShared")
  let initMParam = genSym(nskParam, "fefsmInitShared")
  let mValParam = genSym(nskParam, "fefsmMachine")
  let schedParam = ident"scheduler"
  let sharedSym = genSym(nskLet, "shared" & constructor)
  let mExpr =
    if isType or isVarMachine: newCall(bindSym"machineOf", initMParam)
    elif isConstMachine: machine
    else: newCall(bindSym"machineOf", sharedSym)
  let mCheckExpr =
    if isType or isVarMachine: newCall(bindSym"machineOf", initMParam)
    else: machine
  let statesSym = bindSym"states"
  let regionIndexSym = bindSym"regionIndex"

  let liveBox = genSym(nskLet, "liveBox")
  proc wrapLiveCtx(body: NimNode): NimNode =
    let boxVal = newDotExpr(liveBox, ident"value")
    quote do:
      when `ctxType` is ref:
        `body`
      else:
        let `ctxName` = `boxVal`
        `body`

  let bodyStmts = newStmtList()
  let liveBoxCall = newCall(bindSym"fefsmLiveCtxBox", d)
  bodyStmts.add quote do:
    let `liveBox` {.used.} = `liveBoxCall`
  # Static (for const/let machines) or per-construction (for machine types & var machines) checks.
  if (isType or isVarMachine) and not externalHooks:
    for (name, code, loc) in effectBranches:
      if usesIdent(code, $eventParam):
        let efSym = newDotExpr(effectType, ident(name))
        bodyStmts.add newCall(
          bindSym"checkBindingRuntime",
          newCall(bindSym"eventEffectProblem", mExpr.copyNimTree, efSym),
        )
  for (name, _, _, loc) in activities:
    let stNode = newDotExpr(stateType, ident(name))
    if isType:
      let chk = newCall(
        bindSym"checkBindingRuntime",
        newCall(bindSym"activityProblem", mExpr.copyNimTree, stNode),
      )
      let mCopy = mExpr.copyNimTree
      let stCopy = stNode.copyNimTree
      bodyStmts.add quote do:
        if `stCopy` in `statesSym`(`mCopy`):
          `chk`
    elif isVarMachine:
      bodyStmts.add newCall(
        bindSym"checkBindingRuntime",
        newCall(bindSym"activityProblem", mExpr.copyNimTree, stNode),
      )
    else:
      result.add newCall(
        bindSym"fefsmCheckBinding",
        newCall(bindSym"activityProblem", mCheckExpr.copyNimTree, stNode),
        loc,
      )

  if activities.len > 0:
    let actDispatch = genSym(nskProc, "dispatchActivity")
    let actBody = wrapLiveCtx(actCase)
    let retFuture = newCall(
      raisingSym,
      nnkBracketExpr.newTree(futureSym, eventType),
      nnkBracket.newTree(cancelledSym),
    )
    bodyStmts.add quote do:
      proc `actDispatch`(
          `stateParam`: `stateType`
      ): `retFuture` {.gcsafe, raises: [].} =
        `actBody`
      `d`.activity = `actDispatch`

  # Wire timers: if `target` is an ident matching a region of the machine, bind
  # a region timer; otherwise bind per-state timer(s).
  # Every timer validates inside `initProc` (at compile time via `fefsmRefuse`
  # whenever the machine, target, and trigger are static; otherwise once at
  # driver construction) so `ctx`/`driver` targets work, side-effecting timer
  # expressions never run at import time, and `delay`/`event` evaluate once.
  for decl in timerDecls:
    let (kind, targetNode, delayNode, trigNode, loc) = decl
    let trigRaw = qualified(trigNode, triggers, triggerType)
    let timerEv = eventOf(trigRaw)
    let trigQual =
      if withData: newCall(bindSym"asTimerTrigger", timerEv.copyNimTree, triggerType)
      else: trigRaw
    let rawStates = qualified(targetNode, states, stateType)
    let statesSet = newCall(bindSym"asTimerStates", rawStates)
    let evSym = genSym(nskLet, "timerEv")
    let evTrig =
      if withData: newCall(bindSym"asTimerTrigger", evSym, triggerType)
      else: evSym
    let stSym = genSym(nskLet, "timerStates")

    if kind == "at":
      let checked = delayNode.copyNimTree
      bodyStmts.add gcsafeCheck(
        quote do:
          proc(): `momentSym` {.gcsafe, raises: [].} =
            `checked`,
        "deadline of `at`",
        machineName,
        delayNode,
      )

    let liveDelayBody = wrapLiveCtx(delayNode.copyNimTree)

    proc makeBindRegion(rNameLit: NimNode): NimNode =
      if kind == "after":
        quote do:
          `afterRegionSym`(`d`, `rNameLit`, `delayNode`, `evSym`)
      else:
        quote do:
          `atRegionSym`(
            `d`,
            `rNameLit`,
            proc(): `momentSym` {.gcsafe, raises: [].} =
              `liveDelayBody`,
            `evSym`,
          )

    proc makeBindStates(targetSetSym: NimNode): NimNode =
      if kind == "after":
        quote do:
          `afterSym`(`d`, `targetSetSym`, `delayNode`, `evSym`)
      else:
        quote do:
          `atSym`(
            `d`,
            `targetSetSym`,
            proc(): `momentSym` {.gcsafe, raises: [].} =
              `liveDelayBody`,
            `evSym`,
          )

    proc makeRegionCheck(rNameLit: NimNode): NimNode =
      let rtCheck = newCall(
        bindSym"checkBindingRuntime",
        newCall(bindSym"regionTimerProblem", mExpr.copyNimTree, rNameLit, evTrig.copyNimTree),
      )
      if isConstMachine:
        let stProb = newCall(
          bindSym"regionTimerProblem", mCheckExpr.copyNimTree, rNameLit, trigQual.copyNimTree
        )
        let stRefuse = newCall(bindSym"fefsmRefuse", stProb.copyNimTree, loc)
        quote do:
          when compiles(static(`stProb`)):
            `stRefuse`
          else:
            `rtCheck`
      else:
        rtCheck

    proc makeStateCheck(targetSetSym: NimNode, allowStatic: bool): NimNode =
      let rtCheck = newCall(
        bindSym"checkBindingRuntime",
        newCall(bindSym"timerProblem", mExpr.copyNimTree, targetSetSym, evTrig.copyNimTree),
      )
      if isConstMachine and allowStatic:
        let stProb = newCall(
          bindSym"timerProblem", mCheckExpr.copyNimTree, statesSet.copyNimTree, trigQual.copyNimTree
        )
        let stRefuse = newCall(bindSym"fefsmRefuse", stProb.copyNimTree, loc)
        quote do:
          when compiles(static(`stProb`)):
            `stRefuse`
          else:
            `rtCheck`
      else:
        rtCheck

    if targetNode.kind == nnkStrLit:
      let rNameLit = newLit(targetNode.strVal)
      let bindRegion = makeBindRegion(rNameLit)
      if isType:
        let mCopy = mExpr.copyNimTree
        let regionCheck = makeRegionCheck(rNameLit)
        if hasRegionMeta and not declaredRegions.hasDeclaredRegion(targetNode.strVal):
          error("unknown region `" & targetNode.strVal & "` on `" & machineName & "`", targetNode)
        bodyStmts.add quote do:
          if `regionIndexSym`(`mCopy`, `rNameLit`) >= 0:
            let `evSym` = `timerEv`
            `regionCheck`
            `bindRegion`
      else:
        let regionCheck = makeRegionCheck(rNameLit)
        bodyStmts.add quote do:
          let `evSym` = `timerEv`
          `regionCheck`
          `bindRegion`
    elif (targetNode.kind == nnkIdent and not states.hasName($targetNode)) or
        (targetNode.kind == nnkDotExpr and targetNode.len == 2 and
          targetNode[0].kind == nnkIdent and
          not targetNode[0].eqIdent($ctxName) and not targetNode[0].eqIdent("driver") and
          targetNode[1].kind == nnkIdent and not states.hasName($targetNode[1])):
      let regionIdentName =
        if targetNode.kind == nnkDotExpr: $targetNode[1] else: $targetNode
      let rNameLit = newLit(regionIdentName)
      let bindRegion = makeBindRegion(rNameLit)
      if not isType:
        let mCopy = mExpr.copyNimTree
        let regionCheck = makeRegionCheck(rNameLit)
        let stateCheck = makeStateCheck(stSym, allowStatic = true)
        let bindStates = makeBindStates(stSym)
        if isConstMachine:
          bodyStmts.add quote do:
            when static(`regionIndexSym`(`mCopy`, `rNameLit`)) >= 0:
              let `evSym` = `timerEv`
              `regionCheck`
              `bindRegion`
            else:
              let `stSym` = `statesSet`
              let `evSym` = `timerEv`
              `stateCheck`
              `bindStates`
        else:
          bodyStmts.add quote do:
            if `regionIndexSym`(`mCopy`, `rNameLit`) >= 0:
              let `evSym` = `timerEv`
              `regionCheck`
              `bindRegion`
            else:
              when compiles(`statesSet` * `statesSym`(`mCopy`)):
                let `stSym` = `statesSet`
                let `evSym` = `timerEv`
                `stateCheck`
                `bindStates`
              else:
                raiseAssert "unknown region `" & `rNameLit` & "`"
      else:
        let mCopy = mExpr.copyNimTree
        let regionCheck = makeRegionCheck(rNameLit)
        let activeSym = genSym(nskLet, "activeStates")
        let activeStateCheck = makeStateCheck(activeSym, allowStatic = false)
        let bindActive = makeBindStates(activeSym)
        let badTargetMsg = newLit(
          "`" & $targetNode & "` is not a state, visible state set, or declared region of `" &
            machineName & "`"
        )
        let badManualMsg = newLit(
          "`" & $targetNode & "` is not a state or visible state set of `" & machineName &
            "`; quote optional region names as `\"" & $targetNode & "\"`"
        )
        let refuseBadTarget = newCall(bindSym"fefsmRefuse", badTargetMsg, targetNode)
        let refuseBadManual = newCall(bindSym"fefsmRefuse", badManualMsg, targetNode)
        if hasRegionMeta:
          if declaredRegions.hasDeclaredRegion(regionIdentName):
            bodyStmts.add quote do:
              if `regionIndexSym`(`mCopy`, `rNameLit`) >= 0:
                let `evSym` = `timerEv`
                `regionCheck`
                `bindRegion`
          else:
            bodyStmts.add quote do:
              if `regionIndexSym`(`mCopy`, `rNameLit`) >= 0:
                let `evSym` = `timerEv`
                `regionCheck`
                `bindRegion`
              else:
                when compiles(`statesSet` * `statesSym`(`mCopy`)):
                  let `activeSym` = `statesSet` * `statesSym`(`mCopy`)
                  if `activeSym` != {}:
                    let `evSym` = `timerEv`
                    `activeStateCheck`
                    `bindActive`
                else:
                  `refuseBadTarget`
        else:
          bodyStmts.add quote do:
            if `regionIndexSym`(`mCopy`, `rNameLit`) >= 0:
              let `evSym` = `timerEv`
              `regionCheck`
              `bindRegion`
            else:
              when compiles(`statesSet` * `statesSym`(`mCopy`)):
                let `activeSym` = `statesSet` * `statesSym`(`mCopy`)
                if `activeSym` != {}:
                  let `evSym` = `timerEv`
                  `activeStateCheck`
                  `bindActive`
              else:
                `refuseBadManual`
    else:
      if isType:
        let activeSym = genSym(nskLet, "activeStates")
        let mCopy = mExpr.copyNimTree
        let stateCheck = makeStateCheck(activeSym, allowStatic = false)
        let bindTimers = makeBindStates(activeSym)
        bodyStmts.add quote do:
          let `activeSym` = `statesSet` * `statesSym`(`mCopy`)
          if `activeSym` != {}:
            let `evSym` = `timerEv`
            `stateCheck`
            `bindTimers`
      else:
        let stateCheck = makeStateCheck(stSym, allowStatic = true)
        let bindTimers = makeBindStates(stSym)
        bodyStmts.add quote do:
          let `stSym` = `statesSet`
          let `evSym` = `timerEv`
          `stateCheck`
          `bindTimers`

  if not onStepBody.isNil:
    let checked = onStepBody.copyNimTree
    let wrapped = wrapLiveCtx(onStepBody)
    bodyStmts.add gcsafeCheck(
      quote do:
        proc(`onStepEvName`: `eventType`, `onStepFiredName`: `firedType`) {.gcsafe, raises: [].} =
          `checked`,
      "`onStep`",
      machineName,
      onStepBody,
    )
    bodyStmts.add quote do:
      `d`.onStep = proc(
          `onStepEvName`: `eventType`, `onStepFiredName`: `firedType`
      ) {.gcsafe, raises: [].} =
        `wrapped`

  if not onDropBody.isNil:
    let checked = onDropBody.copyNimTree
    let wrapped = wrapLiveCtx(onDropBody)
    bodyStmts.add gcsafeCheck(
      quote do:
        proc(`onDropName`: `eventType`) {.gcsafe, raises: [].} =
          `checked`,
      "`onDrop`",
      machineName,
      onDropBody,
    )
    bodyStmts.add quote do:
      `d`.onDrop = proc(`onDropName`: `eventType`) {.gcsafe, raises: [].} =
        `wrapped`

  if not onStopBody.isNil:
    let checked = onStopBody.copyNimTree
    let wrapped = wrapLiveCtx(onStopBody)
    if onStopStName.isNil:
      bodyStmts.add gcsafeCheck(
        quote do:
          proc() {.gcsafe, raises: [].} =
            `checked`,
        "`onStop`",
        machineName,
        onStopBody,
      )
      bodyStmts.add quote do:
        `d`.onStop = proc() {.gcsafe, raises: [].} =
          `wrapped`
    else:
      bodyStmts.add gcsafeCheck(
        quote do:
          proc(`onStopStName`: `stateType`) {.gcsafe, raises: [].} =
            `checked`,
        "`onStop`",
        machineName,
        onStopBody,
      )
      bodyStmts.add quote do:
        `d`.onStopState = proc(`onStopStName`: `stateType`) {.gcsafe, raises: [].} =
          `wrapped`

  if not onResumeBody.isNil:
    let checked = onResumeBody.copyNimTree
    let wrapped = wrapLiveCtx(onResumeBody)
    if onResumeStName.isNil:
      bodyStmts.add gcsafeCheck(
        quote do:
          proc() {.gcsafe, raises: [].} =
            `checked`,
        "`onResume`",
        machineName,
        onResumeBody,
      )
      bodyStmts.add quote do:
        `d`.onResume = proc() {.gcsafe, raises: [].} =
          `wrapped`
    else:
      bodyStmts.add gcsafeCheck(
        quote do:
          proc(`onResumeStName`: `stateType`) {.gcsafe, raises: [].} =
            `checked`,
        "`onResume`",
        machineName,
        onResumeBody,
      )
      bodyStmts.add quote do:
        `d`.onResumeState = proc(`onResumeStName`: `stateType`) {.gcsafe, raises: [].} =
          `wrapped`

  if not onAbortBody.isNil:
    let checked = onAbortBody.copyNimTree
    let wrapped = wrapLiveCtx(onAbortBody)
    bodyStmts.add gcsafeCheck(
      quote do:
        proc(`onAbortName`: `stateType`) {.gcsafe, raises: [].} =
          `checked`,
      "`onAbort`",
      machineName,
      onAbortBody,
    )
    bodyStmts.add quote do:
      `d`.onAbort = proc(`onAbortName`: `stateType`) {.gcsafe, raises: [].} =
        `wrapped`

  if not onInvalidBody.isNil:
    let checked = onInvalidBody.copyNimTree
    let wrapped = wrapLiveCtx(onInvalidBody)
    bodyStmts.add gcsafeCheck(
      quote do:
        proc(`onInvalidStName`: `stateType`, `onInvalidEvName`: `eventType`) {.gcsafe, raises: [].} =
          `checked`,
      "`onInvalidEvent`",
      machineName,
      onInvalidBody,
    )
    bodyStmts.add quote do:
      `d`.onInvalidEvent = proc(
          `onInvalidStName`: `stateType`, `onInvalidEvName`: `eventType`
      ) {.gcsafe, raises: [].} =
        `wrapped`

  let baseCap = constructor[3 ..^ 1]
  let driverAlias = ident(baseCap & "Driver")
  let driverAliasPub = postfix(ident(baseCap & "Driver"), "*")
  let firedAlias = ident(baseCap & "Fired")
  let firedAliasPub = postfix(ident(baseCap & "Fired"), "*")
  result.add quote do:
    when not declaredInScope(`driverAlias`):
      type `driverAliasPub` = `driverRetType`
    when not declaredInScope(`firedAlias`):
      type `firedAliasPub` = `firedType`

  let ctorIdent = ident(constructor)
  let sharedType = nnkBracketExpr.newTree(
    bindSym"FsmSharedMachine", stateType, triggerType, guardType, effectType
  )
  let machType = nnkBracketExpr.newTree(
    bindSym"FsmMachine", stateType, triggerType, guardType, effectType
  )
  let handoffParam = ident"handoff"

  let initProc = genSym(nskProc, "init" & constructor)
  if isType:
    let ctor1 = postfix(ident(constructor), "*")
    let ctor2 = postfix(ident(constructor), "*")
    result.add quote do:
      proc `initProc`(
          `d`: `driverRetType`,
          `initMParam`: `sharedType`,
          `ctxName`: `ctxType`,
      ) =
        `bodyStmts`

      proc `ctor1`(
          `mParam`: `sharedType`,
          `ctxName`: `ctxType`,
          `schedParam`: `schedulerSym` = nil,
          `handoffParam`: `handoffSym` = `handoffVal`,
      ): `driverRetType` =
        let `d` = `newDriverSym`(`mParam`, `ctxName`, `eventType`, `schedParam`, `handoffParam`)
        `initProc`(`d`, `mParam`, `ctxName`)
        return `d`

      proc `ctor2`(
          `mValParam`: `machType`,
          `ctxName`: `ctxType`,
          `schedParam`: `schedulerSym` = nil,
          `handoffParam`: `handoffSym` = `handoffVal`,
      ): `driverRetType` =
        return `ctorIdent`(`newSharedSym`(`mValParam`), `ctxName`, `schedParam`, `handoffParam`)
  elif isVarMachine:
    let ctor = postfix(ident(constructor), "*")
    let varShared = genSym(nskLet, "varShared")
    result.add quote do:
      proc `initProc`(
          `d`: `driverRetType`,
          `initMParam`: `sharedType`,
          `ctxName`: `ctxType`,
      ) =
        `bodyStmts`

      proc `ctor`(
          `ctxName`: `ctxType`,
          `schedParam`: `schedulerSym` = nil,
          `handoffParam`: `handoffSym` = `handoffVal`,
      ): `driverRetType` =
        let `varShared` = `newSharedSym`(`machine`)
        let `d` = `newDriverSym`(`varShared`, `ctxName`, `eventType`, `schedParam`, `handoffParam`)
        `initProc`(`d`, `varShared`, `ctxName`)
        return `d`
  else:
    let ctor = postfix(ident(constructor), "*")
    # Single module-level atomically refcounted FsmSharedMachine: GC-safe,
    # thread-safe, zero per-thread leak, and zero table copy per driver.
    result.add quote do:
      let `sharedSym`: `sharedType` = `newSharedSym`(`machine`)

      proc `initProc`(`d`: `driverRetType`, `ctxName`: `ctxType`) =
        `bodyStmts`

      proc `ctor`(
          `ctxName`: `ctxType`,
          `schedParam`: `schedulerSym` = nil,
          `handoffParam`: `handoffSym` = `handoffVal`,
      ): `driverRetType` =
        let `d` = `newDriverSym`(`sharedSym`, `ctxName`, `eventType`, `schedParam`, `handoffParam`)
        `initProc`(`d`, `ctxName`)
        return `d`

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
  ## Supports 1-argument `onStop st:` / `onResume st:` (using `onStopState` /
  ## `onResumeState`, cycle-free under `--mm:arc`) alongside 0-argument
  ## `onStop:` / `onResume:`. For `const` and module-level `let` machines, the
  ## generated constructor is `{.gcsafe.}` and shares one atomically refcounted
  ## `FsmSharedMachine` across all drivers and threads. Driving a mutable `var`
  ## machine reads the current `var` on each construction (inherently non-gcsafe).
  if head.kind notin {nnkCall, nnkObjConstr} or head.len notin {2, 3} or
      head[1].kind != nnkExprColonExpr or head[1][0].kind != nnkIdent or
      (head.len == 3 and (head[2].kind != nnkExprColonExpr or head[2][0].kind != nnkIdent)):
    error(
      "expected `drive machine(ctx: Type):` or `drive machine(ctx: Type, ev: EventType):`",
      head,
    )
  var base = head[0]
  if base.kind == nnkBracketExpr and base.len >= 1:
    base = base[0]
  if not isQualIdentNode(base):
    error("expected machine name (e.g. `send`, `mymodule.send`, or `MyMachine[S]`)", head[0])
  let name = if base.kind == nnkDotExpr: base[1] else: base
  let machineName = $name
  let ctorName = "new" & machineName[0].toUpperAscii & machineName[1 .. ^1]
  newCall(
    bindSym"driveFor",
    head[0],
    head[1],
    (if head.len == 3: head[2] else: newEmptyNode()),
    newLit(ctorName),
    body,
  )
