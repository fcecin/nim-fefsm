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

import std/[deques, macros, sequtils, strutils]
import chronos
import ./[fsm_core, fsm_implementation]
import ./private/[hookgen, hooks, parts]

export chronos, fsm_implementation

type
  Job = proc() {.gcsafe, raises: [].}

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

  FsmScheduler* = ref object
    ## Runs driver steps in serialized FIFO cascades.
    ## Startup transitions (`starts`) and their cascading effects (`internal`)
    ## drain before `start(event)` / batched cascade posts (`startEvents`),
    ## which in turn settle before visits open (`settle`) and subsequent
    ## external events (`external`).
    starts: Deque[tuple[job: Job, fresh: bool]]
    internal: Deque[Job]
    startEvents: Deque[tuple[job: Job, fresh: bool]]
    settle: Deque[tuple[job: Job, reentrant: bool]]
    external: Deque[Job]
    busy: bool
    inStart: bool
    inSettle: bool
    held: int
    steps: int
    abortGen: uint64
    limit*: int

  StopRequest[S] = object
    state: S
    grace: Duration
    done: Future[void].Raising([CancelledError])

  FsmLiveBox*[C] = ref object
    ## Shared heap cell holding a driver's live context so value-context hooks
    ## observe live state updates without owning a cycle back to `FsmDriver` or
    ## using raw pointers.
    value*: C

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
    onResume*: proc() {.gcsafe, raises: [].}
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

proc new*(T: type FsmScheduler, limit = FsmMaxCascadeSteps): FsmScheduler =
  ## Creates a scheduler. Cascades exceeding `limit` counted steps raise
  ## `AssertionDefect` as a livelock. `limit` must be positive.
  if limit <= 0:
    raiseAssert "FsmScheduler limit must be positive, got " & $limit
  FsmScheduler(limit: limit)

proc drain(s: FsmScheduler) =
  if s.busy or s.held > 0:
    return
  let jobLimit =
    if s.limit <= 0:
      64
    elif s.limit > int.high div 4:
      int.high
    else:
      max(s.limit * 4, 64)
  s.busy = true
  var totalJobs = 0
  try:
    while true:
      if s.starts.len > 0:
        let entry = s.starts.popFirst()
        if entry.fresh:
          totalJobs = 0
        else:
          inc totalJobs
          if totalJobs > jobLimit:
            raiseAssert "cascade exceeded " & $jobLimit & " queued jobs (livelock)"
        s.inStart = true
        try:
          entry.job()
        finally:
          s.inStart = false
      elif s.internal.len > 0:
        inc totalJobs
        if totalJobs > jobLimit:
          raiseAssert "cascade exceeded " & $jobLimit & " queued jobs (livelock)"
        let job = s.internal.popFirst()
        job()
      elif s.startEvents.len > 0:
        let entry = s.startEvents.popFirst()
        if entry.fresh:
          s.steps = 0
          totalJobs = 0
        else:
          inc totalJobs
          if totalJobs > jobLimit:
            raiseAssert "cascade exceeded " & $jobLimit & " queued jobs (livelock)"
        entry.job()
      elif s.settle.len > 0:
        let entry = s.settle.popFirst()
        if entry.reentrant:
          inc totalJobs
          if totalJobs > jobLimit:
            raiseAssert "cascade exceeded " & $jobLimit & " queued jobs (livelock)"
        s.inSettle = true
        try:
          entry.job()
        finally:
          s.inSettle = false
      elif s.external.len > 0:
        s.steps = 0
        totalJobs = 0
        let job = s.external.popFirst()
        job()
      else:
        break
  finally:
    if s.starts.len > 0 or s.internal.len > 0 or s.startEvents.len > 0 or
        s.external.len > 0 or s.settle.len > 0:
      inc s.abortGen
    s.starts.clear()
    s.internal.clear()
    s.startEvents.clear()
    s.external.clear()
    s.settle.clear()
    s.steps = 0
    s.inSettle = false
    s.busy = false

proc postSettle(s: FsmScheduler, job: Job) {.inline.} =
  s.settle.addLast((job, s.inSettle))

proc countStep(s: FsmScheduler) =
  if s.limit <= 0:
    raiseAssert "FsmScheduler limit must be positive, got " & $s.limit
  inc s.steps
  if s.steps > s.limit:
    raiseAssert "cascade exceeded " & $s.limit & " steps (livelock)"

proc postStart(s: FsmScheduler, job: Job) =
  s.starts.addLast((job, not s.busy))
  s.drain()

proc postStartEvent(s: FsmScheduler, job: Job) =
  s.startEvents.addLast((job, not s.busy))
  s.drain()

proc postExternal(s: FsmScheduler, job: Job) =
  s.external.addLast(job)
  s.drain()

proc postInternal(s: FsmScheduler, job: Job) =
  s.internal.addLast(job)
  s.drain()

proc schedule(s: FsmScheduler, job: Job) =
  if s.held > 0:
    s.postStartEvent(job)
  elif s.busy:
    s.postInternal(job)
  else:
    s.postExternal(job)

proc hold(s: FsmScheduler) =
  inc s.held

proc release(s: FsmScheduler) =
  dec s.held
  s.drain()

template cascade*(s: FsmScheduler, body: untyped) =
  ## Batches starts and posts inside `body` into a single cascade.
  ## All new drivers started in `body` execute their start transitions before
  ## any events posted by start effects are processed, matching circuit start
  ## in `fefsm/fsm_composition`.
  ## `body` must be synchronous and must not `await` (holding the scheduler
  ## pauses all driver cascades on `s` until `body` exits).
  let held = s
  held.hold()
  try:
    body
  finally:
    held.release()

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

proc fefsmLiveCtxBox*[S, T, G, E, C, Ev](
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

proc at*[S, T, G, E, C, Ev](
    d: FsmDriver[S, T, G, E, C, Ev],
    states: set[S],
    deadline: proc(): Moment {.gcsafe, raises: [].},
    event: Ev,
) =
  ## Fires `event` at `deadline()` (evaluated when each visit opens; returning
  ## `Moment.high` skips scheduling a timer for that visit) in `states`.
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

proc flushDeferredStop[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev]) =
  if d.stopRequestedInStep:
    d.stopRequestedInStep = false
    if not (d.begun and d.machineOf.isFinal(d.state)) and not d.onStop.isNil:
      d.onStop()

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
    if d.pendingStartEvents > 0:
      dec d.pendingStartEvents
    if d.startGen != gen:
      d.drop(event)
      return
    d.handle(event, own = false)

proc post*[S, T, G, E, C, Ev](d: FsmDriver[S, T, G, E, C, Ev], event: Ev) =
  ## Delivers `event` to the driver (within the active cascade if one is running).
  if d.pendingStartEvents > 0 and not d.active and
      d.scheduler.startEvents.len > 0 and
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
  if wasActive and not d.onStop.isNil:
    if d.inStep:
      d.stopRequestedInStep = true
    elif not (d.begun and d.machineOf.isFinal(d.state)):
      d.onStop()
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
  var onStepEvName, onStepFiredName, onDropName, onAbortName, onInvalidStName, onInvalidEvName: NimNode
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
      blockOnly(line)
      once(onStopBody, line)
      onStopBody = bodyOf(line)
    of "onResume":
      blockOnly(line)
      once(onResumeBody, line)
      onResumeBody = bodyOf(line)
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

  # Emit activity helper procs inside the defining module (encapsulation preserved,
  # identical ctx-only scope for both one-line and block forms).
  let actCase = nnkCaseStmt.newTree(stateParam)
  for (name, code, oneLine, loc) in activities:
    let actProc = genSym(nskProc, "activity" & name)
    if oneLine:
      let checked = code.copyNimTree
      let chk = gcsafeCheck(
        quote do:
          proc(): Future[`eventType`].Raising([CancelledError]) {.gcsafe, raises: [].} =
            `checked`,
        "activity `" & name & "`",
        machineName,
        code,
      )
      result.add quote do:
        proc `actProc`(
            `ctxName`: `ctxType`
        ): Future[`eventType`].Raising([CancelledError]) {.gcsafe, raises: [].} =
          `chk`
          return `code`
    else:
      result.add quote do:
        proc `actProc`(
            `ctxName`: `ctxType`
        ): Future[`eventType`] {.async: (raises: [CancelledError]).} =
          `code`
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
      newDotExpr(bindSym"FsmHandoffMode", ident"Sequential")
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
    bodyStmts.add quote do:
      proc `actDispatch`(
          `stateParam`: `stateType`
      ): Future[`eventType`].Raising([CancelledError]) {.gcsafe, raises: [].} =
        `actBody`
      `d`.activity = `actDispatch`

  # Wire timers: if `target` is an ident matching a region of the machine, bind
  # a region timer; otherwise bind per-state timer(s).
  for (kind, targetNode, delayNode, trigNode, loc) in timerDecls:
    let trigRaw = qualified(trigNode, triggers, triggerType)
    let timerEv = eventOf(trigRaw)
    let trigQual =
      if withData: newCall(bindSym"asTimerTrigger", timerEv.copyNimTree, triggerType)
      else: trigRaw
    let trigUsesCtx = usesIdent(trigRaw, $ctxName)
    let rawStates = qualified(targetNode, states, stateType)
    let statesSet = newCall(bindSym"asTimerStates", rawStates)

    if kind == "at":
      let checked = delayNode.copyNimTree
      bodyStmts.add gcsafeCheck(
        quote do:
          proc(): Moment {.gcsafe, raises: [].} =
            `checked`,
        "deadline of `at`",
        machineName,
        delayNode,
      )

    let liveDelayBody = wrapLiveCtx(delayNode.copyNimTree)
    if targetNode.kind == nnkStrLit:
      let rNameLit = newLit(targetNode.strVal)
      let bindRegion =
        if kind == "after":
          quote do:
            `d`.afterRegion(`rNameLit`, `delayNode`, `timerEv`)
        else:
          quote do:
            `d`.atRegion(
              `rNameLit`,
              proc(): Moment {.gcsafe, raises: [].} =
                `liveDelayBody`,
              `timerEv`,
            )
      if isType:
        let mCopy = mExpr.copyNimTree
        let regionCheck = newCall(
          bindSym"checkBindingRuntime",
          newCall(bindSym"regionTimerProblem", mExpr.copyNimTree, rNameLit, trigQual.copyNimTree),
        )
        let badRegionMsg = newLit(
          "unknown region `" & targetNode.strVal & "` on `" & machineName & "`"
        )
        let refuseBadRegion = newCall(bindSym"fefsmRefuse", badRegionMsg, targetNode)
        if hasRegionMeta:
          if not declaredRegions.hasDeclaredRegion(targetNode.strVal):
            error("unknown region `" & targetNode.strVal & "` on `" & machineName & "`", targetNode)
        else:
          result.add quote do:
            when compiles(fefsmHasDeclaredRegion(`stateType`, `rNameLit`)):
              when not static(fefsmHasDeclaredRegion(`stateType`, `rNameLit`)):
                `refuseBadRegion`
        bodyStmts.add quote do:
          if `regionIndexSym`(`mCopy`, `rNameLit`) >= 0:
            `regionCheck`
            `bindRegion`
      elif isVarMachine or trigUsesCtx:
        bodyStmts.add newCall(
          bindSym"checkBindingRuntime",
          newCall(bindSym"regionTimerProblem", mExpr.copyNimTree, rNameLit, trigQual.copyNimTree),
        )
        bodyStmts.add bindRegion
      else:
        let regionCheck = newCall(
          bindSym"fefsmCheckBinding",
          newCall(bindSym"regionTimerProblem", mCheckExpr.copyNimTree, rNameLit, trigQual.copyNimTree),
          loc,
        )
        result.add regionCheck
        bodyStmts.add bindRegion
    elif (targetNode.kind == nnkIdent and not states.hasName($targetNode)) or
        (targetNode.kind == nnkDotExpr and targetNode.len == 2 and
          targetNode[1].kind == nnkIdent and not states.hasName($targetNode[1])):
      let regionIdentName =
        if targetNode.kind == nnkDotExpr: $targetNode[1] else: $targetNode
      let rNameLit = newLit(regionIdentName)
      # Dispatch at compile time (when const) or runtime (when machine type)
      # between region timer and state-set alias timer!
      let bindRegion =
        if kind == "after":
          quote do:
            `d`.afterRegion(`rNameLit`, `delayNode`, `timerEv`)
        else:
          quote do:
            `d`.atRegion(
              `rNameLit`,
              proc(): Moment {.gcsafe, raises: [].} =
                `liveDelayBody`,
              `timerEv`,
            )
      let stIter = genSym(nskForVar, "timedState")
      let bindStates =
        if kind == "after":
          quote do:
            for `stIter` in `statesSet`:
              `d`.after(`stIter`, `delayNode`, `timerEv`)
        else:
          quote do:
            `d`.at(
              `statesSet`,
              proc(): Moment {.gcsafe, raises: [].} =
                `liveDelayBody`,
              `timerEv`,
            )
      if not isType:
        let mCopy = mExpr.copyNimTree
        if isConstMachine:
          let regionCheck = newCall(
            bindSym"fefsmCheckBinding",
            newCall(bindSym"regionTimerProblem", mExpr.copyNimTree, rNameLit, trigQual.copyNimTree),
            loc,
          )
          let stateCheck = newCall(
            bindSym"fefsmCheckBinding",
            newCall(bindSym"timerProblem", mExpr.copyNimTree, statesSet.copyNimTree, trigQual.copyNimTree),
            loc,
          )
          bodyStmts.add quote do:
            when static(`regionIndexSym`(`mCopy`, `rNameLit`)) >= 0:
              `regionCheck`
              `bindRegion`
            else:
              `stateCheck`
              `bindStates`
        else:
          let regionCheck = newCall(
            bindSym"checkBindingRuntime",
            newCall(bindSym"regionTimerProblem", mExpr.copyNimTree, rNameLit, trigQual.copyNimTree),
          )
          let stateCheck = newCall(
            bindSym"checkBindingRuntime",
            newCall(bindSym"timerProblem", mExpr.copyNimTree, statesSet.copyNimTree, trigQual.copyNimTree),
          )
          bodyStmts.add quote do:
            if `regionIndexSym`(`mCopy`, `rNameLit`) >= 0:
              `regionCheck`
              `bindRegion`
            else:
              when compiles(`statesSet` * `statesSym`(`mCopy`)):
                `stateCheck`
                `bindStates`
              else:
                raiseAssert "unknown region `" & `rNameLit` & "`"
      else:
        let mCopy = mExpr.copyNimTree
        let regionCheck = newCall(
          bindSym"checkBindingRuntime",
          newCall(bindSym"regionTimerProblem", mExpr.copyNimTree, rNameLit, trigQual.copyNimTree),
        )
        let activeSym = genSym(nskLet, "activeStates")
        let activeStateCheck = newCall(
          bindSym"checkBindingRuntime",
          newCall(bindSym"timerProblem", mCopy.copyNimTree, activeSym, trigQual.copyNimTree),
        )
        let bindActive =
          if kind == "after":
            quote do:
              for `stIter` in `activeSym`:
                `d`.after(`stIter`, `delayNode`, `timerEv`)
          else:
            quote do:
              `d`.at(
                `activeSym`,
                proc(): Moment {.gcsafe, raises: [].} =
                  `liveDelayBody`,
                `timerEv`,
              )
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
                `regionCheck`
                `bindRegion`
          else:
            bodyStmts.add quote do:
              if `regionIndexSym`(`mCopy`, `rNameLit`) >= 0:
                `regionCheck`
                `bindRegion`
              else:
                when compiles(`statesSet` * `statesSym`(`mCopy`)):
                  let `activeSym` = `statesSet` * `statesSym`(`mCopy`)
                  if `activeSym` != {}:
                    `activeStateCheck`
                    `bindActive`
                else:
                  `refuseBadTarget`
        else:
          bodyStmts.add quote do:
            if `regionIndexSym`(`mCopy`, `rNameLit`) >= 0:
              `regionCheck`
              `bindRegion`
            else:
              when compiles(`statesSet` * `statesSym`(`mCopy`)):
                let `activeSym` = `statesSet` * `statesSym`(`mCopy`)
                if `activeSym` != {}:
                  `activeStateCheck`
                  `bindActive`
              elif compiles(fefsmHasDeclaredRegion(`stateType`, `rNameLit`)):
                when not static(fefsmHasDeclaredRegion(`stateType`, `rNameLit`)):
                  `refuseBadTarget`
              else:
                `refuseBadManual`
    else:
      let stIter = genSym(nskForVar, "timedState")
      if isType:
        let activeSym = genSym(nskLet, "activeStates")
        let mCopy = mExpr.copyNimTree
        let stateCheck = newCall(
          bindSym"checkBindingRuntime",
          newCall(bindSym"timerProblem", mCopy.copyNimTree, activeSym, trigQual.copyNimTree),
        )
        let bindTimers =
          if kind == "after":
            quote do:
              for `stIter` in `activeSym`:
                `d`.after(`stIter`, `delayNode`, `timerEv`)
          else:
            quote do:
              `d`.at(
                `activeSym`,
                proc(): Moment {.gcsafe, raises: [].} =
                  `liveDelayBody`,
                `timerEv`,
              )
        bodyStmts.add quote do:
          let `activeSym` = `statesSet` * `statesSym`(`mCopy`)
          if `activeSym` != {}:
            `stateCheck`
            `bindTimers`
      elif isVarMachine or trigUsesCtx:
        bodyStmts.add newCall(
          bindSym"checkBindingRuntime",
          newCall(bindSym"timerProblem", mExpr.copyNimTree, statesSet.copyNimTree, trigQual.copyNimTree),
        )
        if kind == "after":
          bodyStmts.add quote do:
            for `stIter` in `statesSet`:
              `d`.after(`stIter`, `delayNode`, `timerEv`)
        else:
          bodyStmts.add quote do:
            `d`.at(
              `statesSet`,
              proc(): Moment {.gcsafe, raises: [].} =
                `liveDelayBody`,
              `timerEv`,
            )
      else:
        let stateCheck = newCall(
          bindSym"fefsmCheckBinding",
          newCall(bindSym"timerProblem", mCheckExpr.copyNimTree, statesSet.copyNimTree, trigQual.copyNimTree),
          loc,
        )
        result.add stateCheck
        if kind == "after":
          bodyStmts.add quote do:
            for `stIter` in `statesSet`:
              `d`.after(`stIter`, `delayNode`, `timerEv`)
        else:
          bodyStmts.add quote do:
            `d`.at(
              `statesSet`,
              proc(): Moment {.gcsafe, raises: [].} =
                `liveDelayBody`,
              `timerEv`,
            )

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

  if not onResumeBody.isNil:
    let checked = onResumeBody.copyNimTree
    let wrapped = wrapLiveCtx(onResumeBody)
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
          `schedParam`: FsmScheduler = nil,
          `handoffParam`: FsmHandoffMode = `handoffVal`,
      ): `driverRetType` =
        let `d` = newFsmDriver(`mParam`, `ctxName`, `eventType`, `schedParam`, `handoffParam`)
        `initProc`(`d`, `mParam`, `ctxName`)
        return `d`

      proc `ctor2`(
          `mValParam`: `machType`,
          `ctxName`: `ctxType`,
          `schedParam`: FsmScheduler = nil,
          `handoffParam`: FsmHandoffMode = `handoffVal`,
      ): `driverRetType` =
        return `ctorIdent`(newFsmSharedMachine(`mValParam`), `ctxName`, `schedParam`, `handoffParam`)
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
          `schedParam`: FsmScheduler = nil,
          `handoffParam`: FsmHandoffMode = `handoffVal`,
      ): `driverRetType` =
        let `varShared` = newFsmSharedMachine(`machine`)
        let `d` = newFsmDriver(`varShared`, `ctxName`, `eventType`, `schedParam`, `handoffParam`)
        `initProc`(`d`, `varShared`, `ctxName`)
        return `d`
  else:
    let ctor = postfix(ident(constructor), "*")
    # Single module-level atomically refcounted FsmSharedMachine: GC-safe,
    # thread-safe, zero per-thread leak, and zero table copy per driver.
    result.add quote do:
      let `sharedSym`: `sharedType` = newFsmSharedMachine(`machine`)

      proc `initProc`(`d`: `driverRetType`, `ctxName`: `ctxType`) =
        `bodyStmts`

      proc `ctor`(
          `ctxName`: `ctxType`,
          `schedParam`: FsmScheduler = nil,
          `handoffParam`: FsmHandoffMode = `handoffVal`,
      ): `driverRetType` =
        let `d` = newFsmDriver(`sharedSym`, `ctxName`, `eventType`, `schedParam`, `handoffParam`)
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
  ## execution, generating `gcsafe` hooks and an exported `proc newName*(...)`
  ## driver constructor:
  ##
  ## * `drive send(t: Task):` → `proc newSend*(t: Task, scheduler = nil, handoff = ...)`
  ## * `drive poll(s: Search, r: Reply):` → payload event type `Reply`
  ## * `drive FetchMachine(job: Job):` → `proc newFetchMachine*(m, job, ...)`
  ##
  ## For `const` and module-level `let` machines, the generated constructor is
  ## `{.gcsafe.}` and shares one atomically refcounted `FsmSharedMachine` across
  ## all drivers and threads. Driving a mutable `var` machine reads the current
  ## `var` on each construction (inherently non-gcsafe).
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
