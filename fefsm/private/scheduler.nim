## The FIFO cascade scheduler of `fefsm/fsm_driver`, which exports the names that
## a user needs: `FsmScheduler`, `new`, `cascade`, `limit`, `livelocks` and the
## report of a livelock. The rest is for the driver. It needs no `chronos`.
##
## Invariants:
## * One `drain` runs at a time (`busy`), and it runs one job at a time. A job
##   that posts another job adds it to a queue of the running `drain`.
## * `drain` always takes the next job from the first queue that is not empty:
##   `starts`, `internal`, `startEvents`, `settle`, `external`. So an event
##   from outside begins only when the cascade before it is over.
## * `countStep` counts steps where a transition can take the trigger, even
##   when its guards reject it. The job bound also stops loops with no such step.
## * A job raises nothing but a defect. A defect ends the cascade: `drain`
##   drops each queued job with no callback.
## * `lostStartGen` counts up when queued starts are lost: a defect in a cascade,
##   a defect leaving a `cascade` closure, or a livelock that drops queued starts.
##   A driver keeps a `StartStamp` to see that its start is lost. `abortGen`
##   counts each interrupted cascade, including livelocks.
## * `cascade` takes a `proc() {.gcsafe, raises: [].}` closure, so recoverable
##   exceptions, `break`/`continue`, `?` early returns, and `await` are rejected
##   at compile time. Only a `Defect` can unwind out of `batch`. `cancelHold` then
##   drops the batch with no callback, but inside a running job it keeps the batch.
## * A cascade over a bound raises nothing. `failure` marks it, the driver refuses
##   the step, and `drain` hands the refused job and each queued event to its
##   `onDrop`, drops any queued starts (`loseStarts`), pauses every running driver
##   that stepped in the failed cascade (via `onPause`, leaving no driver running
##   from a half-executed joint state), and calls `onLivelock`.
## * `droppedJobs` counts the queued events of the cascade that failed: `drain`
##   takes all queued jobs before the first drop callback runs, so anything a drop
##   callback posts is not counted.
## * A second livelock triggered inside `onPause` or `onLivelock` raises
##   `AssertionDefect` instead of recursing unboundedly.
## * `limit` is positive in each scheduler that `new` makes. An object
##   construction leaves it at zero, and `drain` and `countStep` refuse that
##   before they run a job or a step.

{.push raises: [].}

import std/deques
import ../fsm_core

type
  FsmSchedulerJob* = proc() {.gcsafe, raises: [].}

  FsmLivelockKind* {.pure.} = enum
    ## The bound that a cascade went over.
    Steps ## The counted steps, bounded by `limit`.
    Jobs ## The queued jobs, for a loop that takes no counted step.

  FsmLivelock* = object
    ## The report of a cascade that a scheduler ended.
    kind*: FsmLivelockKind
    limit*: int ## The bound.
    count*: int ## The count that went over it.
    droppedJobs*: int
      ## The queued events that the scheduler dropped, with the refused one.
    refused*: string
      ## The refused step as `State -- Trigger`, or `""` for `Jobs`.

  StartStamp* = object
    ## When a start was queued. `isStartLost` tells if it was lost since then.
    gen: uint64

  SteppedHook* = object
    ## Hooks for a driver that stepped in the active cascade, so all stepped
    ## drivers pause before any user hook runs and deferred flags clear on unwind.
    pauseState*: FsmSchedulerJob
    fireHook*: FsmSchedulerJob
    clearHook*: FsmSchedulerJob

  QueuedJob = object
    run: FsmSchedulerJob
    onDrop: FsmSchedulerJob ## Called instead of `run` when a livelock drops the job.
    fresh: bool ## The job begins a cascade, so the count of jobs begins again.

  FsmScheduler* = ref object
    ## Runs driver steps in serialized FIFO cascades.
    ## Startup transitions (`starts`) and their cascading effects (`internal`)
    ## drain before `start(event)` / batched cascade posts (`startEvents`),
    ## which in turn settle before visits open (`settle`) and subsequent
    ## external events (`external`).
    starts, internal, startEvents, settle, external: Deque[QueuedJob]
    stepped: seq[SteppedHook]
    busy: bool
    inStart: bool
    inSettle: bool
    inLivelockHook: bool
    held: int
    steps: int
    jobGen: uint64
    cascadeGen: uint64
    abortGen: uint64
    lostStartGen: uint64
    limit: int
    incidents: int
    failure: FsmLivelock
    onLivelock*: proc(info: FsmLivelock) {.gcsafe, raises: [].}
      ## Called when a cascade exceeds a bound, for a log line, metric, or recovery
      ## decision. Can be nil.
      ##
      ## A livelock raises nothing. The refused step does not run, queued events are
      ## dropped through `onDrop`, queued starts are taken back, and every running
      ## driver that stepped in the failed cascade is paused (`onPause` runs and no
      ## visit or activity re-opens). Then `onLivelock` runs with the scheduler
      ## clean; the owner decides whether to `resume` or `close` each driver.
      ## `restore` takes a fresh driver only, so it raises for a paused one.
      ##
      ## A second livelock inside `onPause` or `onLivelock` raises `AssertionDefect`.

const
  jobsPerStep = 4
    ## The bound of the jobs of a cascade is this many times `limit`.
  minJobLimit = 64 ## The least bound of the jobs, for a small `limit`.

func checkLimit(limit: int) =
  if limit <= 0:
    raiseAssert "FsmScheduler limit must be positive, got " & $limit

func limit*(s: FsmScheduler): int {.inline.} =
  ## The most counted steps of one cascade. A step counts when a transition can
  ## take the trigger. A fan-out across many drivers shares this budget; size
  ## `limit` above the largest step count one event can trigger across all drivers
  ## on `s`.
  s.limit

proc `limit=`*(s: FsmScheduler, value: int) =
  ## Sets `limit`, and raises `AssertionDefect` when `value` is not positive. The
  ## scheduler then keeps the limit that it has. A running cascade has the new
  ## bound at once for its steps, and the next one for its jobs.
  checkLimit(value)
  s.limit = value

func livelocks*(s: FsmScheduler): int {.inline.} =
  ## Counts the cascades that went over a bound.
  s.incidents

func discarding*(s: FsmScheduler): bool {.inline.} =
  ## True while the scheduler drops the jobs of a cascade that went over a bound.
  s.failure.count != 0

proc newFsmScheduler*(limit = FsmMaxCascadeSteps): FsmScheduler =
  ## Creates a scheduler. `limit` must be positive.
  checkLimit(limit)
  FsmScheduler(limit: limit)

proc new*(T: type FsmScheduler, limit = FsmMaxCascadeSteps): FsmScheduler =
  ## Creates a scheduler. A cascade with more than `limit` counted steps is a
  ## livelock: the scheduler ends it, pauses the stepped drivers, counts it in
  ## `livelocks`, and calls `onLivelock`. `limit` must be positive.
  newFsmScheduler(limit)

func inStart*(s: FsmScheduler): bool {.inline.} =
  ## True while the start transition or the resume hooks of a driver run.
  s.inStart

func jobGen*(s: FsmScheduler): uint64 {.inline.} =
  ## Monotonic counter incremented before each job runs; equal values mean the
  ## same active job.
  s.jobGen

func isInJob*(s: FsmScheduler, gen: uint64): bool {.inline.} =
  ## True while the job with the counter `gen` runs (see `jobGen`).
  s.busy and s.jobGen == gen

func batchesInJob*(s: FsmScheduler): bool {.inline.} =
  ## True in a `cascade` closure that a hook of the running job calls.
  s.busy and s.held > 0

func cascadeGen*(s: FsmScheduler): uint64 {.inline.} =
  ## Monotonic generation of the active cascade, used by drivers to deduplicate
  ## per-cascade registration (`registerStepped`). Never zero (the unregistered
  ## sentinel on a fresh driver), even on a plain `FsmScheduler()`.
  s.cascadeGen + 1

func abortGen*(s: FsmScheduler): uint64 {.inline.} =
  ## Counts drains interrupted by a defect or livelock, even on the last job.
  s.abortGen

func lostStartGen*(s: FsmScheduler): uint64 {.inline.} =
  ## Counts the times that queued starts were lost.
  s.lostStartGen

func startStamp*(s: FsmScheduler): StartStamp =
  ## The stamp for a start that is queued now.
  StartStamp(gen: s.lostStartGen)

func isStartLost*(s: FsmScheduler, stamp: StartStamp): bool =
  ## True when the start that was queued at the time of `stamp` never runs.
  stamp.gen != s.lostStartGen

proc loseStarts(s: FsmScheduler) =
  inc s.lostStartGen

func hasStartEvents*(s: FsmScheduler): bool {.inline.} =
  s.startEvents.len > 0

proc registerStepped*(s: FsmScheduler, hook: SteppedHook) =
  ## Records a driver that stepped in the active cascade so a livelock pauses it.
  s.stepped.add(hook)

proc endCascade(s: FsmScheduler, kind: FsmLivelockKind, limit, count: int) =
  ## Marks the running cascade for `drain` to end. Raises when a second livelock
  ## occurs while handling an earlier livelock.
  inc s.incidents
  if s.inLivelockHook:
    let unit = if kind == FsmLivelockKind.Steps: "steps" else: "queued jobs"
    raiseAssert "cascade exceeded " & $limit & " " & unit &
      " (livelock) while handling another livelock"
  s.failure = FsmLivelock(kind: kind, limit: limit, count: count)

proc countStep*(s: FsmScheduler): bool =
  ## Counts a step that fires a transition or evaluates guards. False when the
  ## step is over the bound: the caller returns before it changes anything, and
  ## the running `drain` drops its job.
  checkLimit(s.limit)
  inc s.steps
  if s.steps <= s.limit:
    return true
  s.endCascade(FsmLivelockKind.Steps, s.limit, s.steps)
  false

proc nameRefused*(s: FsmScheduler, step: string) =
  ## Records `State -- Trigger` for the refused step in the active livelock report.
  s.failure.refused = step

func pending(s: FsmScheduler): int =
  s.starts.len + s.internal.len + s.startEvents.len + s.settle.len + s.external.len

proc takeAll(list: var seq[QueuedJob], queue: var Deque[QueuedJob]) =
  ## Moves the jobs of `queue` to the end of `list`.
  while queue.len > 0:
    list.add(queue.popFirst())

type FailedCascade = object
  ## What stays of a cascade that went over a bound.
  report: FsmLivelock
  stepped: seq[SteppedHook]

proc discardCascade(s: FsmScheduler, refused: QueuedJob): FailedCascade =
  ## Drops the refused job and each queued event, marks queued starts lost, and
  ## collects the stepped drivers to pause once the scheduler exits `busy`.
  var dropped: seq[QueuedJob]
  let unbegun = s.failure.kind == FsmLivelockKind.Jobs
  let hadStarts = s.starts.len > 0 or (unbegun and s.inStart)
  if not (unbegun and (s.inStart or s.inSettle)):
    dropped.add(refused)
  s.inStart = false
  s.inSettle = false
  if hadStarts:
    s.loseStarts()
  s.starts.clear()
  s.settle.clear()
  dropped.takeAll(s.internal)
  dropped.takeAll(s.startEvents)
  dropped.takeAll(s.external)
  result.report = s.failure
  result.report.droppedJobs = dropped.len
  result.stepped = move(s.stepped)
  for job in dropped:
    if not job.onDrop.isNil:
      job.onDrop()

proc clearQueues(s: FsmScheduler) =
  s.starts.clear()
  s.internal.clear()
  s.startEvents.clear()
  s.settle.clear()
  s.external.clear()
  s.stepped.setLen(0)

proc runJobs(s: FsmScheduler, failed: var FailedCascade): bool =
  ## Runs the queued jobs until each queue is empty. False when a cascade went
  ## over a bound: `failed` then holds the report and stepped drivers to pause.
  s.busy = true
  var jobLimit = 0
  var totalJobs = 0
  var finished = false
  var startsLost = true
  var entry: QueuedJob
  try:
    checkLimit(s.limit)
    jobLimit =
      if s.limit > int.high div jobsPerStep: int.high
      else: max(s.limit * jobsPerStep, minJobLimit)
    while not s.discarding:
      if s.starts.len > 0:
        entry = s.starts.popFirst()
        s.inStart = true
      elif s.internal.len > 0:
        entry = s.internal.popFirst()
      elif s.startEvents.len > 0:
        entry = s.startEvents.popFirst()
        if entry.fresh:
          s.steps = 0
      elif s.settle.len > 0:
        entry = s.settle.popFirst()
        s.inSettle = true
      elif s.external.len > 0:
        entry = s.external.popFirst()
        s.steps = 0
        inc s.cascadeGen
        s.stepped.setLen(0)
      else:
        finished = true
        startsLost = false
        break
      if not entry.fresh:
        inc totalJobs
        if totalJobs > jobLimit:
          s.endCascade(FsmLivelockKind.Jobs, jobLimit, totalJobs)
          break
      elif not s.inSettle:
        totalJobs = 0
      inc s.jobGen
      entry.run()
      s.inStart = false
      s.inSettle = false
    if s.discarding:
      failed = s.discardCascade(entry)
      startsLost = false
  finally:
    if not finished:
      inc s.abortGen
    if startsLost:
      s.loseStarts()
    s.clearQueues()
    s.failure = default(FsmLivelock)
    s.steps = 0
    inc s.cascadeGen
    s.inStart = false
    s.inSettle = false
    s.busy = false
  finished

proc heldCallback*[P: proc](callback: P): P {.inline.} =
  ## A reference to `callback` for the time of a call. The code of a callback can
  ## clear the field that holds it, as a `close` does. Without this reference the
  ## closure would be freed while it runs. A `let` of the field does not hold the
  ## closure, because the compiler can make the `let` a cursor.
  callback

proc finishLivelock(s: FsmScheduler, failed: var FailedCascade) =
  ## Pauses every running driver that stepped in the failed cascade (transitioning
  ## all of them to `Paused` before running any user `onPause` hook), then reports
  ## the livelock to `onLivelock`.
  s.inLivelockHook = true
  var hooksDone = false
  try:
    for hook in failed.stepped:
      hook.pauseState()
    for hook in failed.stepped:
      hook.fireHook()
    hooksDone = true
    if not s.onLivelock.isNil:
      heldCallback(s.onLivelock)(failed.report)
  finally:
    if not hooksDone:
      for hook in failed.stepped:
        if not hook.clearHook.isNil:
          hook.clearHook()
    s.inLivelockHook = false

proc drain*(s: FsmScheduler) =
  ## Runs the queued jobs until each queue is empty. Does nothing in a job,
  ## because the `drain` that runs the job takes the new jobs too, and nothing
  ## in a `cascade` closure, whose end drains.
  if s.busy or s.held > 0 or s.pending == 0:
    return
  # The caller can be in an exception handler. Before Nim 2.2.6, a job that starts an
  # asynchronous proc clears the current exception, and then the end of the handler
  # crashes. So the exception comes back here.
  let current = getCurrentException()
  var failed: FailedCascade
  if not s.runJobs(failed):
    s.finishLivelock(failed)
  setCurrentException(current)

proc postSettle*(s: FsmScheduler, job: FsmSchedulerJob) {.inline.} =
  ## Queues `job` for the end of the cascade. It does not drain: a job posts it,
  ## and the `drain` that runs the job takes it. Another caller calls `drain`.
  ## A settle job that posts a settle job is counted, since the two can
  ## alternate for ever.
  s.settle.addLast(QueuedJob(run: job, fresh: not s.inSettle))

proc postStart*(s: FsmScheduler, job: FsmSchedulerJob) =
  ## Queues the start of a driver, which comes before each other job.
  s.starts.addLast(QueuedJob(run: job, fresh: not s.busy))
  s.drain()

proc postStartEvent*(s: FsmScheduler, job: FsmSchedulerJob, onDrop: FsmSchedulerJob = nil) =
  ## Queues an event that waits for the starts and for what they cause.
  s.startEvents.addLast(QueuedJob(run: job, onDrop: onDrop, fresh: not s.busy))
  s.drain()

proc postExternal*(s: FsmScheduler, job: FsmSchedulerJob, onDrop: FsmSchedulerJob = nil) =
  ## Queues an event from outside, such as the end of a timer. It begins a
  ## cascade of its own.
  s.external.addLast(QueuedJob(run: job, onDrop: onDrop, fresh: true))
  s.drain()

proc postInternal*(s: FsmScheduler, job: FsmSchedulerJob, onDrop: FsmSchedulerJob = nil) =
  ## Queues an event that belongs to the running cascade.
  s.internal.addLast(QueuedJob(run: job, onDrop: onDrop))
  s.drain()

proc schedule*(s: FsmScheduler, job: FsmSchedulerJob, onDrop: FsmSchedulerJob = nil) =
  ## Queues an event by where the caller is: in a `cascade` batch, in a job, or
  ## outside.
  if s.held > 0:
    s.postStartEvent(job, onDrop)
  elif s.busy:
    s.postInternal(job, onDrop)
  else:
    s.postExternal(job, onDrop)

proc hold*(s: FsmScheduler) =
  ## Keeps `drain` from running until the matching `release` or `cancelHold`.
  ## Holds nest.
  doAssert not s.isNil, "scheduler must not be nil"
  inc s.held

proc release*(s: FsmScheduler) =
  ## Ends a hold. The outermost one drains.
  dec s.held
  s.drain()

proc cancelHold*(s: FsmScheduler) =
  ## Ends a hold that a defect leaves. The outermost one drops each queued job
  ## with no callback. An inner one drops nothing: its jobs belong to the batch
  ## of the outermost one. Inside a running job (`busy`), it drops nothing too
  ## because the queues hold other jobs of the active cascade; `drain` clears
  ## all queues if the defect leaves the job uncaught.
  dec s.held
  if s.held == 0 and not s.busy and s.pending > 0:
    inc s.abortGen
    if s.starts.len > 0:
      s.loseStarts()
    s.clearQueues()

proc cascade*(s: FsmScheduler, batch: proc() {.gcsafe, raises: [].}) =
  ## Batches starts and posts inside `batch` into a single FIFO cascade:
  ##
  ## ```nim
  ## sched.cascade do ():
  ##   a.start()
  ##   b.start()
  ## ```
  ##
  ## All new drivers started in `batch` execute their start transitions before
  ## any events posted by start effects are processed, matching circuit start
  ## in `fefsm/fsm_composition`.
  ##
  ## Because `batch` is a synchronous `raises: []` closure, recoverable
  ## exceptions, `await`, `break`/`continue`, and `?` early returns are rejected
  ## at compile time instead of partially running or silently dropping the batch.
  ## A `Defect` that leaves the outermost `cascade` drops its queued starts and
  ## events without running callbacks. In a hook that a running cascade calls, it
  ## does so only if the defect leaves the hook uncaught: such a hook that catches
  ## the defect keeps what the batch queued. `onLivelock` is no such hook.
  doAssert not batch.isNil, "cascade batch must not be nil"
  s.hold()
  var ended = false
  try:
    batch()
    ended = true
  finally:
    if not ended:
      s.cancelHold()
  s.release()
