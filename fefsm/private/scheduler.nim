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
##   an exception that leaves a `cascade` block with a start, or a recovery that
##   does not finish. A livelock keeps the queued starts, so it does not count. While
##   `onLivelock` runs, these starts are in no queue. A loss in the hook has a
##   count of its own then (`lostInReport`), and they stay safe. A driver keeps a
##   `StartStamp` to see that its start is lost. `abortGen` counts each interrupted
##   cascade, with a livelock too.
## * No job runs while an exception leaves a `cascade` block. The block drops what
##   is queued (`cancelHold`), as a defect in a job does, or it would start a part
##   of a batch, and start asynchronous code in the middle of the unwinding.
## * A `finally` cannot ask if an exception is in flight: `getCurrentException` also
##   gives one that a handler around the block handles, or one of long ago. So
##   `cascade` marks each `return`, `break` and `continue` that leaves its body
##   (`BlockExit`), and takes each way out with no mark for an exception.
## * A cascade over a bound raises nothing. `failure` marks it, the driver refuses
##   the step, and `drain` hands the refused job and each queued event to its
##   `onDrop`. The scheduler stays `busy` until it is clean again, so nothing that
##   a drop callback posts can run.
## * Starts and settle jobs carry no event, and each of them does nothing when its
##   driver does not need it any more. So a livelock drops none: `drain` runs them
##   again after the report. A driver of the failed cascade gets its start, its
##   timers and its activity back with no call of the user.
## * `droppedJobs` counts the work of the cascade that failed: `drain` takes all
##   queued jobs before the first drop callback runs, so a job that a callback
##   adds is not in the count.
## * A livelock is handled one time. A cascade that goes over a bound in
##   `onLivelock`, or in the work that runs again, raises. Else two livelocks
##   could take turns for ever, or go deeper until the stack is full.
## * `limit` is positive in each scheduler that `new` makes. An object
##   construction leaves it at zero, and `drain` and `countStep` refuse that
##   before they run a job or a step.

{.push raises: [].}

import std/[deques, macros]
import ../fsm_core
import ./nodes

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

  LivelockStage = enum
    ## What the scheduler does about a cascade that went over a bound.
    lsNone
    lsReport ## `onLivelock` runs.
    lsRecovery ## The starts and the settle jobs of the cascade run again.

  StartStamp* = object
    ## When a start was queued. `isStartLost` tells if it was lost since then.
    gen: uint64
    inReport: bool ## `onLivelock` ran at that time.

  BlockWay = enum
    ## A way out of a `cascade` block.
    bwUnknown ## No mark: an exception, or a way out that a template hides.
    bwEnd ## The block came to its end, or its `finally` ran.
    bwJump ## A `break` or a `continue`.
    bwReturn ## A `return`.

  BlockExit = object
    ## How a `cascade` block ends, as far as its marks tell.
    way: BlockWay
    handled: ref Exception ## The current exception at the mark.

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
    busy: bool
    inStart: bool
    inSettle: bool
    held: int
    steps: int
    abortGen: uint64
    lostStartGen: uint64
    lostInReport: uint64
    limit: int
    incidents: int
    failure: FsmLivelock
    stage: LivelockStage
    onLivelock*: proc(info: FsmLivelock) {.gcsafe, raises: [].}
      ## Called when a cascade goes over a bound, for a log line or a metric. It
      ## can be nil.
      ##
      ## A livelock raises nothing. The refused step does not run, and the
      ## scheduler drops each queued event: its driver counts it in `dropped` and
      ## calls `onDrop`. Then the scheduler is clean, and the hook runs. It can
      ## `pause` or `close` a driver, or post an event. After the hook the drivers
      ## recover: a queued start runs, and each running driver opens the timers and
      ## the activity of its state. An activity whose own event began the livelock
      ## halts instead when it would run again in the same state
      ## (`FsmDriverSnapshot.activityHalted`).
      ##
      ## A second livelock in the hook or in the recovery raises `AssertionDefect`.

const
  jobsPerStep = 4
    ## The bound of the jobs of a cascade is this many times `limit`.
  minJobLimit = 64 ## The least bound of the jobs, for a small `limit`.

func checkLimit(limit: int) =
  if limit <= 0:
    raiseAssert "FsmScheduler limit must be positive, got " & $limit

func limit*(s: FsmScheduler): int {.inline.} =
  ## The most counted steps of one cascade. A step counts when a transition can
  ## take the trigger. The queued jobs have a bound too, which follows from it.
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
  ## livelock: the scheduler ends it, counts it in `livelocks` and calls
  ## `onLivelock`. `limit` must be positive.
  newFsmScheduler(limit)

func inStart*(s: FsmScheduler): bool {.inline.} =
  ## True while the start transition or the resume hooks of a driver run.
  s.inStart

func abortGen*(s: FsmScheduler): uint64 {.inline.} =
  ## Counts drains interrupted by a defect or livelock, even on the last job.
  s.abortGen

func lostStartGen*(s: FsmScheduler): uint64 {.inline.} =
  ## Counts the times that the queued starts were lost, without the losses in
  ## `onLivelock`.
  s.lostStartGen

func startStamp*(s: FsmScheduler): StartStamp =
  ## The stamp for a start that is queued now.
  if s.stage == lsReport:
    StartStamp(gen: s.lostInReport, inReport: true)
  else:
    StartStamp(gen: s.lostStartGen)

func isStartLost*(s: FsmScheduler, stamp: StartStamp): bool =
  ## True when the start that was queued at the time of `stamp` never runs.
  stamp.gen != (if stamp.inReport: s.lostInReport else: s.lostStartGen)

proc loseStarts(s: FsmScheduler) =
  ## Counts a loss of the starts in the queue. The starts of a cascade that went
  ## over a bound are not in the queue while `onLivelock` runs.
  if s.stage == lsReport:
    inc s.lostInReport
  else:
    inc s.lostStartGen

func recovering*(s: FsmScheduler): bool {.inline.} =
  ## True while the starts and the settle jobs of a livelock run again.
  s.stage == lsRecovery

func hasStartEvents*(s: FsmScheduler): bool {.inline.} =
  s.startEvents.len > 0

proc endCascade(s: FsmScheduler, kind: FsmLivelockKind, limit, count: int) =
  ## Marks the running cascade for `drain` to end. Raises when the scheduler is
  ## not done with another livelock.
  inc s.incidents
  if s.stage != lsNone:
    let unit = if kind == FsmLivelockKind.Steps: "steps" else: "queued jobs"
    let place =
      if s.stage == lsReport: "in `onLivelock`"
      else: "in the recovery from another livelock"
    raiseAssert "cascade exceeded " & $limit & " " & unit & " (livelock) " & place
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

func pending(s: FsmScheduler): int =
  s.starts.len + s.internal.len + s.startEvents.len + s.settle.len + s.external.len

proc takeAll(list: var seq[QueuedJob], queue: var Deque[QueuedJob]) =
  ## Moves the jobs of `queue` to the end of `list`.
  while queue.len > 0:
    list.add(queue.popFirst())

type FailedCascade = object
  ## What stays of a cascade that went over a bound.
  report: FsmLivelock
  starts, settles: seq[QueuedJob] ## The jobs that run again.

proc discardCascade(s: FsmScheduler, refused: QueuedJob): FailedCascade =
  ## Drops the refused job and each queued event, and keeps the starts and the
  ## settle jobs. A drop callback is code of the user. It runs with no job in the
  ## queues and outside of a start or settle job, and `drain` clears what it adds,
  ## or two drop hooks that post to each other would never end.
  var dropped: seq[QueuedJob]
  # Over the bound of the jobs, the refused job did not begin. Over the bound of
  # the steps it is the event that takes one step too many.
  let unbegun = s.failure.kind == FsmLivelockKind.Jobs
  if unbegun and s.inStart:
    result.starts.add(refused)
  elif unbegun and s.inSettle:
    result.settles.add(refused)
  else:
    dropped.add(refused)
  s.inStart = false
  s.inSettle = false
  result.starts.takeAll(s.starts)
  result.settles.takeAll(s.settle)
  dropped.takeAll(s.internal)
  dropped.takeAll(s.startEvents)
  dropped.takeAll(s.external)
  result.report = s.failure
  result.report.droppedJobs = dropped.len
  for job in dropped:
    if not job.onDrop.isNil:
      job.onDrop()

proc clearQueues(s: FsmScheduler) =
  s.starts.clear()
  s.internal.clear()
  s.startEvents.clear()
  s.settle.clear()
  s.external.clear()

proc runJobs(s: FsmScheduler, failed: var FailedCascade): bool =
  ## Runs the queued jobs until each queue is empty. False when a cascade went
  ## over a bound: `failed` then holds what `recover` needs.
  s.busy = true
  var jobLimit = 0
  var totalJobs = 0
  var finished = false
  var startsLost = true # Until the loop ends, or `failed` has the queued starts.
  var entry: QueuedJob
  try:
    # Here and not before the `try`: a refused `limit` drops the queued jobs as
    # each defect does, so a later cascade does not run them.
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
      entry.run()
      s.inStart = false
      s.inSettle = false
    if s.discarding:
      failed = s.discardCascade(entry)
      startsLost = false
  finally:
    # A defect can interrupt the last job after it has left the queue.
    if not finished:
      inc s.abortGen
    if startsLost:
      s.loseStarts()
    s.clearQueues()
    s.failure = default(FsmLivelock)
    s.steps = 0
    s.inStart = false
    s.inSettle = false
    s.busy = false
  finished

proc recover(s: FsmScheduler, failed: var FailedCascade) =
  ## Reports a livelock, and then runs the starts and the settle jobs of the
  ## failed cascade again. The hook comes first, so a driver that it pauses or
  ## closes opens nothing.
  var recovered = false
  try:
    s.stage = lsReport
    let notify = s.onLivelock # The hook can clear the field that holds it.
    if not notify.isNil:
      notify(failed.report)
    s.stage = lsRecovery
    for job in failed.starts:
      s.starts.addLast(QueuedJob(run: job.run, fresh: true))
    for job in failed.settles:
      s.settle.addLast(QueuedJob(run: job.run, fresh: true))
    discard s.runJobs(failed) # A second livelock raises, so this one is over.
    recovered = true
  finally:
    if not recovered: # `onLivelock` raised, and `failed` still has the starts.
      inc s.lostStartGen
    s.stage = lsNone

proc drain*(s: FsmScheduler) =
  ## Runs the queued jobs until each queue is empty. Does nothing in a job,
  ## because the `drain` that runs the job takes the new jobs too, and nothing
  ## in a `cascade` block, whose end drains.
  if s.busy or s.held > 0 or s.pending == 0:
    return
  # The caller can be in an exception handler. Before Nim 2.2.6, a job that starts an
  # asynchronous proc clears the current exception, and then the end of the handler
  # crashes. So the exception comes back here.
  let current = getCurrentException()
  var failed: FailedCascade
  if not s.runJobs(failed):
    s.recover(failed)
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
  ## Queues an event by where the caller is: in a `cascade` block, in a job, or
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
  ## Ends a hold that an exception leaves. The outermost one drops each queued job,
  ## as a defect in a job does. It runs no job and no callback, because the
  ## exception is still in flight. An inner one drops nothing: its jobs belong to
  ## the batch of the outermost one, which can catch the exception and go on. In a
  ## job it drops nothing either: the queues belong to the cascade that runs it.
  dec s.held
  if s.held == 0 and not s.busy and s.pending > 0:
    inc s.abortGen
    if s.starts.len > 0:
      s.loseStarts()
    s.clearQueues()

proc enterBlock(s: FsmScheduler): BlockExit =
  ## Begins a `cascade` block.
  s.hold()

proc mark(exit: var BlockExit, way: BlockWay) =
  ## The next statement leaves the block by `way`. For `bwUnknown` it raises. That
  ## takes back a mark that was wrong, such as the one of a `break` in a loop that a
  ## template hides.
  exit = BlockExit(way: way, handled: getCurrentException())

func isLeaving(exit: BlockExit, current: ref Exception): bool =
  ## True when the last mark still tells how the block ends, with `current` as the
  ## current exception. A cleanup on the way out can raise, and code can go on behind
  ## a wrong mark and raise.
  case exit.way
  of bwUnknown, bwEnd:
    false
  of bwJump:
    current == exit.handled
  of bwReturn:
    # In a closure iterator, Nim 2.2.6 puts another exception here before the
    # `finally` of a `return` runs. A defect is no such one: it comes from a job of a
    # block inside of this one, which the same `return` ended.
    current == exit.handled or not (current of Defect)

proc takeMark(exit: var BlockExit): BlockWay =
  ## Takes the mark off for the time of a cleanup, which can raise.
  result = if exit.isLeaving(getCurrentException()): exit.way else: bwUnknown
  exit.way = bwUnknown

proc leaveBlock(s: FsmScheduler, exit: var BlockExit) =
  ## The `finally` of a `cascade` block: runs the batch for a marked way out, and
  ## drops it for an exception. At the end of the block it does nothing: `cascade`
  ## calls `release` behind the `finally` then. A second call does nothing either.
  ## Before Nim 2.2.6, a `break` in a handler of a closure iterator runs a `finally`
  ## two times.
  if exit.way == bwEnd:
    return
  let leaving = exit.isLeaving(getCurrentException())
  exit.way = bwEnd
  if leaving:
    s.release()
  else:
    s.cancelHold()

template markedCleanup(exit, cleanup: untyped) =
  ## A `finally` or a `defer` in a `cascade` block. The mark comes back when it ends.
  let way = scheduler.takeMark(exit)
  if true: # As in `cascade`.
    cleanup
  scheduler.mark(exit, way)

macro markExits(exit, body: untyped): untyped =
  ## `body` with a mark in `exit` before each way out of it.
  let mark = bindSym"mark"
  nodes.withExitMarks(
    body,
    ExitMarks(
      jump: newCall(mark, exit, bindSym"bwJump"),
      leave: newCall(mark, exit, bindSym"bwReturn"),
      fail: newCall(mark, exit, bindSym"bwUnknown"),
      cleanup: newCall(bindSym"markedCleanup", exit),
    ),
  )

template cascade*(s: FsmScheduler, body: untyped) =
  ## Batches starts and posts inside `body` into a single cascade.
  ## All new drivers started in `body` execute their start transitions before
  ## any events posted by start effects are processed, matching circuit start
  ## in `fefsm/fsm_composition`.
  ## `body` must be synchronous and must not `await` (holding the scheduler
  ## pauses all driver cascades on `s` until `body` exits).
  ##
  ## The cascade runs when `body` ends, also with a `return`, a `break` or a
  ## `continue`. An exception that leaves `body` takes the batch back: no start and
  ## no event of it runs, a driver that `body` started is `Fresh` or `Paused` again,
  ## and the exception goes on to the caller. So does one in the value of a
  ## `return`.
  ##
  ## Blocks nest, and the outermost one owns the batch. An exception that leaves an
  ## inner block takes nothing back by itself: if the outer block catches it, the
  ## starts and the events of the inner block stay in the batch and run with it. In a
  ## hook of a driver the running cascade owns the batch in the same way, and it runs
  ## what `body` queued before the exception. `onLivelock` runs between two cascades,
  ## so a block in it has a batch of its own.
  ##
  ## Write each `return`, `break` and `continue` out in `body`. One that a template or
  ## a macro hides, such as the `return` in the operator `?` of `results`, looks like
  ## an exception here, and takes the batch back.
  let held = s
  var exit = scheduler.enterBlock(held)
  try:
    if true: # The compiler warns of code after a body that ends with `return`.
      markExits(exit, body)
    scheduler.mark(exit, bwEnd)
  finally:
    scheduler.leaveBlock(held, exit)
  scheduler.release(held)
