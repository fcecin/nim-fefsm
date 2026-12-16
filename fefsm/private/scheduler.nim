## Pure-Nim FIFO cascade scheduler internals used by `fefsm/fsm_scheduler` and
## `fefsm/fsm_driver`. Zero external dependencies (`chronos`-free).

{.push raises: [].}

import std/deques
import ../fsm_core

type
  FsmSchedulerJob* = proc() {.gcsafe, raises: [].}

  FsmScheduler* = ref object
    ## Runs driver steps in serialized FIFO cascades.
    ## Startup transitions (`starts`) and their cascading effects (`internal`)
    ## drain before `start(event)` / batched cascade posts (`startEvents`),
    ## which in turn settle before visits open (`settle`) and subsequent
    ## external events (`external`).
    starts: Deque[tuple[job: FsmSchedulerJob, fresh: bool]]
    internal: Deque[FsmSchedulerJob]
    startEvents: Deque[tuple[job: FsmSchedulerJob, fresh: bool]]
    settle: Deque[tuple[job: FsmSchedulerJob, reentrant: bool]]
    external: Deque[FsmSchedulerJob]
    busy: bool
    inStart: bool
    inSettle: bool
    held: int
    steps: int
    abortGen: uint64
    limit*: int

proc newFsmScheduler*(limit = FsmMaxCascadeSteps): FsmScheduler =
  ## Creates a scheduler. Cascades exceeding `limit` counted steps raise
  ## `AssertionDefect` as a livelock. `limit` must be positive.
  if limit <= 0:
    raiseAssert "FsmScheduler limit must be positive, got " & $limit
  FsmScheduler(limit: limit)

proc inStart*(s: FsmScheduler): bool {.inline.} =
  s.inStart

proc abortGen*(s: FsmScheduler): uint64 {.inline.} =
  s.abortGen

proc hasStartEvents*(s: FsmScheduler): bool {.inline.} =
  s.startEvents.len > 0

proc drain*(s: FsmScheduler) =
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

proc postSettle*(s: FsmScheduler, job: FsmSchedulerJob) {.inline.} =
  s.settle.addLast((job, s.inSettle))

proc countStep*(s: FsmScheduler) =
  if s.limit <= 0:
    raiseAssert "FsmScheduler limit must be positive, got " & $s.limit
  inc s.steps
  if s.steps > s.limit:
    raiseAssert "cascade exceeded " & $s.limit & " steps (livelock)"

proc postStart*(s: FsmScheduler, job: FsmSchedulerJob) =
  s.starts.addLast((job, not s.busy))
  s.drain()

proc postStartEvent*(s: FsmScheduler, job: FsmSchedulerJob) =
  s.startEvents.addLast((job, not s.busy))
  s.drain()

proc postExternal*(s: FsmScheduler, job: FsmSchedulerJob) =
  s.external.addLast(job)
  s.drain()

proc postInternal*(s: FsmScheduler, job: FsmSchedulerJob) =
  s.internal.addLast(job)
  s.drain()

proc schedule*(s: FsmScheduler, job: FsmSchedulerJob) =
  if s.held > 0:
    s.postStartEvent(job)
  elif s.busy:
    s.postInternal(job)
  else:
    s.postExternal(job)

proc hold*(s: FsmScheduler) =
  inc s.held

proc release*(s: FsmScheduler) =
  dec s.held
  s.drain()
