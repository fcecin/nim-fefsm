## Chronos driver running a fetch with timeouts, retries, pause/resume, and
## dropped events after completion.

import fefsm, fefsm/fsm_driver

machine fetch:
  initial Idle
  final {Done, Failed}
  ambient Begin

  {Idle, Asking, Backoff} -- Begin --> Asking
  Asking -- Got --> Done
  Asking -- Timeout[CanRetry] --> Backoff
  Asking -- Timeout --> Failed
  Backoff -- Tick --> Asking

  triggers Idle, {Begin}
  triggers Asking, {Got, Timeout}
  triggers Backoff, {Tick}

type
  Answer = enum
    Fast ## Answers immediately.
    Slow ## Waits until cancelled by a timeout or a pause.

  Job = ref object
    answers: seq[Answer]
    asked: int
    retryLimit: int = 2
    start: Moment
    events: seq[(Duration, string)]

proc note(job: Job, text: string) =
  job.events.add((Moment.now() - job.start, text))

proc ask(job: Job): Future[FetchTrigger] {.async: (raises: [CancelledError]).} =
  let n = job.asked
  inc job.asked
  job.note("activity " & $n & " asks the server")
  if job.answers[n] == Slow:
    try:
      await Future[void].Raising([CancelledError]).init("the server")
    except CancelledError as e:
      job.note("driver cancels activity " & $n)
      raise e
  job.note("activity " & $n & " receives answer")
  return Got

drive fetch(job: Job):
  # Count attempts inside the activity rather than in a timeout effect so a
  # slow Sequential cleanup never burns retries on attempts that never started.
  guard CanRetry = job.asked <= job.retryLimit
  activity Asking = job.ask()
  after Asking, 60.milliseconds, Timeout
  after Backoff, 30.milliseconds, Tick
  onStep fired = job.note($fired)
  onPause st = job.note("driver pauses in " & $st)
  onResume st = job.note("driver resumes in " & $st)

proc run(answers: seq[Answer], retryLimit = 2): Future[Job] {.async.} =
  let job = Job(answers: answers, retryLimit: retryLimit, start: Moment.now())
  let d = newFetch(job)
  d.start(Begin)
  await d.waitFinal()
  job

proc pauseAndResume(): Future[Job] {.async.} =
  let job = Job(answers: @[Slow, Fast], start: Moment.now())
  let d = newFetch(job)
  d.start(Begin)
  await d.pause() # Waits until activity 0 has cleaned up.
  doAssert d.phase == Paused
  await sleepAsync(10.milliseconds)
  d.resume() # Goes on in `Asking`, with a new activity.
  await d.waitFinal()
  await d.close()
  job

proc afterTheEnd(): Future[Job] {.async.} =
  let job = Job(answers: @[Fast], start: Moment.now())
  let d = newFetch(job)
  d.start(Begin)
  await d.waitFinal()
  d.post(Begin)
  job.note("driver dropped " & $d.dropped & " event")
  job

proc runs(): Future[seq[(string, Job)]] {.async.} =
  result.add(("fast answer", await run(@[Fast])))
  result.add(("slow answer, then fast", await run(@[Slow, Fast])))
  result.add(("retries exhausted", await run(@[Slow, Slow, Slow])))
  result.add(("one retry, no answer", await run(@[Slow, Slow, Slow], retryLimit = 1)))
  result.add(("pause and resume", await pauseAndResume()))
  result.add(("event after completion", await afterTheEnd()))

when isMainModule:
  for (name, job) in waitFor runs():
    echo "-- ", name
    for (_, text) in job.events:
      echo text
