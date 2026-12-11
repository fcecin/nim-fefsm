## Running a machine asynchronously with `std/asyncdispatch` (no chronos driver).
## Each state runs async work and produces a trigger; `step` executes
## synchronously to completion. `FsmCoverage` records fired transitions across runs.

import std/asyncdispatch
import fefsm

machine fetch:
  initial Idle
  final {Done, Failed}
  ambient Start
  effects CountRetry

  {Idle, Fetch, Backoff} -- Start --> Fetch
  Fetch -- Got --> Done
  Fetch -- Timeout[CanRetry] / {CountRetry} --> Backoff
  Fetch -- Timeout --> Failed
  Backoff -- Tick --> Fetch

  triggers Idle, {Start}
  triggers Fetch, {Got, Timeout}
  triggers Backoff, {Tick}

type Job = ref object
  state: FetchState
  retries: int
  answers: seq[FetchTrigger]

implement fetch(job: Job):
  guard CanRetry = job.retries < 2
  effect CountRetry = inc job.retries

proc runActivity(job: Job): Future[FetchTrigger] {.async.} =
  case job.state
  of Fetch:
    await sleepAsync(1)
    let answer = job.answers[0]
    job.answers.delete(0)
    return answer
  of Backoff:
    await sleepAsync(1)
    return Tick
  of Idle, Done, Failed:
    raiseAssert "no activity in " & $job.state

var cover = FsmCoverage[FetchState, FetchTrigger].init(fetch)

proc run(job: Job, limit = high(int)) {.async.} =
  cover.record(fetch.step(job, job.state, Start))
  var count = 0
  while not fetch.isFinal(job.state) and count < limit:
    let fired = fetch.step(job, job.state, await job.runActivity())
    cover.record(fired)
    echo "  ", fired
    inc count

echo "-- answer after two retries"
let lucky = Job(answers: @[Timeout, Timeout, Got])
waitFor lucky.run()
echo "-- retries exhausted"
let unlucky = Job(answers: @[Timeout, Timeout, Timeout])
waitFor unlucky.run()
echo "-- stopped in Backoff and restarted"
let paused = Job(answers: @[Timeout, Got])
waitFor paused.run(limit = 1)
echo "  stopped in ", paused.state
waitFor paused.run()
echo "-- transitions never fired"
for miss in cover.missed(fetch):
  echo miss.transition, " on ", miss.triggers
