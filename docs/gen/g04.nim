## Site data for `examples/e04_async.nim`: machine table and coverage runs.

import ./[extract, dump]

declarationsOf("../../examples/e04_async.nim")

type Recorder = ref object
  job: Job
  held: seq[int]

proc holds(r: Recorder, guard: FetchGuard, event: FetchTrigger): bool =
  result = holds(r.job, guard, event)
  if result:
    r.held.add(ord(guard))

proc runEffect(r: Recorder, effect: FetchEffect) =
  runEffect(r.job, effect)

proc add(d: Docs) =
  d.addMachine("fetch", fetch)
  var runs = newJArray()
  for trigs in [
    @[Start, Timeout, Tick, Got],
    @[Start, Timeout, Tick, Timeout, Tick, Timeout],
    @[Start, Timeout, Start, Got, Start],
  ]:
    var runCover = FsmCoverage[FetchState, FetchTrigger].init(fetch)
    let r = Recorder(job: Job(state: fetch.initial))
    var steps = newJArray()
    for trigger in trigs:
      r.held = @[]
      runCover.record(fetch.step(r, r.job.state, trigger))
      steps.add(%*{"trigger": $trigger, "facts": r.held})
    runs.add(coverageRun("fetch", fetch, steps, runCover))
  d.checks["coverage"] = runs

when isMainModule:
  let d = newDocs()
  add(d)
  d.write("g04")
