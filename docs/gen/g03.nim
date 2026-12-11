## Site data for `examples/e03_config.nim`: all 4 feature-flag configurations,
## their diffs from plain fetch, and a coverage reference trace.

import ./[extract, dump]

declarationsOf("../../examples/e03_config.nim")

const configurations = [
  ("fetch-plain", false, false),
  ("fetch-cache", true, false),
  ("fetch-retry", false, true),
  ("fetch-full", true, true),
]

proc add(d: Docs) =
  let plain = fetch(configurations[0][1], configurations[0][2])
  for (name, cache, retry) in configurations:
    let m = fetch(cache, retry)
    d.addMachine(name, m)
    d.machines[name]["diff"] = %diff(plain, m)
    d.machines[name]["mermaidNoAmbient"] = %m.toMermaid(showAmbient = false)

  let full = fetch(cache = true, retry = true)
  let probe = Probe(facts: @[ord(FetchGuard.CanRetry)])
  var state = full.initial
  var runCover = FsmCoverage[FetchState, FetchTrigger].init(full)
  var steps = newJArray()
  for trigger in [Start, Miss, Timeout, Tick, Got]:
    runCover.record(full.step(probe, state, trigger))
    steps.add(%*{"trigger": $trigger, "facts": probe.facts})
  d.checks["coverage"] = %*[coverageRun("fetch-full", full, steps, runCover)]

when isMainModule:
  let d = newDocs()
  add(d)
  d.write("g03")
