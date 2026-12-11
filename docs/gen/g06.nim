## The data of `examples/e06_driver.nim` for the timeline of the site. These
## are its machine, its timers, and the events of each run of a real driver,
## with their times. The runs take real time. Each run must give the texts of the
## output of the example that `nimble examples` checks, so a run that takes
## another path, as on a slow machine, stops the generator. The times change
## from one run of the generator to the next.

import std/strutils
import ./[extract, dump]

const example = "../../examples/e06_driver.nim"

declarationsOf(example)

proc expectedRuns(): seq[(string, seq[string])] =
  ## The name and the event texts of each run in the expected output of the
  ## example.
  const output = staticRead("../../examples/expected/e06_driver.txt")
  for line in output.strip().splitLines():
    if line.startsWith("-- "):
      result.add((line[3 ..^ 1], newSeq[string]()))
    else:
      result[^1][1].add(line)

proc add(d: Docs) =
  d.addMachine("fetch-driver", fetch)
  let expected = expectedRuns()
  var runData = newJArray()
  var i = 0
  for (name, job) in waitFor runs():
    var events = newJArray()
    var texts: seq[string]
    for (at, text) in job.events:
      events.add(%*{"t": at.nanoseconds.float / 1_000_000.0, "text": text})
      texts.add(text)
    doAssert i < expected.len and (name, texts) == expected[i],
      "the run " & name & " gives the events " & $texts &
        ", and the output of the example tells " & $expected[min(i, expected.high)]
    runData.add(%*{"name": name, "events": events})
    inc i
  doAssert i == expected.len,
    "the example has " & $expected.len & " runs, and the generator made " & $i
  d.extra["driverRuns"] = runData
  d.extra["driverTimers"] = timersOf(example, "fetch")

when isMainModule:
  let d = newDocs()
  add(d)
  d.write("g06")
