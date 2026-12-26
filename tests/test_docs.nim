## The site in `docs/`. Each code block of `docs/index.html` with a file and a
## line must be the lines of that file at that line. Each output block names
## its example, and it must be whole lines of the output of that example. Each
## machine, expansion and message that a lab names must be in the data that
## `nimble docs` makes.

import std/[json, os, strutils, unittest]

const
  root = currentSourcePath().parentDir().parentDir()
  page = staticRead(root / "docs" / "index.html")

proc unescaped(text: string): string =
  text.multiReplace(("&lt;", "<"), ("&gt;", ">"), ("&quot;", "\""), ("&amp;", "&"))

proc attribute(tag, name: string): string =
  ## The value of the attribute `name` of the HTML tag `tag`, or "".
  let at = tag.find(" " & name & "=\"")
  if at < 0:
    return ""
  let start = at + name.len + 3
  tag[start ..< tag.find('"', start)]

type CodeBlock = tuple[tag, text: string]

proc codeBlocks(): seq[CodeBlock] =
  ## Each `<pre class="code" ...><code>text</code></pre>` of the page. The
  ## site also takes a block with no `<code>`, so its text is the text of the
  ## `<pre>`.
  var at = 0
  while true:
    let open = page.find("<pre class=\"code", at)
    if open < 0:
      break
    let tagEnd = page.find('>', open)
    let preEnd = page.find("</pre>", open)
    doAssert tagEnd > open and preEnd > tagEnd,
      "the code block at the character " & $open & " of the page has no end"
    var textStart = tagEnd + 1
    var textEnd = preEnd
    let code = page.find("<code>", tagEnd)
    if code == tagEnd + 1:
      textStart = code + "<code>".len
      textEnd = page.find("</code>", textStart)
      doAssert textEnd > 0 and textEnd < preEnd,
        "the code block at the character " & $open & " of the page has no </code>"
    result.add((page[open .. tagEnd], unescaped(page[textStart ..< textEnd])))
    at = preEnd

type OutputBlock = tuple[tag, caption, text: string]

proc outputBlocks(): seq[OutputBlock] =
  ## The tag, caption, and text of each `<div class="output">` of the page.
  var at = 0
  while true:
    let open = page.find("<div class=\"output\"", at)
    if open < 0:
      break
    let tagEnd = page.find('>', open)
    let divEnd = page.find("</div>", open)
    let pre = page.find("<pre>", open)
    let stop = page.find("</pre>", pre)
    doAssert pre > tagEnd and stop > pre and stop < divEnd,
      "the output block at the character " & $open & " of the page has no <pre>"
    let start = pre + "<pre>".len
    result.add(
      (page[open .. tagEnd], page[tagEnd + 1 ..< pre], unescaped(page[start ..< stop]))
    )
    at = stop

func holdsLines(source, text: string): bool =
  ## True when `text` is not empty and its lines are whole lines of `source`,
  ## one after the other. Normalizes CRLF for Windows checkouts.
  let src = source.replace("\r\n", "\n")
  let txt = text.replace("\r\n", "\n")
  txt.len > 0 and ("\n" & txt & "\n") in ("\n" & src & "\n")

proc data(): JsonNode =
  let text = readFile(root / "docs" / "assets" / "data.js")
  parseJson(text[text.find('{') .. text.rfind('}')])

proc names(attribute: string): seq[string] =
  ## Each value of `attribute` in the page, split at spaces.
  var at = 0
  let key = " " & attribute & "=\""
  while true:
    let found = page.find(key, at)
    if found < 0:
      break
    let start = found + key.len
    let stop = page.find('"', start)
    for name in page[start ..< stop].splitWhitespace():
      result.add(name)
    at = stop

suite "The site":
  test "each code block with a file is the lines of the file at its line":
    var count = 0
    for (tag, text) in codeBlocks():
      let file = tag.attribute("data-file")
      if file.len == 0:
        continue
      inc count
      let first = parseInt(tag.attribute("data-line"))
      let lines = readFile(root / file).splitLines()
      let wanted = text.splitLines()
      checkpoint(file & " at line " & $first)
      check lines[first - 1 ..< first - 1 + wanted.len] == wanted
    # The scan finds each code block of the page. Each `<pre` with an
    # attribute is a code block, so a block whose markup the scan misses
    # shows.
    check:
      count > 0
      count == page.count("<pre ")

  test "each line that a lab dims for an option is a line of the if of that option":
    # The lab of the configurations dims the lines of an option that is off.
    # `data-when` names them by their line in the file.
    var count = 0
    for (tag, text) in codeBlocks():
      let rawWhen = tag.attribute("data-when")
      if rawWhen.len == 0:
        continue
      inc count
      let options = parseJson(unescaped(rawWhen))
      let first = parseInt(tag.attribute("data-line"))
      let lines = text.splitLines()
      for name, numbers in options:
        # The line `if name:` and the lines of its body.
        var wanted: seq[int]
        var i = 0
        while i < lines.len:
          if lines[i].strip() == "if " & name & ":":
            let indent = lines[i].len - lines[i].strip(trailing = false).len
            wanted.add(first + i)
            inc i
            while i < lines.len and
                lines[i].len - lines[i].strip(trailing = false).len > indent:
              wanted.add(first + i)
              inc i
          else:
            inc i
        var given: seq[int]
        for number in numbers:
          given.add(number.getInt())
        checkpoint(name)
        check:
          wanted.len > 0
          given == wanted
    check count > 0

  test "each code block has a file and a line":
    for (tag, text) in codeBlocks():
      checkpoint(text)
      check:
        tag.attribute("data-file").len > 0
        tag.attribute("data-line").len > 0

  test "each output block is a part of the output of an example":
    # The block names its example, and it is whole lines of the output of
    # that example.
    let blocks = outputBlocks()
    # The scan finds each output block of the page. Each `<pre>` with no
    # attribute is the text of an output block.
    check:
      blocks.len > 0
      blocks.len == page.count("<pre>")
    for (tag, caption, text) in blocks:
      let name = tag.attribute("data-output")
      checkpoint(name & ": " & text)
      let path = root / "examples" / "expected" / name & ".txt"
      check:
        name.len > 0
        fileExists(path)
      if fileExists(path):
        check readFile(path).holdsLines(text)
      # A caption that names a file names the example of the block.
      if "examples/" in caption:
        check ("examples/" & name & ".nim") in caption

  test "the data has each machine, expansion and message that the page names":
    let d = data()
    for name in names("data-machine"):
      checkpoint(name)
      check d["machines"].hasKey(name)
    for name in names("data-expansion"):
      checkpoint(name)
      check d["expansions"].hasKey(name)
    for name in names("data-messages"):
      checkpoint(name)
      check d["messages"].hasKey(name)

  test "the data has an internal transition in a state with state effects":
    # The check of the simulator compares each move of each machine of the
    # data with the library. Without such a machine, the check cannot see a
    # simulator that exits and enters the state for an internal transition.
    let d = data()
    var found = false
    for name, machine in d["machines"]:
      for state, rows in machine["rows"].getElems():
        let stateEffects =
          machine["entries"][state].len > 0 or machine["exits"][state].len > 0
        for row in rows:
          if row["internal"].getBool() and stateEffects:
            found = true
    check found

  test "the data has a machine with start effects":
    # The check of the simulator compares the start arrow of each machine of
    # the data with the library. Without such a machine, the check cannot see
    # a simulator that starts with no effect.
    let d = data()
    var found = false
    for name, machine in d["machines"]:
      if machine{"startEffects"}.getElems().len > 0:
        found = true
    check found

  test "the API reference includes current public symbols across modules":
    let api = data()["api"]
    proc hasSym(module, sym: string): bool =
      if not api.hasKey(module):
        return false
      for entry in api[module]["entries"]:
        if entry["name"].getStr() == sym:
          return true
      false
    for (module, sym) in [
      ("fsm_driver", "FsmDriverPhase"),
      ("fsm_driver", "FsmClockDomain"),
      ("fsm_driver", "FsmClock"),
      ("fsm_driver", "clock"),
      ("fsm_driver", "FsmSharedMachine"),
      ("fsm_driver", "newFsmSharedMachine"),
      ("fsm_driver", "FsmVerifiedCircuit"),
      ("fsm_driver", "FsmLiveCircuit"),
      ("fsm_driver", "start"),
      ("fsm_driver", "pause"),
      ("fsm_driver", "pauseAt"),
      ("fsm_driver", "resume"),
      ("fsm_driver", "close"),
      ("fsm_driver", "phase"),
      ("fsm_driver", "afterGroup"),
      ("fsm_driver", "bindCircuit"),
      ("fsm_driver", "unhandledEvents"),
      ("fsm_driver", "skippedActivities"),
      ("fsm_driver", "FsmScheduler"),
      ("fsm_driver", "cascade"),
      ("fsm_driver", "limit"),
      ("fsm_driver", "limit="),
      ("fsm_driver", "FsmLivelock"),
      ("fsm_composition", "FsmMaxProductTransitions"),
      ("fsm_composition", "initCircuit"),
      ("fsm_composition", "compose"),
      ("fsm_composition", "verified"),
      ("fsm_composition", "verifyCircuit"),
      ("fsm_coverage", "initCoverage"),
      ("fsm_coverage", "totalTransitions"),
      ("fsm_coverage", "FsmCoverageReport"),
      ("fsm_coverage", "report"),
      ("fsm_coverage", "summary"),
      ("fsm_core", "FsmMaxSatNodes"),
      ("fsm_core", "`==`"),
      ("fsm_erasure", "validateModel"),
      ("fsm_erasure", "SatOutcome"),
      ("fsm_erasure", "`==`"),
      ("fsm_verification", "FsmMaxReportHops"),
      ("fsm_uml", "FsmArrowLabel"),
      ("fsm_uml", "FsmArrowSource"),
      ("fsm_uml", "`/`"),
      ("fsm_uml", "groupEntry"),
      ("fsm_uml", "useNotation"),
    ]:
      checkpoint(module & "." & sym)
      check hasSym(module, sym)
    # What the driver module uses inside, and names removed in 2.0.0 / 3.0.0.
    check not api.hasKey("fsm_scheduler")
    for sym in ["stop", "stopAt", "beginStop", "pruneEnding", "setLimit", "afterRegion",
        "atRegion", "drain", "postStart", "abortGen", "newFsmScheduler", "startCircuit",
        "closeCircuit"]:
      checkpoint(sym)
      check not hasSym("fsm_driver", sym)
    for (module, sym) in [
      ("fsm_core", "FsmSharedMachine"),
      ("fsm_core", "transition"),
      ("fsm_uml", "buildVerified"),
      ("fsm_verification", "targets"),
      ("fsm_verification", "fixedTarget"),
      ("fsm_coverage", "hitCount"),
      ("fsm_coverage", "missedCount"),
      ("fsm_composition", "traps"),
      ("fsm_composition", "deadEnds"),
      ("fsm_composition", "FsmProductLayout"),
      ("fsm_composition", "makeVerifiedCircuit"),
      ("fsm_erasure", "guardLimitProblem"),
    ]:
      checkpoint("removed " & module & "." & sym)
      check not hasSym(module, sym)
    check "proves strict equivalence against a 4-machine decomposition" notin page
    # Internal macro helpers and ARC/ORC hooks must never appear in API docs.
    for module, info in api:
      for entry in info["entries"]:
        let nm = entry["name"].getStr().strip(chars = {'`'})
        checkpoint(module & "." & nm)
        check:
          not nm.startsWith("fefsm")
          nm == "==" or not nm.startsWith("=")

  test "the equivalence lab shows the bool that equivalent returns (C02-01)":
    let site = readFile(root / "docs" / "assets" / "site.js")
    check:
      "equivalent(turnstile, ${activeVar}) -> none" notin site
      "equivalent(turnstile, ${activeVar}) -> counterexample" notin site
      "equivalent(turnstile, ${activeVar}) -> true" in site
      "equivalent(turnstile, ${activeVar}) -> false" in site

  test "the grouping lab opens on an arrow with a set of sources (C02-02)":
    let picks = names("data-pick")
    check picks.len == 1
    let source = readFile(root / "docs" / "gen" / "gequiv.nim").splitLines()
    check source[parseInt(picks[0]) - 1].strip().startsWith("{")

  test "the handoff text says that only the activity waits, not the visit (L3C-01)":
    check:
      "await teardown before starting visit" notin page
      "Visits ending while still waiting on handoff increment" notin page
      "only the activity of <code>#N+1</code> waits for the teardown" in page

  test "the page has accurate lifecycle-effect, bindCircuit, and notation text (L4C-03, L4C-04)":
    check:
      "inside a lifecycle effect is a compile-time error.</td>" notin page
      "statically forbidden from reading event payloads" notin page
      "in a <code>static:</code> block if you like, and <code>bindCircuit</code>" notin page
      "Manual enum declaration with <code>notation</code>" notin page

  test "the config diff excerpt, driver phase table, and Node.js 22 audit guard are accurate (L5C-01..03)":
    let output =
      readFile(root / "examples" / "expected" / "e03_config.txt").replace("\r\n", "\n")
    const head = "-- diff from plain fetch\n"
    let first = output.find(head) + head.len
    let wanted = output[first ..< output.find("\n-- ", first)]
    var count = 0
    for (tag, _, text) in outputBlocks():
      if tag.attribute("data-output") == "e03_config":
        inc count
        check text.replace("\r\n", "\n") == wanted
    let audit = readFile(root / "docs" / "gen" / "widths.mjs")
    let readme = readFile(root / "README.md")
    check:
      wanted.startsWith("+ triggers Cache, {Hit, Miss}\n")
      count == 1
      "changes nothing (its event goes to <code>onDrop</code>)" notin page
      "<code>start(ev)</code> and <code>resume(ev)</code> deliver the event as <code>post</code> does" in page
      "new WebSocket(" in audit
      "typeof WebSocket === \"undefined\"" in audit
      "Node.js 22 or later" in readme

  test "the page has accurate benchmark subtraction, parity vs layout counts, and Pillar II link (L6C-03..05)":
    check:
      "with harness overhead subtracted" notin page
      "common loop/closure overhead subtracted):" notin page
      "<code>bench_step</code> subtracts the overhead of its harness" in page
      "The first four rows have the common loop/closure overhead subtracted" in page
      "empty body" notin readFile(root / "benchmarks" / "bench_driver.nim")
      "6,700+ Nim↔JS simulator parity" notin page
      "counts.layouts" in readFile(root / "docs" / "gen" / "check.mjs")
      "Layer II" notin page
      "Pillar II: Drivers &amp; Chronos Runtime" in page

  test "the benchmark table names what each benchmark measures (L7C-01)":
    check:
      "compose+verify (" in readFile(root / "benchmarks" / "bench_analysis.nim")
      "<code>compare</code> / <code>compose</code></td>" notin page
      "<code>compare</code> / <code>compose</code> + <code>verify</code></td>" in page
      "random (65,536 steps)" notin page
      "random (65,536 inputs)" in page
      "<td>6 allocs;" notin page
      "<td>6 allocs with 0 timers;" in page

  test "driver API docs state 3.0.0 cascade, open-visit timer, and guard-constraint rules (L8B-03, L8C-01, L8C-02)":
    let readme = readFile(root / "README.md")
    check "only on an unverified machine or runtime guard mismatch" in readme
    for file in ["fefsm/fsm_driver.nim", "docs/assets/data.js"]:
      checkpoint(file)
      let text = readFile(root / file)
      check:
        "an exception leaves" notin text
        "or an exception in" notin text
        "possible only on a machine that" notin text
        "guards break a constraint in a build that does not check it" in text
        "a visit that is already open at the time of the call does not get it" in text

  test "the page limits the runtime constraint check to evaluated guards (L10C-01)":
    check:
      "obeys every declared guard constraint" notin page
      "a guard that the step does not ask is not checked" in page

  test "the page states plain value driver contexts and the constraint-check allocation exception (L11C-01, L11C-03)":
    check:
      "a reference/handle context (not <code>var</code>)" notin page
      "a <code>ref object</code>, or a plain value that the driver copies" in page
      "zero heap allocations in release builds, and" notin page
      "heap memory in release builds (verified" notin page
      "in release builds.</li>" notin page
      page.count("in release builds without <code>-d:fefsmCheckConstraints</code>") == 3

  test "the audit filters the API reference by a signature present in 3.0.0 (L12C-01)":
    let audit = readFile(root / "docs" / "gen" / "widths.mjs")
    const key = "apiFilter.value = \""
    let found = audit.find(key)
    check found >= 0
    let start = found + key.len
    let query = audit[start ..< audit.find('"', start)].toLowerAscii()
    var matches = 0
    for _, info in data()["api"]:
      for entry in info["entries"]:
        let code = entry["code"].getStr().splitWhitespace().join(" ").replace("[ ", "[")
        if query in code.toLowerAscii():
          inc matches
    check:
      query.len > 0
      matches > 0

  test "the delivery page names the effect that the strict proof hides (L15C-01)":
    check:
      "strictly equivalent to the reference machine, and" notin page
      "once a name view hides its own <code>MarkAdmitted</code> effect" in page

  test "the page says that its Mermaid exports leave out ambient arrows (L16C-01)":
    let full = data()["machines"]["fetch-full"]
    const hidden = "  Backoff --> Cache : Start\n"
    check:
      "m.mermaidNoAmbient" in readFile(root / "docs" / "assets" / "site.js")
      hidden in full["mermaid"].getStr()
      hidden notin full["mermaidNoAmbient"].getStr()
      "<code>toMermaid(showAmbient = false)</code>, which leaves out the ambient" in page
      "export in Mermaid with <code>showAmbient = false</code>" in page
