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

proc outputBlocks(): seq[CodeBlock] =
  ## The tag and the text of each `<div class="output">` of the page.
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
    result.add((page[open .. tagEnd], unescaped(page[start ..< stop])))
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
    for (tag, text) in blocks:
      let name = tag.attribute("data-output")
      checkpoint(name & ": " & text)
      let path = root / "examples" / "expected" / name & ".txt"
      check:
        name.len > 0
        fileExists(path)
      if fileExists(path):
        check readFile(path).holdsLines(text)
      # A caption that names a file names the example of the block.
      let caption =
        page[page.find(tag) + tag.len ..< page.find("<pre>", page.find(tag))]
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
      ("fsm_driver", "start"),
      ("fsm_driver", "pause"),
      ("fsm_driver", "pauseAt"),
      ("fsm_driver", "resume"),
      ("fsm_driver", "close"),
      ("fsm_driver", "phase"),
      ("fsm_driver", "afterGroup"),
      ("fsm_driver", "bindCircuit"),
      ("fsm_driver", "FsmScheduler"),
      ("fsm_driver", "cascade"),
      ("fsm_driver", "limit"),
      ("fsm_driver", "limit="),
      ("fsm_driver", "FsmLivelock"),
      ("fsm_composition", "initCircuit"),
      ("fsm_composition", "compose"),
      ("fsm_coverage", "initCoverage"),
      ("fsm_coverage", "totalTransitions"),
      ("fsm_coverage", "hitCount"),
      ("fsm_coverage", "missedCount"),
      ("fsm_coverage", "summary"),
      ("fsm_erasure", "validateModel"),
      ("fsm_uml", "`/`"),
      ("fsm_uml", "groupEntry"),
      ("fsm_uml", "useNotation"),
    ]:
      checkpoint(module & "." & sym)
      check hasSym(module, sym)
    # What the driver module uses inside, and the names before 2.0.0.
    check not api.hasKey("fsm_scheduler")
    for sym in ["stop", "stopAt", "beginStop", "pruneEnding", "setLimit", "afterRegion",
        "atRegion", "drain", "postStart", "abortGen", "newFsmScheduler"]:
      checkpoint(sym)
      check not hasSym("fsm_driver", sym)
    # Internal macro helpers and ARC/ORC hooks must never appear in API docs.
    for module, info in api:
      for entry in info["entries"]:
        let nm = entry["name"].getStr()
        checkpoint(module & "." & nm)
        check:
          not nm.startsWith("fefsm")
          not nm.startsWith("=")
          not nm.startsWith("`=")
