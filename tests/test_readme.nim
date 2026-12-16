## The code blocks of `README.md`. Each `nim` block is a part of an example,
## and each other block is a part of the expected output of an example.
## `nimble examples` compiles and runs the examples and checks their output.

import std/[algorithm, os, strutils, unittest]

const
  root = currentSourcePath().parentDir().parentDir()
  readme = staticRead(root / "README.md")

proc names(): seq[string] =
  ## The names of the examples, from the files of `examples/`, as the task
  ## `examples` of `fefsm.nimble` takes them.
  for kind, path in walkDir(root / "examples"):
    let (_, name, ext) = path.splitFile()
    if kind == pcFile and ext == ".nim" and name.startsWith("e"):
      result.add(name)
  result.sort()

proc examples(): seq[string] =
  for name in names():
    result.add(readFile(root / "examples" / name & ".nim"))

proc outputs(): seq[string] =
  for name in names():
    result.add(readFile(root / "examples" / "expected" / name & ".txt"))

func holdsLines(source, text: string): bool =
  ## True when `text` is not empty and its lines are whole lines of `source`,
  ## one after the other. A part of a line at the start or at the end of
  ## `text` does not count. Normalizes CRLF for Windows checkouts.
  let src = source.replace("\r\n", "\n")
  let txt = text.replace("\r\n", "\n")
  txt.len > 0 and ("\n" & txt & "\n") in ("\n" & src & "\n")

proc blocks(text = readme): seq[tuple[lang, text: string]] =
  ## The fenced code blocks of `text`, with their language. A fence that does
  ## not start its line, or a block with no end, stops the test, so no block
  ## goes with no check.
  var inside = false
  var lang = ""
  var lines: seq[string]
  for line in text.splitLines():
    if line.startsWith("```"):
      if inside:
        result.add((lang, lines.join("\n")))
        lines = @[]
      else:
        lang = line[3 ..^ 1].strip()
      inside = not inside
    elif line.strip().startsWith("```"):
      raiseAssert "a fence does not start its line: " & line
    elif inside:
      lines.add(line)
  doAssert not inside, "the text ends in a code block"

suite "README":
  test "the examples are the files of examples, and each one has its output":
    check names().len >= 7
    for name in names():
      checkpoint(name)
      check fileExists(root / "examples" / "expected" / name & ".txt")
    for kind, path in walkDir(root / "examples" / "expected"):
      checkpoint(path)
      check path.splitFile().name in names()

  test "the README has code blocks of each kind":
    var langs: seq[string]
    for (lang, text) in blocks():
      langs.add(lang)
    check:
      "nim" in langs
      "" in langs
      "mermaid" in langs

  test "each nim block is a part of an example":
    let sources = examples()
    for (lang, text) in blocks():
      if lang == "nim":
        checkpoint(text)
        var found = false
        for source in sources:
          if source.holdsLines(text):
            found = true
        check found

  test "each nim block of the documentation of a macro module is a part of an example":
    let sources = examples()
    for module in ["fsm_declaration", "fsm_implementation"]:
      # The documentation of the module, with no `## ` before each line.
      var text: seq[string]
      for line in readFile(root / "fefsm" / module & ".nim").splitLines():
        if line.startsWith("##"):
          text.add(
            if line.len > 3:
              line[3 ..^ 1]
            else:
              ""
          )
      var count = 0
      for (lang, code) in blocks(text.join("\n")):
        if lang == "nim":
          inc count
          checkpoint(code)
          var found = false
          for source in sources:
            if source.holdsLines(code):
              found = true
          check found
      check count == 1

  test "each output block and each diagram is a part of the output of an example":
    let texts = outputs()
    for (lang, text) in blocks():
      if lang notin ["nim", "bash", "sh", "nimble"]:
        checkpoint(text)
        var found = false
        for output in texts:
          if output.holdsLines(text):
            found = true
        check found

  test "a block with no end, or a fence that does not start its line, stops the scan":
    expect AssertionDefect:
      discard blocks("text\n```nim\nlet x = 1\n")
    expect AssertionDefect:
      discard blocks("- a list\n  ```nim\n  let x = 1\n  ```\n")
    check blocks("```nim\nlet x = 1\n```\n") == @[("nim", "let x = 1")]

  test "a block holds only whole lines, and an empty block holds nothing":
    let source = "Locked with 3 coins and 2 alarms\nOpened\nClosed"
    check:
      source.holdsLines("Opened")
      # Regression: Windows checkouts use CRLF while fenced blocks join with LF.
      "Locked with 3 coins and 2 alarms\r\nOpened\r\nClosed".holdsLines("Opened")
      source.holdsLines("Locked with 3 coins and 2 alarms\nOpened")
      source.holdsLines(source)
      not source.holdsLines("Locked with 3 coins")
      not source.holdsLines("coins and 2 alarms")
      not source.holdsLines("Open")
      not source.holdsLines("")
