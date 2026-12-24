## Tests of the messages of the compiler. Each case is a small module: a
## prelude, and the code of the case. A case with a message is a mistake.
## `checkMessages` runs `nim check` on it. The compile must fail, and the first
## error must tell the problem. It must point to the line of the case in its
## module, not to the code of `fefsm`. A case with no message is correct code.
## `checkMessages` compiles it and runs it. The compile must give no error, and
## the run must end with the exit code 0, so each `doAssert` of the case holds.
## The compiler runs for many cases at the same time, at most one process for
## each processor.

import std/[deques, os, osproc, streams, strutils, unittest]
import ./errors

export unittest, strutils, errors

type
  Case* = tuple[file: string, line: int, title, code, message: string]
    ## A case. `line` is the line of the code of the case that the message
    ## points to, and it is 0 when the case has no error. It is -1 when the
    ## error comes from a generic of `fefsm` that the case instantiates. Then
    ## the message points to the generic, and the case checks only the message.

  Outcome* = object ## What the compiler gives for a case.
    code*: int
      ## The exit code of `nim check`, or of the compile and the run of a case
      ## with no message.
    error*: string
      ## The first error, as `firstError` gives it, with at most three lines
      ## of its message, or the empty text.

func linesOf*(prelude: string): int =
  ## The lines of `prelude`, before the code of a case.
  prelude.countLines - 1

proc pathOf*(directory: string, c: Case): string =
  directory / c.file & ".nim"

proc readToEof(s: Stream): string =
  ## Reads a process pipe until true EOF (`readData == 0`).
  ## `streams.readAll` breaks early on short pipe reads (`readBytes < 1024`)
  ## on Windows `FileHandleStream`.
  var buf: array[4096, char]
  while true:
    let n = s.readData(addr buf[0], buf.len)
    if n <= 0:
      break
    let prev = result.len
    result.setLen(prev + n)
    copyMem(addr result[prev], addr buf[0], n)

proc commandOf(directory: string, c: Case, flags: openArray[string]): seq[string] =
  ## `nim check` for a case with a message. A case with no message compiles
  ## and runs. Each case has a cache of its own, because cases run in parallel.
  result = if c.message.len > 0: @["check"] else: @["c", "-r"]
  result.add(["--hints:off", "--colors:off"])
  result.add(flags)
  result.add("--nimcache:" & directory / "cache" / c.file)
  if c.message.len == 0:
    result.add("--out:" & (directory / "bin" / c.file).addFileExt(ExeExt))
  result.add(directory.pathOf(c))

proc outcomes*(
    directory, prelude: string,
    cases: openArray[Case],
    modules: openArray[(string, string)] = [],
    flags: openArray[string] = [],
): seq[Outcome] =
  ## Writes `modules`, the modules that the cases import, and the cases into
  ## `directory`. Then runs the compiler for each case, with `flags` on its
  ## command line. Two cases with one
  ## file name, or a case with the file name of a module, stop the test,
  ## because the second file would take the place of the first.
  var names: seq[string]
  for (name, code) in modules:
    names.add(name)
  for c in cases:
    doAssert c.file notin names, "two cases or modules have the file name " & c.file
    names.add(c.file)
  createDir(directory)
  for (name, code) in modules:
    createDir((directory / name).parentDir)
    writeFile(directory / name & ".nim", code)
  for c in cases:
    writeFile(directory.pathOf(c), prelude & c.code)
  result.setLen(cases.len)
  let width = max(1, countProcessors())
  var running: Deque[(int, Process)]
  var next = 0
  while next < cases.len or running.len > 0:
    while next < cases.len and running.len < width:
      let process = startProcess(
        "nim",
        args = directory.commandOf(cases[next], flags),
        options = {poUsePath, poStdErrToStdOut},
      )
      running.addLast((next, process))
      inc next
    # The test reads the oldest process to its end. A younger process whose
    # pipe fills waits for its turn, and no process waits for another one.
    let (i, process) = running.popFirst()
    let output = readToEof(process.outputStream)
    # The first error with at most three lines of its message. A case checks
    # a part of the text.
    result[i] = Outcome(code: process.waitForExit(), error: firstError(output, 3))
    process.close()

template checkMessages*(
    folder, suiteName: static string,
    prelude: string,
    cases: openArray[Case],
    modules: openArray[(string, string)] = [],
    flags: openArray[string] = [],
) =
  ## A suite with one test for each case. The modules and the cases go to
  ## `build/folder`.
  let directory = currentSourcePath().parentDir.parentDir / "build" / folder
  let results = outcomes(directory, prelude, cases, modules, flags)
  let preludeLines = linesOf(prelude)
  suite suiteName:
    for i, c in cases:
      test c.title:
        let outcome = results[i]
        if c.message.len == 0:
          check outcome.error == ""
          check outcome.code == 0
        else:
          check outcome.code != 0
          check c.message in outcome.error
          if c.line > 0:
            # The message points to the line of the case in its module.
            let path = directory.pathOf(c)
            check outcome.error.startsWith(path & "(")
            if outcome.error.startsWith(path & "("):
              let error = outcome.error
              let comma = error.find(',', path.len + 1)
              check comma > path.len + 1
              if comma > path.len + 1:
                let line = parseInt(error[path.len + 1 ..< comma])
                check line == preludeLines + c.line
