## Captures real Nim compiler error diagnostics for the documentation site.

import std/[json, os, osproc, streams, strutils]
import ../../tests/errors

type MessageCase* = tuple[key, file, code, text: string]

const turnstileTypo = """
import fefsm

machine turnstile:
  initial Locked
  effects Alarm, Thanks

  Locked -- Coin / {Thanks} --> Unlocked
  Lockd -- Push / {Alarm} --> Locked
  Unlocked -- Coin / {Thanks} --> Unlocked
  Unlocked -- Push --> Locked

  triggers Locked, {Coin, Push}
  triggers Unlocked, {Coin, Push}
"""

const turnstileGap = """
import fefsm

machine turnstile:
  initial Locked
  effects Alarm, Thanks

  Locked -- Coin / {Thanks} --> Unlocked
  Locked -- Push / {Alarm} --> Locked
  Unlocked -- Coin / {Thanks} --> Unlocked

  triggers Locked, {Coin, Push}
  triggers Unlocked, {Coin, Push}
"""

const turnstileNoAlarm = """
import fefsm

machine turnstile:
  initial Locked
  effects Alarm, Thanks

  Locked -- Coin / {Thanks} --> Unlocked
  Locked -- Push / {Alarm} --> Locked
  Unlocked -- Coin / {Thanks} --> Unlocked
  Unlocked -- Push --> Locked

  triggers Locked, {Coin, Push}
  triggers Unlocked, {Coin, Push}

type Booth = ref object
  coins: int

implement turnstile(booth: Booth):
  effect Thanks = inc booth.coins
"""

const cases*: seq[MessageCase] = @[
  ("typo", "turnstile.nim", turnstileTypo, "`Lockd` is not a state of `turnstile`"),
  ("missing-arrow", "turnstile.nim", turnstileGap, "unhandled: state Unlocked accepts Push"),
  (
    "missing-effect", "turnstile.nim", turnstileNoAlarm,
    "missing bindings for `turnstile`: effect Alarm",
  ),
]

proc messages*(root: string, cases: openArray[MessageCase]): JsonNode =
  result = newJObject()
  var processes: seq[Process]
  var dirs: seq[string]
  for i, c in cases:
    for earlier in cases[0 ..< i]:
      doAssert earlier.key != c.key, "duplicate message key: " & c.key
  for c in cases:
    let dir = root / "tmp" / "docsgen" / "cases" / c.key
    createDir(dir)
    writeFile(dir / c.file, c.code.strip() & "\n")
    dirs.add(dir)
    processes.add(
      startProcess(
        "nim",
        workingDir = root,
        args = ["check", "--hints:off", "--colors:off", dir / c.file],
        options = {poUsePath, poStdErrToStdOut},
      )
    )
  proc readToEof(s: Stream): string =
    var buf: array[4096, char]
    while true:
      let n = s.readData(addr buf[0], buf.len)
      if n <= 0:
        break
      let prev = result.len
      result.setLen(prev + n)
      copyMem(addr result[prev], addr buf[0], n)

  for i, process in processes:
    let output = readToEof(process.outputStream)
    let code = process.waitForExit()
    process.close()
    let c = cases[i]
    let first = firstError(output)
    doAssert code != 0 and first.len > 0, "case " & c.key & " produced no error"
    doAssert first.startsWith(dirs[i] / c.file & "("),
      "first error for " & c.key & " did not point to its file: " & first
    doAssert c.text in first,
      "first error for " & c.key & " missing `" & c.text & "`: " & first
    result[c.key] = %*{
      "file": c.file,
      "code": c.code.strip(),
      "message": first.replace(dirs[i] & DirSep, ""),
    }
