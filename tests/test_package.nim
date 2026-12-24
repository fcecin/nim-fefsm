## Package integrity checks: Unlicense text, nimble skipDirs, and README links.

import std/[os, strutils, unittest]
import ./errors

const root = currentSourcePath().parentDir().parentDir()

# The text of the Unlicense, from https://unlicense.org.
const unlicense =
  """This is free and unencumbered software released into the public domain.

Anyone is free to copy, modify, publish, use, compile, sell, or
distribute this software, either in source code form or as a compiled
binary, for any purpose, commercial or non-commercial, and by any
means.

In jurisdictions that recognize copyright laws, the author or authors
of this software dedicate any and all copyright interest in the
software to the public domain. We make this dedication for the benefit
of the public at large and to the detriment of our heirs and
successors. We intend this dedication to be an overt act of
relinquishment in perpetuity of all present and future rights to this
software under copyright law.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND,
EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF
MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT.
IN NO EVENT SHALL THE AUTHORS BE LIABLE FOR ANY CLAIM, DAMAGES OR
OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE,
ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR
OTHER DEALINGS IN THE SOFTWARE.

For more information, please refer to <https://unlicense.org>
"""

proc between(text, open, close: string): seq[string] =
  var at = 0
  while true:
    let found = text.find(open, at)
    if found < 0:
      break
    let start = found + open.len
    let stop = text.find(close, start)
    if stop < 0:
      break
    result.add(text[start ..< stop])
    at = stop

proc readmeLinks(text = readFile(root / "README.md")): seq[string] =
  for target in text.between("](", ")"):
    result.add(target.splitWhitespace()[0])
  for line in text.splitLines():
    if line.startsWith("[") and "]: " in line:
      result.add(line[line.find("]: ") + 3 ..^ 1].splitWhitespace()[0])
  for target in text.between("<https://", ">"):
    result.add("https://" & target)
  for target in text.between("href=\"", "\""):
    result.add(target)

func slug(heading: string): string =
  for c in heading.toLowerAscii():
    if c in {'a' .. 'z', '0' .. '9', '-', '_'}:
      result.add(c)
    elif c == ' ':
      result.add('-')

proc readmeAnchors(): seq[string] =
  var inside = false
  for line in readFile(root / "README.md").splitLines():
    if line.startsWith("```"):
      inside = not inside
    elif not inside and line.startsWith("#"):
      result.add(slug(line.strip(chars = {'#'}).strip()))

suite "Package":
  test "LICENSE matches the Unlicense named in README and fefsm.nimble":
    check fileExists(root / "LICENSE")
    if fileExists(root / "LICENSE"):
      # Normalize CRLF so Windows checkouts with core.autocrlf=true match LF constants.
      check readFile(root / "LICENSE").replace("\r\n", "\n") == unlicense
    check:
      "license = \"Unlicense\"" in readFile(root / "fefsm.nimble")
      "## License\n\nUnlicense" in readFile(root / "README.md").replace("\r\n", "\n")

  test "nimble install skips tests, examples, benchmarks, and docs":
    let nimble = readFile(root / "fefsm.nimble")
    var skipped = ""
    for line in nimble.splitLines():
      if line.startsWith("skipDirs"):
        skipped = line
    for dir in ["tests", "examples", "benchmarks", "docs"]:
      checkpoint(dir)
      check ("\"" & dir & "\"") in skipped
    check:
      "installDirs" notin nimble
      "installFiles" notin nimble

  test "every README link points to a valid heading, web URL, or repo file":
    let links = readmeLinks()
    let anchors = readmeAnchors()
    check:
      links.len > 0
      "core-concepts" in anchors
      "drivers" in anchors
    for link in links:
      checkpoint(link)
      if link.startsWith("#"):
        check link[1 ..^ 1] in anchors
      elif link.startsWith("https://"):
        check link.len > "https://".len and ' ' notin link
      else:
        let target = normalizedPath(root / link.split('#')[0])
        check:
          target.isRelativeTo(root)
          not target.relativePath(root).startsWith("..")
          fileExists(target)

  test "link scanner handles markdown, reference, autolink, and HTML forms":
    check readmeLinks(
      "[a](a.md) [b](b.md \"B\") <https://c.org> <a href=\"d.md\">d</a>\n[e]: e.md\n"
    ) == @["a.md", "b.md", "e.md", "https://c.org", "d.md"]

  test "firstError stops at Windows drive and UNC paths as well as POSIX paths":
    # Regression: tests/errors.nim previously checked only `more.startsWith("/")`,
    # so on Windows compiler diagnostics for a second file (`C:\...` or `\\server\...`)
    # were concatenated onto the first error instead of stopping at the next location.
    let winOut =
      "C:\\repo\\a.nim(5, 3) Error: first failure\n" &
      "  detail line\n" &
      "C:\\repo\\b.nim(9, 1) Hint: next diagnostic\n" &
      "C:\\repo\\b.nim(9, 1) Error: second failure\n"
    check firstError(winOut) ==
      "C:\\repo\\a.nim(5, 3) Error: first failure\n  detail line"

    let uncOut =
      "\\\\srv\\share\\a.nim(2, 1) Error: unc failure\n" &
      "\\\\srv\\share\\b.nim(3, 1) Error: trailing failure\n"
    check firstError(uncOut) ==
      "\\\\srv\\share\\a.nim(2, 1) Error: unc failure"

  test "the delivery benchmark takes its trigger from the precomputed random input":
    let bench = readFile(root / "benchmarks" / "bench_step.nim")
    check:
      "ts[i mod ts.len]" notin bench
      "delivTable[c.state][inp.pick and 63]" in bench
      "timeDelivery(doStep: bool)" notin bench
      "timeWide(trig: WideTrigger, doStep: bool)" notin bench

  test "the driver benchmark does not claim to exercise settle deduplication (L12C-02)":
    let bench = readFile(root / "benchmarks" / "bench_driver.nim")
    check "demonstrating per-driver settle deduplication" notin bench

  test "the 3.0.0 migration notes show silent runtime changes accurately (L3C-04, L4C-01, L4C-02, L4C-05)":
    let log = readFile(root / "CHANGELOG.md")
    let arch = readFile(root / "ARCHITECTURE.md").replace("\r\n", "\n").replace("\n", " ")
    check:
      "share a constrained guard name" notin log
      "| **a bare `return` in a `cascade` block** |" in log
      "| **`withoutParts()` with colliding used guards or same-step effects** |" in log
      "| **`verify` / `compose` / `compare` hitting guard, SAT, or branch limits** |" in log
      "`compose` still raises for a part whose guard constraints alone exceed" in log
      "both engines enforce the same contiguous 0-based enum contract" notin arch

  test "the 3.0.0 notes tell that a second module cannot bind the same types (L23C-02)":
    let log = readFile(root / "CHANGELOG.md").replace("\r\n", "\n")
    let notes = log[log.find("\n## 3.0.0 ") ..< log.find("\n## 2.0.0 ")]
    check:
      "reject cross-module duplicate bindings" in readFile(root / "README.md")
      # One time in the breaking changes, and one time in the migration table.
      notes.count("`hooks external` in `drive`") == 2

  test "ARCHITECTURE names the reference cycles of one driver (L24C-01)":
    let arch = readFile(root / "ARCHITECTURE.md").replace("\r\n", "\n").replace("\n", " ")
    check:
      "a single driver never forms" notin arch
      "An open `pauseAt` or `waitFinal` is a reference cycle of one driver" in arch
      "with an open `pauseAt` or `waitFinal`" in readFile(root / "README.md")

  test "the 3.0.0 notes tell which fields and helpers are gone (L24C-02)":
    let log = readFile(root / "CHANGELOG.md").replace("\r\n", "\n")
    let notes = log[log.find("\n## 3.0.0 ") ..< log.find("\n## 2.0.0 ")]
    let erasure = readFile(root / "fefsm" / "fsm_erasure.nim")
    let comp = readFile(root / "fefsm" / "fsm_composition.nim")
    let equiv = readFile(root / "fefsm" / "fsm_equivalence.nim")
    for field in ["partsStepped", "triggerPart", "guardPart"]:
      checkpoint(field)
      check:
        field notin erasure
        field notin comp
        notes.count("`" & field & "`") >= 2
    check:
      "sameNames" notin equiv
      notes.count("`sameNames()`") == 2
      "part provenance" notin readFile(root / "fefsm" / "fsm_render.nim")

  test "each private module opens with its invariants (L6C-06)":
    for kind, path in walkDir(root / "fefsm" / "private"):
      if kind == pcFile and path.endsWith(".nim"):
        checkpoint(path)
        var head: seq[string]
        for line in readFile(path).splitLines():
          if not line.startsWith("##"):
            break
          head.add(line)
        check "## Invariants:" in head

  test "the lint job builds the API docs of each public module (L10C-02)":
    let ci = readFile(root / ".github" / "workflows" / "ci.yml").replace("\r\n", "\n")
    let start = ci.find("- name: Build the API docs with no broken link")
    check start >= 0
    let stop = ci.find("\n\n", start)
    let step = if stop >= 0: ci[start ..< stop] else: ci[start ..^ 1]
    for kind, path in walkDir(root / "fefsm"):
      if kind == pcFile and path.endsWith(".nim"):
        let module = "fefsm/" & path.extractFilename
        checkpoint(module)
        check "fefsm/*.nim" in step or module in step

  test "the contributor texts state when a defect keeps a cascade batch (L11C-02)":
    let arch = readFile(root / "ARCHITECTURE.md").replace("\r\n", "\n").replace("\n", " ")
    let scheduler = readFile(root / "fefsm" / "private" / "scheduler.nim")
      .replace("\r\n", "\n")
      .replace("\n##   ", " ")
    check:
      "in which case the outermost `cancelHold` discards" notin arch
      "Inside a running job (`busy`) it keeps the batch" in arch
      "in which case `cancelHold` drops the batch" notin scheduler
      "inside a running job it keeps the batch" in scheduler
