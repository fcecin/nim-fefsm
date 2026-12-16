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
