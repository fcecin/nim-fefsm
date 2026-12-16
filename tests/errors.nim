## The first error in the output of the compiler. The tests of the messages
## and the generator of the site read an error in the same way.

import std/strutils

func startsWithPath(line: string): bool =
  ## True when `line` starts with an absolute POSIX or Windows path.
  line.startsWith("/") or line.startsWith("\\\\") or
    (line.len >= 3 and line[0] in {'A' .. 'Z', 'a' .. 'z'} and
      line[1] == ':' and line[2] in {'/', '\\'})

func firstError*(output: string, most = high(int)): string =
  ## The first line of `output` with `Error:`, and the lines of its message
  ## after it, at most `most` of them. These are the findings of a machine, as
  ## the lines of a list. The message ends before an empty line, a line with
  ## `Error:` and a line that starts with an absolute file path, a place that
  ## the compiler writes before the next error. Thus the text of a second error
  ## is not a part of the first one.
  let lines = output.splitLines
  for i, line in lines:
    if "Error:" in line:
      var found = @[line]
      for more in lines[i + 1 .. ^1]:
        if found.len > most or more.strip.len == 0 or "Error:" in more or
            startsWithPath(more):
          break
        found.add(more)
      return found.join("\n")
  ""
