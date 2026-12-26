## Orchestrates site data generation: runs all generator modules, captures
## macro expansions and compiler errors, extracts API docs via `nim jsondoc`,
## and writes `tmp/docsgen/raw.json` and `tmp/docsgen/expected.json`.

import std/[json, os, osproc, sequtils, streams, strutils]
import ./messages

const modules = [
  "g01", "g02", "g03", "g04", "g05", "g06", "g07", "g08", "g09", "gverify", "gequiv",
]

let root = currentSourcePath().parentDir().parentDir().parentDir()
let dir = root / "tmp" / "docsgen"

proc merged(parts: openArray[JsonNode]): JsonNode =
  result = newJObject()
  for part in parts:
    for key, value in part:
      doAssert not result.hasKey(key), "duplicate entry: " & key
      result[key] = value

proc clean(code: string): string =
  var i = 0
  while i < code.len:
    if code.continuesWith("`gensym", i):
      i += 7
      while i < code.len and code[i] in Digits:
        inc i
    elif code[i] == '_' and i + 6 < code.len and
        code[i + 1 .. i + 6].allCharsInSet(Digits):
      inc i
      while i < code.len and code[i] in Digits:
        inc i
    else:
      result.add(code[i])
      inc i
  var lines = result.splitLines()
  for line in lines.mitems:
    let at = line.find("echo [")
    if at >= 0 and line.endsWith("]") and line[0 ..< at].strip().len == 0:
      line = line[0 ..< at] & "echo " & line[at + 6 ..^ 2]
  result = lines.join("\n")

proc macroExpansions(examples: openArray[(string, string, string)]): JsonNode =
  ## Captures `--expandMacro` output for `(exampleFile, macroSym, suffix)` pairs.
  result = newJObject()
  for (example, macroName, suffix) in examples:
    let file = root / "examples" / example
    let (output, code) = execCmdEx(
      "nim check --colors:off --hint:all:off --hint:ExpandMacro:on --expandMacro:" &
        macroName & " " & quoteShell(file),
      workingDir = root,
    )
    doAssert code == 0, output
    let source = readFile(file).splitLines()
    var current: seq[string]
    var name = ""
    var found = 0
    for line in output.splitLines():
      let hint = line.find(") Hint: expanded macro:")
      if hint >= 0:
        let open = line.rfind('(', 0, hint)
        doAssert line[0 ..< open] == file,
          "macro expansion hint for " & example & " pointed elsewhere: " & line
        let number = parseInt(line[open + 1 ..< line.find(',', open)])
        name = source[number - 1].strip().split({' ', '('})[1]
        current = @[]
        let after = line[hint + ") Hint: expanded macro:".len ..^ 1].strip()
        if after.len > 0:
          if after.endsWith(" [ExpandMacro]"):
            current.add(after[0 ..^ 15])
            let key = name & "-" & suffix
            doAssert not result.hasKey(key), "duplicate expansion key: " & key
            result[key] = %current.join("\n").strip()
            inc found
            name = ""
          else:
            current.add(after)
      elif name.len > 0:
        if line.endsWith(" [ExpandMacro]"):
          current.add(line[0 ..^ 15])
          let key = name & "-" & suffix
          doAssert not result.hasKey(key), "duplicate expansion key: " & key
          result[key] = %current.join("\n").strip()
          inc found
          name = ""
        else:
          current.add(line)
    doAssert found > 0, "no expansion of " & macroName & " found in " & example

const apiModules = [
  "fsm_core", "fsm_uml", "fsm_declaration", "fsm_implementation", "fsm_verification", "fsm_render", "fsm_coverage",
  "fsm_equivalence", "fsm_erasure", "fsm_composition", "fsm_driver",
]

const reexports = [
  ## The private modules with names that a public module exports as its own, and
  ## those names. No name means each public one.
  ("fsm_core", "constraints", @["FsmMaxSatNodes"]),
  ("fsm_erasure", "constraints", @["SatOutcome"]),
  ("fsm_uml", "uml_internal", @[
    "FsmGuardTerm", "FsmArrowGuardLabel", "FsmArrowEffectLabel", "FsmArrowLabel",
    "FsmArrowSource", "FsmStateMark",
  ]),
  # Each public symbol of `circuit` except internal `makeVerifiedCircuit`.
  ("fsm_composition", "circuit", @[
    "FsmMaxProductStates", "FsmMaxProductTransitions", "FsmWire", "FsmCircuit",
    "FsmVerifiedCircuit", "isVerified", "circuitOf", "initCircuit", "addPart",
    "partIndex", "wire", "addWire", "checkCircuit", "validateCircuit", "toMermaid",
    "toDot",
  ]),
  ("fsm_driver", "shared", @[]),
  ("fsm_driver", "circuit", @["FsmVerifiedCircuit", "circuitOf", "isVerified"]),
  ("fsm_driver", "scheduler", @[
    "FsmScheduler", "new", "cascade", "limit", "limit=", "livelocks", "FsmLivelock",
    "FsmLivelockKind",
  ]),
  ("fsm_driver", "futures", @["FsmClockDomain", "FsmClock"]),
]

func unescaped(html: string): string =
  html.multiReplace(
    ("&lt;", "<"), ("&gt;", ">"), ("&quot;", "\""), ("&#39;", "'"), ("&amp;", "&")
  )

proc entriesOf(path: string, names: openArray[string] = []): tuple[doc: string, entries: JsonNode] =
  ## The public symbols of `fefsm/path.nim`, or the ones in `names`.
  let folder = dir / "api"
  createDir(folder)
  let (output, code) = execCmdEx(
    "nim jsondoc --hints:off --outdir:" & quoteShell(folder) & " " &
      quoteShell(root / "fefsm" / (path & ".nim")),
    workingDir = root,
  )
  doAssert code == 0, output
  let doc = parseFile(folder / (path.lastPathPart & ".json"))
  result.doc = doc{"moduleDescription"}.getStr("")
  result.entries = newJArray()
  var found: seq[string]
  for entry in doc["entries"]:
    let symName = unescaped(entry["name"].getStr)
    let bare = symName.strip(chars = {'`'})
    if bare.startsWith("fefsm") or (bare.startsWith("=") and bare != "==") or
        (names.len > 0 and bare notin names):
      continue
    found.add(bare)
    result.entries.add(
      %*{
        "name": symName,
        "kind": entry["type"],
        "file": "fefsm/" & path & ".nim",
        "line": entry["line"],
        "code": entry["code"],
        "doc": entry{"description"}.getStr(""),
      }
    )
  for name in names:
    doAssert name in found, "fefsm/" & path & ".nim has no public symbol " & name

proc api(): JsonNode =
  result = newJObject()
  for module in apiModules:
    let (doc, entries) = entriesOf(module)
    for (owner, source, names) in reexports:
      if owner == module:
        for entry in entriesOf("private/" & source, names).entries:
          entries.add(entry)
    result[module] = %*{"doc": doc, "entries": entries}

proc formatted(texts: JsonNode): JsonNode =
  let nph =
    if findExe("nph").len > 0:
      findExe("nph")
    else:
      getHomeDir() / ".nimble/bin/nph"
  doAssert fileExists(nph), "docs generator requires nph on PATH or at " & nph
  let fmt = dir / "fmt"
  createDir(fmt)
  result = newJObject()
  for key, value in texts:
    let file = fmt / (key.replace("-", "_") & ".nim")
    let text = clean(value.getStr)
    writeFile(file, text)
    let (output, code) = execCmdEx(quoteShell(nph) & " " & quoteShell(file))
    doAssert code == 0, "nph failed on " & key & ": " & output.strip()
    result[key] = %readFile(file).strip()

proc runModules(): seq[JsonNode] =
  var processes: seq[Process]
  for module in modules:
    processes.add(
      startProcess(
        "nim",
        workingDir = root,
        args = [
          "c",
          "-r",
          "--hints:off",
          "--outdir:" & (dir / "bin"),
          "--nimcache:" & (dir / "cache" / module),
          root / "docs" / "gen" / (module & ".nim"),
        ],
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

  var outputs: seq[(int, string)]
  for process in processes:
    let output = readToEof(process.outputStream)
    outputs.add((process.waitForExit(), output))
    process.close()
  for i, (code, output) in outputs:
    doAssert code == 0, "generator module " & modules[i] & " failed:\n" & output
    result.add(parseFile(dir / "parts" / (modules[i] & ".json")))

createDir(dir)
let parts = runModules()
proc table(key: string): JsonNode =
  merged(parts.mapIt(it[key]))

let expansions = formatted(
  merged(
    [
      table("expansions"),
      macroExpansions(
        [
          ("e01_turnstile.nim", "implementFor", "implement"),
          ("e06_driver.nim", "driveFor", "drive"),
        ]
      ),
    ]
  )
)
var raw = %*{
  "machines": table("machines"),
  "expansions": expansions,
  "messages": messages(root, cases),
  "api": api(),
}
for key, value in table("extra"):
  doAssert not raw.hasKey(key), "duplicate top-level site data key: " & key
  raw[key] = value
writeFile(dir / "raw.json", $raw)

var expected = %*{
  "steps": table("steps"),
  "coverage": newJArray(),
  "constraints": newJObject(),
  "constraintSteps": newJObject(),
}
for part in parts:
  for run in part["checks"]{"coverage"}.getElems():
    expected["coverage"].add(run)
  if part["checks"].hasKey("constraints"):
    for name, list in part["checks"]["constraints"]:
      expected["constraints"][name] = list
  if part["checks"].hasKey("constraintSteps"):
    for name, list in part["checks"]["constraintSteps"]:
      expected["constraintSteps"][name] = list
writeFile(dir / "expected.json", $expected)
echo "wrote ", dir, ": ", raw["machines"].len, " machines"
