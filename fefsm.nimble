import std/[algorithm, strutils]

# Package
version = "3.1.0"
author = "Fabiana Cecin"
description =
  "Extended finite state machines in Nim using UML arrow notation. Machines are pure values that verify at compile time, support nested groups and guard constraints, compose into circuits, and run asynchronously on chronos."
license = "Unlicense"
skipDirs = @["tests", "examples", "benchmarks", "docs"]

# Dependencies — core `fefsm` has zero external dependencies.
# Users importing the optional `fefsm/fsm_driver` module add `requires "chronos >= 4.4.0"`.
requires "nim >= 2.2.0"

# The `test`, `examples` and `docs` tasks also build the optional Chronos
# driver. A task-level requirement installs Chronos for these tasks only: it is
# not a dependency of the package, and a project that requires `fefsm` does
# not get it.
taskRequires "test", "chronos >= 4.4.0"
taskRequires "examples", "chronos >= 4.4.0"
taskRequires "docs", "chronos >= 4.4.0"
taskRequires "bench", "chronos >= 4.4.0"

proc namesOf(dir, prefix: string): seq[string] =
  ## Sorted basenames (without `.nim`) of `prefix*.nim` files in `dir`.
  for path in listFiles(dir):
    let name = path.substr(path.rfind({'/', '\\'}) + 1)
    if name.startsWith(prefix) and name.endsWith(".nim"):
      result.add(name[0 ..< name.len - ".nim".len])
  result.sort()

task test, "Run the test suites":
  for t in namesOf("tests", "test_"):
    exec "nim c -r --outdir:build --hints:off tests/" & t & ".nim"

task examples, "Compile and run all examples, verifying their output":
  for ex in namesOf("examples", "e"):
    exec "nim c --outdir:build --hints:off examples/" & ex & ".nim"
    let bin =
      when defined(windows):
        "build\\" & ex & ".exe"
      else:
        "build/" & ex
    let (output, code) = gorgeEx(bin)
    if code != 0:
      quit("examples/" & ex & ".nim exited with " & $code)
    let got = output.replace("\r\n", "\n").strip
    let want = readFile("examples/expected/" & ex & ".txt").replace("\r\n", "\n").strip
    if got != want:
      echo output
      quit("examples/" & ex & ".nim does not match examples/expected/" & ex & ".txt")
    echo ex, " matches expected output"

task docs, "Generate site data in docs/ and verify simulators and layout widths":
  exec "nim c -r --hints:off --outdir:build docs/gen/main.nim"
  const lock = "docs/gen/package-lock.json"
  const installed = "docs/gen/node_modules/.fefsm-package-lock.json"
  if not fileExists(installed) or readFile(installed) != readFile(lock):
    exec "npm ci --prefix docs/gen"
    cpFile(lock, installed)
  exec "node docs/gen/layout.mjs"
  exec "node docs/gen/assemble.mjs"
  exec "node docs/gen/check.mjs"
  exec "node docs/gen/widths.mjs"

task bench, "Run the step, driver, and analysis benchmarks (release build)":
  exec "nim c -r -d:release --outdir:build --hints:off benchmarks/bench_step.nim"
  exec "nim c -r -d:release --outdir:build --hints:off benchmarks/bench_driver.nim"
  exec "nim c -r -d:release --outdir:build --hints:off benchmarks/bench_analysis.nim"
