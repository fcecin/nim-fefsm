## Tests of the switches that a user can give to a build:
## `-d:fefsmCheckConstraints`, `-d:fefsmVerifyBuilders`, `-d:fefsmNoVerifyBuilders`
## and `-d:fefsmFullPaths`.
## Each case is a module that compiles and runs with the switches of its suite.

import ./compile_check

const
  constraintPrelude = """
import fefsm

machine gate:
  initial Idle
  final Done
  exclusive Ready, Fast
  Idle -- Go[!Ready]
  Idle -- Go[!Fast] --> Done
  triggers Idle, Go

type Facts = object
  holding: set[GateGuard]

proc holds(facts: Facts, guard: GateGuard): bool = guard in facts.holding

proc problemOf(facts: set[GateGuard]): string =
  var state = gate.initial
  try:
    discard gate.step(Facts(holding: facts), state, Go)
  except AssertionDefect as problem:
    result = problem.msg

"""
    ## `exclusive` forbids that both guards hold, and a step asks both.

  violation =
    "guard constraint violated in state Idle on trigger Go: evaluated guards {Ready, Fast} with holding facts {Ready, Fast}"

  checked: seq[Case] = @[
    (
      "checked", 0, "a violated guard constraint raises, and a valid step does not",
      "doAssert problemOf({}) == \"\"\n" & "doAssert problemOf({Ready}) == \"\"\n" &
        "doAssert problemOf({Ready, Fast}) == \"" & violation & "\"\n",
      "",
    )
  ]

  unchecked: seq[Case] = @[
    (
      "unchecked", 0, "a violated guard constraint is not checked, and the step fires nothing",
      "doAssert problemOf({Ready, Fast}) == \"\"\n" &
        "var state = gate.initial\n" &
        "doAssert not gate.step(Facts(holding: {Ready, Fast}), state, Go).handled\n",
      "",
    )
  ]

  builderPrelude = """
import std/strutils
import fefsm

# The check of a builder is the one of the library, also when the module of the
# caller has a more exact `verify`.
func verify[S, T, G](m: FsmMachine[S, T, G, FsmNoEffect]): seq[string] {.used.} = @[]

machine fetch(cache: bool):
  initial Idle
  final Done
  Idle -- Go[Ready] --> Done
  if cache:
    Idle -- Go[!Ready] --> Done
  triggers Idle, Go


machine private lookup(full: bool):
  initial Start
  final Found, Lost
  Start -- Hit --> Found
  if full:
    Start -- Miss --> Lost
  triggers Start, {Hit, Miss}

machine unchecked loose(full: bool):
  initial Begin
  final Ended
  if full:
    Begin -- Leave --> Ended
  triggers Begin, Leave

machine private unchecked hiddenLoose(full: bool):
  initial Here
  final There
  if full:
    Here -- Move --> There
  triggers Here, Move

machine crowded(all: bool):
  initial Open
  final Shut
  if all:
    Open -- Close[A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17] --> Shut
  Open -- Close --> Shut
  triggers Open, Close

machine early(mode: int):
  initial Opened
  final Closed
  if mode == 1:
    return EarlyMachine.init(initial = Opened, final = {Closed})
  let picked =
    if mode == 2:
      return EarlyMachine.init(initial = Opened, final = {Closed})
    else:
      Opened
  picked -- Latch --> Closed
  triggers Opened, Latch

proc problemOf(build: proc()): string =
  try:
    build()
  except AssertionDefect as problem:
    result = problem.msg

"""
    ## Each builder gives a machine with findings for one of its arguments, but
    ## `crowded`, whose larger machine `verify` cannot examine.

  uncheckedText = """
doAssert problemOf(proc() = discard loose(false)) == ""
doAssert fefsm.verify(loose(false)).len > 0
doAssert problemOf(proc() = discard hiddenLoose(false)) == ""
doAssert fefsm.verify(hiddenLoose(false)).len > 0
const invalid = loose(false)
doAssert fefsm.verify(invalid).len > 0
"""
    ## An `unchecked` builder gives its machine under each flag.

  uncheckedBuilds: seq[Case] = @[
    (
      "unverified", 0, "a builder does not verify its machine",
      """
doAssert problemOf(proc() = discard fetch(false)) == ""
doAssert fefsm.verify(fetch(false)).len == 1
doAssert problemOf(proc() = discard crowded(true)) == ""
doAssert problemOf(proc() = discard early(1)) == ""
doAssert problemOf(proc() = discard early(2)) == ""
""" & uncheckedText,
      "",
    )
  ]

  verifiedBuilds: seq[Case] = @[
    (
      "verified_builds", 0, "a builder raises with the findings of its machine",
      """
doAssert problemOf(proc() = discard fetch(true)) == ""
doAssert problemOf(proc() = discard fetch(false)) ==
  "machine `fetch` failed verification (1 finding):\n" &
  "unhandled: state Idle accepts Go, but no transition fires when guards {} hold (path: Idle)"
doAssert problemOf(proc() = discard lookup(true)) == ""
let twoFindings = problemOf(proc() = discard lookup(false))
doAssert "machine `lookup` failed verification (" in twoFindings
doAssert "accepts Miss, but no transition fires" in twoFindings
const good = fetch(true)
doAssert fefsm.verify(good).len == 0
doAssert problemOf(proc() = discard crowded(false)) == ""
let tooMany = problemOf(proc() = discard crowded(true))
doAssert "machine `crowded` failed verification (" in tooMany
doAssert "too many guards: state Open exceeds 16 distinct guards on trigger Close." in tooMany
doAssert problemOf(proc() = discard early(0)) == ""
doAssert "machine `early` failed verification (" in problemOf(proc() = discard early(1))
doAssert "machine `early` failed verification (" in problemOf(proc() = discard early(2))
""" & uncheckedText,
      "",
    ),
    (
      "verified_const", -1, "a constant from a builder fails at compile time",
      "const bad = fetch(false)\n", "machine `fetch` failed verification (1 finding)",
    ),
  ]

const
  pathPrelude = """
import std/[os, strutils]
import fefsm

machine door:
  initial Closed
  final Broken
  Closed -- Open --> Ajar
  Ajar -- Break --> Broken
  triggers Closed, Open
  triggers Ajar, Break

machine valve(two: bool):
  initial Shut
  final Gone
  Shut -- Turn --> Gone
  if two:
    Shut -- Burst --> Gone
  triggers Shut, {Turn, Burst}

type DoorMachineValue = FsmMachine[DoorState, DoorTrigger, FsmNoGuard, FsmNoEffect]
useNotation(DoorMachineValue)

var byHand = DoorMachineValue.init(initial = Closed)
byHand.add(Closed -- Open)
byHand.add(Closed -- Open --> Ajar)
byHand.addText("Ajar -- Break --> Broken")

let origins = [
  door.origin(Closed, 0), door.origin(Ajar, 0), valve(true).origin(Shut, 1),
  byHand.origin(Closed, 0), byHand.origin(Closed, 1), byHand.origin(Ajar, 0),
]

# The binary is in `bin/` of the directory with this module. The name of that
# directory must come from the run and not from the build.
let program = getAppFilename()
let sources = program.parentDir.parentDir
let bytes = readFile(program)

"""
    ## One machine of each form that records origins, and the bytes of the program.

  noPaths: seq[Case] = @[
    (
      "no_paths", 0, "no origin has a path, and the program does not name its sources",
      """
for origin in origins:
  doAssert origin.path == "" and origin.file == "no_paths.nim" and origin.line > 0
  doAssert origin.column > 0
doAssert sources notin bytes
doAssert "SF:no_paths.nim\n" in initCoverage(door).toLcov(door)
""",
      "",
    )
  ]

  fullPaths: seq[Case] = @[
    (
      "full_paths", 0, "each origin has its full path",
      """
for origin in origins:
  doAssert origin.path.isAbsolute and origin.path.extractFilename == "full_paths.nim"
  doAssert origin.file == "full_paths.nim" and origin.line > 0
doAssert door.origin(Closed, 0).path in bytes
doAssert ("SF:" & origins[0].path & "\n") in initCoverage(door).toLcov(door)
""",
      "",
    )
  ]

checkMessages(
  "flags_paths_debug", "Build flags: source paths by default", pathPrelude, fullPaths
)
checkMessages(
  "flags_paths_release", "Build flags: release source paths", pathPrelude, noPaths,
  flags = ["-d:release"],
)
checkMessages(
  "flags_paths_danger", "Build flags: danger source paths", pathPrelude, noPaths,
  flags = ["-d:danger", "-u:release"],
)
checkMessages(
  "flags_paths_full", "Build flags: release with fefsmFullPaths", pathPrelude,
  fullPaths, flags = ["-d:release", "-d:fefsmFullPaths"],
)
checkMessages(
  "flags_paths_danger_full", "Build flags: danger with fefsmFullPaths", pathPrelude,
  fullPaths, flags = ["-d:danger", "-d:fefsmFullPaths"],
)
checkMessages(
  "flags_release", "Build flags: release", constraintPrelude, unchecked,
  flags = ["-d:release"],
)
checkMessages(
  "flags_release_checks", "Build flags: release with fefsmCheckConstraints",
  constraintPrelude, checked, flags = ["-d:release", "-d:fefsmCheckConstraints"],
)
checkMessages(
  "flags_danger_checks", "Build flags: danger with fefsmCheckConstraints",
  constraintPrelude, checked, flags = ["-d:danger", "-d:fefsmCheckConstraints"],
)
checkMessages(
  "flags_builders_default", "Build flags: builders by default", builderPrelude,
  verifiedBuilds,
)
checkMessages(
  "flags_builders_off", "Build flags: fefsmNoVerifyBuilders", builderPrelude,
  uncheckedBuilds, flags = ["-d:fefsmNoVerifyBuilders"],
)
checkMessages(
  "flags_builders_release", "Build flags: builders in a release build", builderPrelude,
  uncheckedBuilds, flags = ["-d:release"],
)
checkMessages(
  "flags_builders_danger", "Build flags: builders in a danger build", builderPrelude,
  uncheckedBuilds, flags = ["-d:danger", "-u:release"],
)
checkMessages(
  "flags_builders_release_on", "Build flags: release with fefsmVerifyBuilders",
  builderPrelude, verifiedBuilds, flags = ["-d:release", "-d:fefsmVerifyBuilders"],
)
checkMessages(
  "flags_builders_danger_on", "Build flags: danger with fefsmVerifyBuilders",
  builderPrelude, verifiedBuilds, flags = ["-d:danger", "-d:fefsmVerifyBuilders"],
)
