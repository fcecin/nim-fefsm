## Tests that exported modules, types, constants, and internal macro helpers
## of `fefsm` do not collide with common application identifiers or module names.

import std/[os, osproc, unittest]
import fefsm, fefsm/fsm_composition
when defined(fefsmNoChronos):
  import fefsm/fsm_scheduler
else:
  import fefsm/fsm_driver

# Top-level variables sharing common module names must NOT collide with
# `fefsm/fsm_*` imports!
let
  driver = 1
  implementation = 2
  core = 3
  render = 4
  coverage = 5
  composition = 6

# Common bare type names must NOT collide with `Fsm*` types!
type
  Driver = ref object
    id: int
  Scheduler = ref object
    tick: int
  Machine = object
    name: string
  Region = object
    zone: string
  Bits = uint64
  Circuit = object
    hops: int
  Wire = object
    bytes: seq[byte]
  Product = object
    sku: string
  Finding = object
    msg: string
  Coverage = object
    pct: float
  Transition = object
    ms: int
  HandoffMode = enum
    Fast, Slow

  RelayState = enum
    Idle
    Miss
    Fired
    Hop
    View
    Label
    Source
    Origin
    Layout
    Done

  RelayTrigger = enum
    Go
    MissTrigger
    Rename

proc newDriver(url: string): Driver = Driver(id: url.len)
func refuse(a, b: string): string = a & ":" & b
func noValue(x: int): int = x + 1

notation(RelayState, RelayTrigger, FsmNoGuard, FsmNoEffect)

type RelayMachine = FsmMachine[RelayState, RelayTrigger, FsmNoGuard, FsmNoEffect]

suite "Namespace hygiene":
  test "common words like Miss, Fired, Hop, View, Label, Source, Origin, Layout work unshadowed":
    let m = RelayMachine.build(initial = Idle, final = {Done}):
      Idle -- Go --> Miss
      Miss -- Go --> Fired
      Fired -- Go --> Hop
      Hop -- Go --> View
      View -- Go --> Label
      Label -- Go --> Source
      Source -- Go --> Origin
      Origin -- Go --> Layout
      Layout -- Go --> Done
    check m.verify().len == 0
    check m.path(Done).get().len == 9

  test "top-level module names, bare type names, and refuse/noValue/newDriver do not collide":
    let d = newDriver("postgres://")
    let s = Scheduler(tick: 1)
    let m = Machine(name: "app")
    let r = Region(zone: "eu")
    let b: Bits = 0xff'u64
    let c = Circuit(hops: 3)
    let w = Wire(bytes: @[1'u8])
    let p = Product(sku: "x")
    let f = Finding(msg: "ok")
    let cov = Coverage(pct: 99.5)
    let tr = Transition(ms: 10)
    let hm = Fast
    check:
      driver + implementation + core + render + coverage + composition == 21
      d.id == 11
      s.tick == 1
      m.name == "app"
      r.zone == "eu"
      b == 0xff'u64
      c.hops == 3
      w.bytes.len == 1
      p.sku == "x"
      f.msg == "ok"
      cov.pct > 99.0
      tr.ms == 10
      hm == Fast
      refuse("size", "too large") == "size:too large"
      noValue(41) == 42
      FsmCircuit().parts.len == 0
      not FsmScheduler.new().isNil

  test "cross-module external types named Driver, Region, Bits, Circuit, Scheduler do not clash with fefsm":
    let root = currentSourcePath().parentDir().parentDir()
    let dir = root / "build" / "namespace_clash"
    createDir(dir)
    writeFile(
      dir / "driver.nim",
      """
type
  Driver* = ref object
    id*: int
  Region* = object
    tag*: string
  Bits* = uint64
  Circuit* = object
    id*: int
  Wire* = object
    id*: int
  Scheduler* = ref object
    n*: int
proc newDriver*(x: int): Driver = Driver(id: x)
func refuse*(a, b: string): string = a & b
""",
    )
    let driverImport =
      when defined(fefsmNoChronos):
        "import fefsm, fefsm/fsm_scheduler, fefsm/fsm_composition\n"
      else:
        "import fefsm, fefsm/fsm_driver, fefsm/fsm_composition\n"
    writeFile(
      dir / "caller.nim",
      driverImport &
        """
import ./driver

let extD: Driver = driver.newDriver(7)
let extR = Region(tag: "west")
let extB: Bits = 3'u64
let extC = Circuit(id: 1)
let extW = Wire(id: 2)
let extS = Scheduler(n: 9)
let fsmS = FsmScheduler.new()
doAssert extD.id == 7 and extR.tag == "west" and extB == 3'u64
doAssert extC.id == 1 and extW.id == 2 and extS.n == 9 and not fsmS.isNil
doAssert refuse("a", "b") == "ab"
""",
    )
    let (output, code) = execCmdEx(
      "nim c -r --hints:off --outdir:" & quoteShell(dir / "bin") &
        " --nimcache:" & quoteShell(dir / "cache") & " " &
        quoteShell(dir / "caller.nim"),
      workingDir = root,
    )
    checkpoint(output)
    check code == 0
