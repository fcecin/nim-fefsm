## Tests selective imports from `fefsm`.

import std/[os, osproc, strutils, unittest]
from fefsm import
  FsmMachine, FsmNoGuard, FsmNoEffect, notation, build, step, verify, toMermaid, FsmCoverage,
  init, add, record, missed, `$`, `-->`, `/`, `[]`, `!`, `not`, entry, path, isSome, machine, implement

type
  A = enum X, Y, Z
  B = enum Go, Back
  G = enum Fine
  E = enum Fx

notation(A, B, G, E)
type
  M = FsmMachine[A, B, G, E]
  C = ref object
    state: A
    ran: int

proc holds(c: C, guard: G): bool = true
proc runEffect(c: C, effect: E) = inc c.ran

machine lamp:
  initial Off
  final Broken
  effects Glow
  Off -- Push[Wired] / {Glow} --> On
  Off -- Push[!Wired] --> Off
  On -- Push --> Broken
  triggers Off, {Push}
  triggers On, {Push}

type Room = ref object
  lamp: LampState
  wired: bool
  glows: int

implement lamp(room: Room):
  guard Wired = room.wired
  effect Glow = inc room.glows

suite "Selective import":
  test "selective import supports manual build, step, verify, render, and coverage":
    let m = M.build(initial = X, final = {Z}, ambient = {Back}):
      X -- Go[Fine] / {Fx} --> Y
      X -- Go --> X
      {X, Y} -- Back --> X
      Y -- Go --> Z
      Y.entry / {Fx}
    # Regression: direct UML `[]` with `!` / `not` outside `build`/`machine` must work
    # under selective imports without needing any internal `fefsmGuardTerm` import.
    var mDirect = M.init(initial = X, final = {Z})
    mDirect.add(X -- Go[Fine] --> Z)
    mDirect.add(X -- Go[!Fine] --> Y)
    mDirect.add(Y -- {Go, Back}[not Fine] --> Z)
    mDirect.add(Y -- {Go, Back}[Fine] --> Z)
    check mDirect.verify().len == 0
    let c = C()
    var cover = FsmCoverage[A, B].init(m)
    cover.record(m.step(c, c.state, Go))
    check:
      c.state == Y
      c.ran == 2
      m.verify().len == 0
      cover.missed(m).len == 4
      m.path(Z).isSome()

  test "selective import supports machine and implement blocks":
    let room = Room(wired: true)
    discard lamp.step(room, room.lamp, LampTrigger.Push)
    check:
      room.lamp == LampState.On
      room.glows == 1

  test "minimal selective import supports newFsmDriver without FsmNoGuard/FsmNoEffect and formats verified errors":
    let root = currentSourcePath().parentDir().parentDir()
    let dir = root / "build" / "selective_minimal"
    createDir(dir)

    when not defined(fefsmNoChronos):
      # 1. newFsmDriver on a guardless/effectless machine without importing FsmNoGuard/FsmNoEffect
      let drvFile = dir / "min_driver.nim"
      writeFile(
        drvFile,
        """
from fefsm import FsmMachine, machine
import fefsm/fsm_driver

machine tiny:
  initial A
  final B
  A -- Go --> B
  triggers A, Go

type C = ref object
let d = newFsmDriver(tiny, C(), TinyTrigger)
d.start()
doAssert d.state == TinyState.A
""",
      )
      let (drvOut, drvCode) = execCmdEx(
        "nim check --hints:off --colors:off " & quoteShell(drvFile), workingDir = root
      )
      checkpoint(drvOut)
      check drvCode == 0

    # 2. verified under selective import without `$` prints formatted finding text, NOT raw object dump!
    let verFile = dir / "min_verified.nim"
    writeFile(
      verFile,
      """
from fefsm import FsmMachine, FsmNoGuard, FsmNoEffect, notation, build, verified, `-->`

type
  S = enum A, B
  T = enum Go
notation(S, T, FsmNoGuard, FsmNoEffect)

const bad = FsmMachine[S, T, FsmNoGuard, FsmNoEffect].build(initial = A, final = {B}):
  triggers A, Go
verified(bad)
""",
    )
    let (verOut, verCode) = execCmdEx(
      "nim check --hints:off --colors:off " & quoteShell(verFile), workingDir = root
    )
    checkpoint(verOut)
    check:
      verCode != 0
      "unhandled: state A accepts Go" in verOut
      "(kind:" notin verOut

    when not defined(fefsmNoChronos):
      # 3. `drive` on a parameterized machine type under selective import works without importing `machineOf`!
      let driveSelFile = dir / "min_drive_type.nim"
      writeFile(
        driveSelFile,
        """
from fefsm import FsmMachine, machine
import fefsm/fsm_driver

machine job(retry: bool):
  initial Idle
  final Done
  if retry:
    region active = {Work}
  Idle -- Go --> Work
  Work -- Finish --> Done
  if retry:
    Work -- Timeout --> Done
  triggers Idle, Go
  if retry:
    triggers Work, {Finish, Timeout}
  else:
    triggers Work, Finish

type JobCtx = ref object
drive JobMachine(j: JobCtx):
  activity Work:
    await sleepAsync(1.milliseconds)
    return JobTrigger.Finish
  after active, 100.milliseconds, Timeout

let d = newJobMachine(job(true), JobCtx())
discard d
""",
      )
      let (dsOut, dsCode) = execCmdEx(
        "nim check --hints:off --colors:off " & quoteShell(driveSelFile), workingDir = root
      )
      checkpoint(dsOut)
      check dsCode == 0

      # 4. `drive` resolves region metadata across `import nil` + dot, generic, and `typeof` state aliases!
      let regDefFile = dir / "reg_def.nim"
      writeFile(
        regDefFile,
        """
import fefsm
machine fetchReg:
  initial Idle
  final Done
  region waiting = {Busy}
  Idle -- Go --> Busy
  Busy -- Timeout --> Done
  triggers Idle, Go
  triggers Busy, Timeout
type FetchCtx* = ref object
""",
      )
      let regOkFile = dir / "reg_ok.nim"
      writeFile(
        regOkFile,
        """
from ./reg_def import nil
from fefsm import nil
import fefsm/fsm_driver

type
  DotAlias = reg_def.FetchRegState
  GenAlias[T] = reg_def.FetchRegState
  TypeofAlias = typeof(reg_def.FetchRegState.Idle)
  MDot = fefsm.FsmMachine[DotAlias, reg_def.FetchRegTrigger, fefsm.FsmNoGuard, fefsm.FsmNoEffect]
  MGen = fefsm.FsmMachine[GenAlias[int], reg_def.FetchRegTrigger, fefsm.FsmNoGuard, fefsm.FsmNoEffect]
  MTof = fefsm.FsmMachine[TypeofAlias, reg_def.FetchRegTrigger, fefsm.FsmNoGuard, fefsm.FsmNoEffect]

drive MDot(c: reg_def.FetchCtx):
  after waiting, 10.milliseconds, reg_def.FetchRegTrigger.Timeout
drive MGen(c: reg_def.FetchCtx):
  after waiting, 10.milliseconds, reg_def.FetchRegTrigger.Timeout
drive MTof(c: reg_def.FetchCtx):
  after waiting, 10.milliseconds, reg_def.FetchRegTrigger.Timeout
""",
      )
      let (okOut, okCode) = execCmdEx(
        "nim check --hints:off --colors:off " & quoteShell(regOkFile), workingDir = root
      )
      checkpoint(okOut)
      check okCode == 0

      let regBadFile = dir / "reg_bad.nim"
      writeFile(
        regBadFile,
        """
from ./reg_def import nil
from fefsm import nil
import fefsm/fsm_driver

type
  DotAlias = reg_def.FetchRegState
  MDot = fefsm.FsmMachine[DotAlias, reg_def.FetchRegTrigger, fefsm.FsmNoGuard, fefsm.FsmNoEffect]

drive MDot(c: reg_def.FetchCtx):
  after "bogus", 10.milliseconds, reg_def.FetchRegTrigger.Timeout
""",
      )
      let (badOut, badCode) = execCmdEx(
        "nim check --hints:off --colors:off " & quoteShell(regBadFile), workingDir = root
      )
      checkpoint(badOut)
      check:
        badCode != 0
        "unknown region `bogus`" in badOut

  test "selective import supports drive macro hygiene, pure fsm_scheduler, and hides internal helpers":
    let root = currentSourcePath().parentDir().parentDir()
    let dir = root / "build" / "selective_minimal"
    createDir(dir)

    when not defined(fefsmNoChronos):
      # 1. Regression: `drive` previously emitted unqualified identifiers for
      #    `FsmScheduler`, `FsmHandoffMode`, `newFsmDriver`, `newFsmSharedMachine`,
      #    `after`, `at`, `afterRegion`, `atRegion`, and `Moment`, breaking callers
      #    using selective `from fefsm/fsm_driver import drive`.
      let selDriveFile = dir / "sel_drive.nim"
      writeFile(
        selDriveFile,
        """
from fefsm import FsmMachine, machine
from fefsm/fsm_driver import drive, start, stop, state
import chronos/asyncloop
from chronos/timer import milliseconds, Moment

machine ping:
  initial Idle
  final Done
  region busy = {Wait}
  Idle -- Go --> Wait
  Wait -- Tick --> Done
  Wait -- Timeout --> Done
  triggers Idle, Go
  triggers Wait, {Tick, Timeout}

type PingCtx = ref object
  stoppedIn: seq[PingState]
  resumedIn: seq[PingState]

drive ping(c: PingCtx):
  activity Wait:
    await Future[void].Raising([CancelledError]).init("wait")
    return PingTrigger.Tick
  after Wait, 5.seconds, Timeout
  at busy, Moment.high, Timeout
  onStop st = c.stoppedIn.add(st)
  onResume st = c.resumedIn.add(st)

let ctx = PingCtx()
let d: PingDriver = newPing(ctx)
var f: PingFired
discard f
d.start(PingTrigger.Go)
waitFor d.stop()
doAssert ctx.stoppedIn == @[PingState.Wait]
d.start()
doAssert ctx.resumedIn == @[PingState.Wait]
waitFor d.stop()
""",
      )
      let (sdOut, sdCode) = execCmdEx(
        "nim c -r --hints:off --colors:off --outdir:" & quoteShell(dir / "bin") &
          " --nimcache:" & quoteShell(dir / "cache_sel_drive") & " " & quoteShell(selDriveFile),
        workingDir = root,
      )
      checkpoint(sdOut)
      check sdCode == 0

      # 1b. Regression: `drive` previously guarded `FooDriver`/`FooFired` aliases with
      #     `when not declared(...)`, so importing another module that exported a same-named
      #     type silently suppressed emitting the local module's `FooDriver`/`FooFired`.
      let aliasOther = dir / "alias_other.nim"
      writeFile(
        aliasOther,
        """
type
  OtherPingDriver* = int
  OtherPingFired* = int
""",
      )
      let aliasLocal = dir / "alias_local.nim"
      writeFile(
        aliasLocal,
        """
import fefsm
import fefsm/fsm_driver
import ./alias_other

machine otherPing:
  initial Idle
  final Done
  Idle -- Go --> Done
  triggers Idle, Go

type Ctx = ref object

drive otherPing(c: Ctx):
  discard

static:
  doAssert alias_local.OtherPingDriver is FsmDriver[
    OtherPingState, OtherPingTrigger, FsmNoGuard, FsmNoEffect, Ctx, OtherPingTrigger
  ]
  doAssert alias_local.OtherPingFired is FsmFiredTransition[
    OtherPingState, OtherPingTrigger, FsmNoGuard, FsmNoEffect
  ]
""",
      )
      let (alOut, alCode) = execCmdEx(
        "nim check --hints:off --colors:off " & quoteShell(aliasLocal), workingDir = root
      )
      checkpoint(alOut)
      check alCode == 0

    # 2. Pure-Nim `fefsm/fsm_scheduler` has zero Chronos dependency and runs `cascade` hygienically.
    let schedFile = dir / "sel_sched.nim"
    writeFile(
      schedFile,
      """
from fefsm/fsm_scheduler import FsmScheduler, new, cascade

let s = FsmScheduler.new()
var ran = 0
s.cascade:
  inc ran
doAssert ran == 1
""",
    )
    let (scOut, scCode) = execCmdEx(
      "nim c -r --hints:off --colors:off --outdir:" & quoteShell(dir / "bin") &
        " --nimcache:" & quoteShell(dir / "cache_sel_sched") & " " & quoteShell(schedFile),
      workingDir = root,
    )
    checkpoint(scOut)
    check scCode == 0

    # 3. Regression: internal macro helpers (`fefsmRegions`, `fefsmRefuse`,
    #    `fefsmNoValue`, `fefsmGuardTerm`, `fefsmGuardLabel`, `fefsmEffectSet`,
    #    `FsmLiveBox`, `fefsmHasDeclaredRegion`) previously leaked into public modules,
    #    and `fefsm/fsm_driver` previously re-exported all of `chronos` (including
    #    transport/socket types like `StreamServer` and `TransportAddress`).
    let leakFile = dir / "sel_noleak.nim"
    let leakImports =
      when defined(fefsmNoChronos):
        "import fefsm, fefsm/fsm_scheduler"
      else:
        "import fefsm, fefsm/fsm_driver"
    let leakExtra =
      when defined(fefsmNoChronos):
        ""
      else:
        "  doAssert not compiles(FsmLiveBox[int])\n" &
          "  doAssert not compiles(fefsmLiveCtxBox)\n" &
          "  doAssert not compiles(StreamServer)\n" &
          "  doAssert not compiles(TransportAddress)\n"
    writeFile(
      leakFile,
      leakImports &
        """

machine leakCheck:
  initial A
  final B
  region r = {A}
  A -- Go --> B
  triggers A, Go

static:
  doAssert not compiles(fefsmRegions)
  doAssert not compiles(fefsmRefuse)
  doAssert not compiles(fefsmNoValue)
  doAssert not compiles(fefsmGuardTerm)
  doAssert not compiles(fefsmGuardLabel)
  doAssert not compiles(fefsmEffectSet)
  doAssert not compiles(fefsmHasDeclaredRegion(LeakCheckState, "r"))
""" & leakExtra,
    )
    let (lkOut, lkCode) = execCmdEx(
      "nim check --hints:off --colors:off " & quoteShell(leakFile), workingDir = root
    )
    checkpoint(lkOut)
    check lkCode == 0
