## Tests selective imports from `fefsm`.

import std/[options, os, osproc, strutils, unittest]
from fefsm import
  FsmMachine, FsmNoGuard, FsmNoEffect, notation, build, step, verify, toMermaid, FsmCoverage,
  init, add, record, missed, `$`, `-->`, path, machine, implement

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
    # Direct arrows outside of `build` and `machine` take the operators that
    # `notation` declared above, so the import names none of them.
    var mDirect = M.init(initial = X, final = {Z})
    mDirect.add(X -- Go[Fine] --> Z)
    mDirect.add(X -- Go[!Fine] --> Y)
    mDirect.add(Y -- {Go, Back}[!Fine] --> Z)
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
    group active = {Work}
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
  afterGroup active, 100.milliseconds, Timeout

let d = newJobMachine(job(true), JobCtx())
discard d
""",
      )
      let (dsOut, dsCode) = execCmdEx(
        "nim check --hints:off --colors:off " & quoteShell(driveSelFile), workingDir = root
      )
      checkpoint(dsOut)
      check dsCode == 0

      # 4. `drive` names a group across `import nil` + dot, generic, and `typeof` state aliases!
      let regDefFile = dir / "reg_def.nim"
      writeFile(
        regDefFile,
        """
import fefsm
machine fetchReg:
  initial Idle
  final Done
  group waiting = {Busy}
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
  afterGroup waiting, 10.milliseconds, reg_def.FetchRegTrigger.Timeout
drive MGen(c: reg_def.FetchCtx):
  afterGroup waiting, 10.milliseconds, reg_def.FetchRegTrigger.Timeout
drive MTof(c: reg_def.FetchCtx):
  afterGroup waiting, 10.milliseconds, reg_def.FetchRegTrigger.Timeout
""",
      )
      let (okOut, okCode) = execCmdEx(
        "nim check --hints:off --colors:off " & quoteShell(regOkFile), workingDir = root
      )
      checkpoint(okOut)
      check okCode == 0

  test "selective import supports drive macro hygiene, the scheduler handle, and hides internal helpers":
    let root = currentSourcePath().parentDir().parentDir()
    let dir = root / "build" / "selective_minimal"
    createDir(dir)

    when not defined(fefsmNoChronos):
      # 1. Regression: `drive` previously emitted unqualified identifiers for
      #    `FsmScheduler`, `FsmHandoffMode`, `newFsmDriver`, `newFsmSharedMachine`,
      #    `after`, `at`, `afterGroup`, `atGroup`, and `Moment`, breaking callers
      #    using selective `from fefsm/fsm_driver import drive`.
      let selDriveFile = dir / "sel_drive.nim"
      writeFile(
        selDriveFile,
        """
from fefsm import FsmMachine, machine
from fefsm/fsm_driver import drive, start, resume, pause, close, state
import chronos/asyncloop
from chronos/timer import milliseconds, Moment

machine ping:
  initial Idle
  final Done
  group busy = {Wait}
  Idle -- Go --> Wait
  Wait -- Tick --> Done
  Wait -- Timeout --> Done
  triggers Idle, Go
  triggers Wait, {Tick, Timeout}

type PingCtx = ref object
  pausedIn: seq[PingState]
  resumedIn: seq[PingState]
  closedIn: seq[PingState]

drive ping(c: PingCtx):
  activity Wait:
    await Future[void].Raising([CancelledError]).init("wait")
    return PingTrigger.Tick
  after Wait, 5.seconds, Timeout
  atGroup busy, Moment.high, Timeout
  onPause st = c.pausedIn.add(st)
  onResume st = c.resumedIn.add(st)
  onClose st = c.closedIn.add(st)

let ctx = PingCtx()
let d: PingDriver = newPing(ctx)
var f: PingFired
discard f
d.start(PingTrigger.Go)
waitFor d.pause()
doAssert ctx.pausedIn == @[PingState.Wait]
d.resume()
doAssert ctx.resumedIn == @[PingState.Wait]
waitFor d.close()
doAssert ctx.closedIn == @[PingState.Wait]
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

      # 2. `fefsm/fsm_driver` gives the scheduler, so a selective import of its names
      #    is enough. It does not compile the product search of `compose`.
      let schedFile = dir / "sel_sched.nim"
      writeFile(
        schedFile,
        """
from fefsm/fsm_driver import FsmScheduler, new, cascade, limit, `limit=`, livelocks

let s = FsmScheduler.new(limit = 8)
var ran = 0
s.cascade:
  inc ran
s.limit = 9
doAssert ran == 1 and s.limit == 9 and s.livelocks == 0
""",
      )
      let (scOut, scCode) = execCmdEx(
        "nim c -r --hint:all:off --hint:Processing:on --processing:filenames --colors:off --outdir:" &
          quoteShell(dir / "bin") & " --nimcache:" & quoteShell(dir / "cache_sel_sched") &
          " " & quoteShell(schedFile),
        workingDir = root,
      )
      checkpoint(scOut)
      check:
        scCode == 0
        "circuit.nim" in scOut # The names of the modules are in the output.
        "fsm_composition" notin scOut

    # 3. `import fefsm` gives the model types, and none of the rest of `fsm_erasure`,
    #    no symbol of `std/options`, no internal macro helper and no operator for
    #    the enums of other code.
    let rootFile = dir / "sel_root.nim"
    writeFile(
      rootFile,
      """
import fefsm

machine leakCheck:
  initial A
  final B
  group r = {A}
  A -- Go --> B
  triggers A, Go

static:
  doAssert declared(FsmModel) and declared(FsmModelTransition) and declared(FsmModelGroup)
  doAssert declared(toModel) and declared(validateModel) and declared(checkModel)
  doAssert declared(guardLimitProblem) and declared(FsmMachine) and declared(verify)
  doAssert toModel(leakCheck).groups.len == 1 and checkModel(toModel(leakCheck)).len == 0
  doAssert not declared(FsmBits) and not declared(toBits) and not declared(members)
  doAssert not declared(isEmpty) and not declared(stepEffects)
  doAssert not declared(startEffectsOf) and not declared(isSatisfiable)
  doAssert not declared(isTransitionSatisfiable) and not declared(allValidFactsCovered)
  doAssert not declared(effectIndex) and not declared(triggerIndex)
  doAssert not compiles(toModel(leakCheck).final + toModel(leakCheck).final)
  doAssert not declared(Option) and not declared(isSome) and not declared(some)
  doAssert not declared(entry) and not declared(exit) and not declared(`!`)
  doAssert not declared(lineDiff) and not compiles(diff(@["a"], @["b"]))
  doAssert not declared(fefsmCheckBinding) and not declared(fefsmGroups)
  doAssert not declared(FsmRegion) and not declared(addRegion)
""",
    )
    let (rootOut, rootCode) = execCmdEx(
      "nim check --hints:off --colors:off " & quoteShell(rootFile), workingDir = root
    )
    checkpoint(rootOut)
    check rootCode == 0

    # 4. No module gives an internal macro helper, and `fefsm/fsm_driver` gives no
    #    transport or socket type of `chronos`.
    let leakFile = dir / "sel_noleak.nim"
    let leakImports =
      when defined(fefsmNoChronos):
        "import fefsm, fefsm/fsm_composition"
      else:
        "import fefsm, fefsm/fsm_driver"
    let leakExtra =
      when defined(fefsmNoChronos):
        ""
      else:
        "  doAssert not compiles(FsmLiveBox[int])\n" &
          "  doAssert not compiles(fefsmLiveCtxBox)\n" &
          "  doAssert not compiles(StreamServer)\n" &
          "  doAssert not compiles(TransportAddress)\n" &
          "  doAssert declared(FsmLivelock) and declared(FsmDriverPhase)\n" &
          "  doAssert not declared(FsmSchedulerJob) and not declared(newFsmScheduler)\n" &
          "  doAssert not declared(drain) and not declared(abortGen)\n" &
          "  doAssert not declared(hold) and not declared(release)\n" &
          "  doAssert not declared(FsmCircuit) and not declared(compose)\n" &
          "  doAssert not declared(beginPause) and not declared(pruneEnding)\n" &
          "  doAssert not declared(stop) and not declared(afterRegion)\n"
    writeFile(
      leakFile,
      leakImports &
        """

machine leakCheck:
  initial A
  final B
  group r = {A}
  A -- Go --> B
  triggers A, Go

static:
  doAssert not compiles(fefsmRefuse)
  doAssert not compiles(fefsmNoValue)
  doAssert not compiles(fefsmGuardTerm)
  doAssert not compiles(fefsmGuardLabel)
  doAssert not compiles(fefsmEffectSet)
""" & leakExtra,
    )
    let (lkOut, lkCode) = execCmdEx(
      "nim check --hints:off --colors:off " & quoteShell(leakFile), workingDir = root
    )
    checkpoint(lkOut)
    check lkCode == 0
