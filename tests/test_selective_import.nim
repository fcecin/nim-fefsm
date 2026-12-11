## Tests selective imports from `fefsm`.

import std/[os, osproc, strutils, unittest]
from fefsm import
  FsmMachine, FsmNoGuard, FsmNoEffect, notation, build, step, verify, toMermaid, FsmCoverage,
  init, record, missed, `$`, `-->`, `/`, `[]`, entry, path, isSome, machine, implement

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
