## Site data for the verification lab: the door of `examples/e02_door.nim` with
## one injected defect per FsmFindingKind (including Impossible and FinalTriggers).

import std/[sequtils, strutils]
import ./[extract, dump]

declarationsOf("../../examples/e02_door.nim")

type Mistake = enum
  NoFallback
  ContradictoryGuard
  FallbackFirst
  NoTrigger
  OffContract
  NoWayIn
  OutOfTheEnd
  NoWayOut
  NoEnd
  TriggersAtTheEnd

const kindsOf: array[Mistake, seq[FsmFindingKind]] = [
  NoFallback: @[FsmFindingKind.Unhandled],
  ContradictoryGuard: @[FsmFindingKind.Impossible],
  FallbackFirst: @[FsmFindingKind.Shadowed, FsmFindingKind.Unreachable],
  NoTrigger: @[FsmFindingKind.Empty],
  OffContract: @[FsmFindingKind.Undeclared],
  NoWayIn: @[FsmFindingKind.Unreachable],
  OutOfTheEnd: @[FsmFindingKind.FinalExit],
  NoWayOut: @[FsmFindingKind.Trap],
  NoEnd: @[FsmFindingKind.DeadEnd],
  TriggersAtTheEnd: @[FsmFindingKind.FinalTriggers],
]

func mistaken(mistake: Mistake): DoorMachine =
  let final = if mistake == NoEnd: {} else: {Broken}
  DoorMachine.build(initial = Closed, final = final):
    Closed -- Open --> Opened
    if mistake == NoWayOut:
      Opened -- Close --> Opened
    else:
      Opened -- Close --> Closed
    if mistake == FallbackFirst:
      Closed -- Lock --> Closed
    if mistake != NoWayIn:
      Closed -- Lock[HasKey] / {Beep} --> Locked
    if mistake == ContradictoryGuard:
      Closed -- Lock[HasKey, !HasKey] --> Locked
    if mistake == NoWayIn:
      Closed -- Lock --> Closed
    elif mistake != FallbackFirst:
      Closed -- Lock[!HasKey] --> Closed
    Locked -- Unlock[HasKey] / {Beep} --> Closed
    if mistake != NoFallback:
      Locked -- Unlock[!HasKey] --> Locked
    if mistake == NoWayOut:
      {Closed, Locked} -- Kick[Strong] --> Broken
      Closed -- Kick[!Strong] --> Closed
    else:
      {Closed, Opened, Locked} -- Kick[Strong] --> Broken
      {Closed, Opened} -- Kick[!Strong] --> Closed
    Locked -- Kick[!Strong] --> Locked
    if mistake == NoTrigger:
      Opened -- ({Open} - {Open}) --> Closed
    if mistake == OffContract:
      Opened -- Lock --> Opened
      triggers Opened, {Close, Kick}
    if mistake == OutOfTheEnd:
      Broken -- Open --> Opened
    if mistake == TriggersAtTheEnd:
      triggers Broken, {Open}
    Locked.entry / {LightOn}
    Locked.exit / {LightOff}

func contractLines(m: DoorMachine): seq[string] =
  result = m.lines
  for state in Door:
    if m.isDeclared(state):
      result.add("triggers " & $state & ", {" & toSeq(m.triggers(state)).join(", ") & "}")

proc add(d: Docs) =
  let base = doorMachine()
  var list = newJArray()
  for mistake in Mistake:
    let m = mistaken(mistake)
    let kinds = m.verify().mapIt(it.kind)
    doAssert kinds == kindsOf[mistake],
      "mistake " & $mistake & " gave " & $kinds & ", expected " & $kindsOf[mistake]
    let name = "door-" & $mistake
    d.machines[name] = machineJson(m)
    d.machines[name]["diff"] = %diff(base.contractLines, m.contractLines)
    list.add(%*{"key": $mistake, "machine": name})
  let contraSim = DoorMachine.build(initial = Closed, final = {Broken}):
    Closed -- Open --> Opened
    Opened -- Close --> Closed
    Closed -- Lock[Strong, !Strong] --> Locked
    Closed -- Lock --> Closed
    Locked -- Unlock --> Closed
    {Closed, Opened, Locked} -- Kick --> Broken
  d.addMachine("door-contradictory-sim", contraSim, full = false)
  d.extra["mistakes"] = list

when isMainModule:
  let d = newDocs()
  add(d)
  d.write("gverify")
