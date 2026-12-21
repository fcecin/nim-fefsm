## Benchmark comparing `fefsm` `step` against an equivalent hand-written `case`.
## Verifies identical state and effect counts across every (state, trigger, facts)
## combination before timing 20,000,000 steps.

import std/[monotimes, strutils, times]
import fefsm

type
  Door = enum
    Closed
    Opened
    Locked
    Broken

  Act = enum
    Open
    Close
    Lock
    Unlock
    Kick

  Fact = enum
    HasKey
    Strong

  Effect = enum
    Beep
    LightOn
    LightOff

notation(Door, Act, Fact, Effect)

type DoorMachine = FsmMachine[Door, Act, Fact, Effect]

const door = DoorMachine.buildVerified(initial = Closed, final = {Broken}):
  Closed -- Open --> Opened
  Opened -- Close --> Closed
  Closed -- Lock[HasKey] / {Beep} --> Locked
  Closed -- Lock --> Closed
  Locked -- Unlock[HasKey] / {Beep} --> Closed
  Locked -- Unlock --> Locked
  {Closed, Opened, Locked} -- Kick[Strong] --> Broken
  {Closed, Opened, Locked} -- Kick --> Closed
  Locked.entry / {LightOn}
  Locked.exit / {LightOff}

type Hall = ref object
  door: Door
  key, strong: bool
  beeps, lightsOn, lightsOff, ignored: int

proc holds(hall: Hall, fact: Fact): bool {.inline.} =
  case fact
  of HasKey: hall.key
  of Strong: hall.strong

proc runEffect(hall: Hall, effect: Effect) {.inline.} =
  case effect
  of Beep: inc hall.beeps
  of LightOn: inc hall.lightsOn
  of LightOff: inc hall.lightsOff

proc unhandled(hall: Hall, door: Door, act: Act) =
  inc hall.ignored

proc handStep(hall: Hall, act: Act) =
  template enterLocked() =
    hall.door = Locked
    inc hall.lightsOn

  template leaveLocked() =
    inc hall.lightsOff

  case hall.door
  of Closed:
    case act
    of Open: hall.door = Opened
    of Lock:
      if hall.key:
        inc hall.beeps
        enterLocked()
    of Kick:
      hall.door = if hall.strong: Broken else: Closed
    of Close, Unlock:
      inc hall.ignored
  of Opened:
    case act
    of Close: hall.door = Closed
    of Kick:
      hall.door = if hall.strong: Broken else: Closed
    of Open, Lock, Unlock:
      inc hall.ignored
  of Locked:
    case act
    of Unlock:
      leaveLocked()
      if hall.key:
        inc hall.beeps
        hall.door = Closed
      else:
        enterLocked()
    of Kick:
      leaveLocked()
      hall.door = if hall.strong: Broken else: Closed
    of Open, Close, Lock:
      inc hall.ignored
  of Broken:
    inc hall.ignored

func counts(hall: Hall): (Door, int, int, int, int) =
  (hall.door, hall.beeps, hall.lightsOn, hall.lightsOff, hall.ignored)

type Body = proc(hall: Hall, act: Act)

proc checkEachStep(fromMachine, byHand: Body) =
  for key in [false, true]:
    for strong in [false, true]:
      for state in Door:
        for act in Act:
          let a = Hall(door: state, key: key, strong: strong)
          let b = Hall(door: state, key: key, strong: strong)
          fromMachine(a, act)
          byHand(b, act)
          doAssert a.counts == b.counts,
            "mismatch for " & $act & " in " & $state & " (key=" & $key &
              ", strong=" & $strong & ")"

const
  Steps = 20_000_000
  Script = [Lock, Unlock, Open, Close, Lock, Open, Unlock, Kick, Lock, Kick]

proc timed(name: string, body: Body): Hall =
  var best = high(int64)
  for round in 0 ..< 3:
    let hall = Hall(key: true)
    let start = getMonoTime()
    for i in 0 ..< Steps:
      body(hall, Script[i mod Script.len])
    best = min(best, (getMonoTime() - start).inNanoseconds)
    result = hall
  echo name, ": ", formatFloat(best.float / Steps.float, ffDecimal, 1), " ns/step"

let machineBody: Body = proc(hall: Hall, act: Act) =
  discard door.step(hall, hall.door, act)
let handBody: Body = proc(hall: Hall, act: Act) =
  handStep(hall, act)
checkEachStep(machineBody, handBody)
let fromMachine = timed("fefsm step", machineBody)
let byHand = timed("hand-written case", handBody)
doAssert fromMachine.counts == byHand.counts
