## A lockable door demonstrating manual enums, event payloads, positive and
## negated guards, state entry/exit effects, unhandled events, shortest paths,
## and verification findings.

import std/options, fefsm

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
    HasKey ## The person holds the key.
    Strong ## The kick is strong enough to break the door.

  Effect = enum
    Beep ## Transition effect (reads the event payload).
    LightOn ## State entry effect (event-free).
    LightOff ## State exit effect (event-free).

notation(Door, Act, Fact, Effect)

type DoorMachine = FsmMachine[Door, Act, Fact, Effect]

func doorMachine(): DoorMachine =
  DoorMachine.build(initial = Closed, final = {Broken}):
    Closed -- Open --> Opened
    Opened -- Close --> Closed
    Closed -- Lock[HasKey] / {Beep} --> Locked
    Closed -- Lock[!HasKey] --> Closed
    Locked -- Unlock[HasKey] / {Beep} --> Closed
    Locked -- Unlock[!HasKey] --> Locked
    {Closed, Opened, Locked} -- Kick[Strong] --> Broken
    {Closed, Opened} -- Kick[!Strong] --> Closed
    Locked -- Kick[!Strong] --> Locked
    Locked.entry / {LightOn}
    Locked.exit / {LightOff}

const door = verified(doorMachine())

type
  Hall = ref object ## Context holding one door and the list of keyholders.
    door: Door
    keys: seq[string]
    strong: bool

  Attempt = object ## Event carrying the trigger and who attempted it.
    trigger: Act
    who: string

proc holds(hall: Hall, fact: Fact, attempt: Attempt): bool =
  case fact
  of HasKey:
    attempt.who in hall.keys
  of Strong:
    hall.strong

proc runEffect(hall: Hall, effect: Effect, attempt: Attempt) =
  ## Transition effects receive the triggering event.
  case effect
  of Beep:
    echo "  beep for ", attempt.who
  of LightOn, LightOff:
    discard

proc runEffect(hall: Hall, effect: Effect) =
  ## State and start effects do not receive an event.
  case effect
  of LightOn:
    echo "  lock light on"
  of LightOff:
    echo "  lock light off"
  of Beep:
    discard

proc unhandled(hall: Hall, door: Door, attempt: Attempt) =
  ## Observer for events with no matching transition. State does not change.
  echo "  ", attempt.trigger, " does nothing when the door is ", door

let hall = Hall(keys: @["ana"], door: door.initial)
for (act, who) in [
  (Lock, "ana"),
  (Open, "bo"),
  (Unlock, "bo"),
  (Kick, "bo"),
  (Unlock, "ana"),
  (Open, "bo"),
]:
  echo door.step(hall, hall.door, Attempt(trigger: act, who: who))
hall.strong = true
echo door.step(hall, hall.door, Attempt(trigger: Kick, who: "cy"))
echo "the door is ", hall.door

echo "-- shortest path to Broken"
for hop in door.path(Broken).get():
  echo hop

echo "-- door with two bugs"
# Missing Unlock without key, and a transition leaving final state Broken.
let buggy = DoorMachine.build(initial = Closed, final = {Broken}):
  Closed -- Open --> Opened
  Opened -- Close --> Closed
  Closed -- Lock[HasKey] / {Beep} --> Locked
  Closed -- Lock[!HasKey] --> Closed
  Locked -- Unlock[HasKey] / {Beep} --> Closed
  {Closed, Opened, Locked} -- Kick[Strong] --> Broken
  {Closed, Opened} -- Kick[!Strong] --> Closed
  Locked -- Kick[!Strong] --> Locked
  Broken -- Open --> Opened
  Locked.entry / {LightOn}
  Locked.exit / {LightOff}

doAssert diff(door, buggy) ==
  @["- Locked -- Unlock[!HasKey] --> Locked", "+ Broken -- Open --> Opened"]
echo buggy.verify()
