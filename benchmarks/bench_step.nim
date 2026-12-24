## Benchmark suite for `fefsm` `step` across small, real-world, and wide machines.
## Measures and subtracts the common harness loop + closure overhead (`empty body`)
## so ratios reflect actual dispatch work rather than shared benchmark overhead.
##
## Workloads:
##   1. `door (script)`   — 4 states, 5 triggers, 2 guards, 3 effects, 0 groups, 12 rows (fixed 10-step cycle)
##   2. `door (used)`     — same script with `fired.rank` + `fired.target` consumed by a checksum
##   3. `door (random)`   — 65,536 fixed-seed pseudo-random triggers and guard flips
##   4. `delivery`        — `tests/delivery/delivery_machine.nim` Preferred config (13 states, 33 triggers,
##                          5 guards, 12 effects, 1 group, 50 rows, `DeliveryEvent` payload)
##   5. `wide (first/last)` — 50 states, 200 rows, 64 triggers, 64 effects, 2 nested groups
##                          (first row hit vs 10th/last row hit)

import std/[monotimes, options, random, strutils, times]
import fefsm
import ../tests/delivery/delivery_machine as dm

# --- 1. Door (4 states, 12 rows, 0 groups) --------------------------------------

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

  DoorMachine = FsmMachine[Door, Act, Fact, Effect]

const door = verified(DoorMachine.build(initial = Closed, final = {Broken}) do:
  Closed -- Open --> Opened
  Opened -- Close --> Closed
  Closed -- Lock[HasKey] / {Beep} --> Locked
  Closed -- Lock --> Closed
  Locked -- Unlock[HasKey] / {Beep} --> Closed
  Locked -- Unlock --> Locked
  {Closed, Opened, Locked} -- Kick[Strong] --> Broken
  {Closed, Opened, Locked} -- Kick --> Closed
  Locked.entry / {LightOn}
  Locked.exit / {LightOff})

type Hall = ref object
  door: Door
  key, strong: bool
  beeps, lightsOn, lightsOff, ignored, sink: int

proc holds(hall: Hall, fact: Fact): bool {.inline.} =
  case fact
  of HasKey: hall.key
  of Strong: hall.strong

proc runEffect(hall: Hall, effect: Effect) {.inline.} =
  case effect
  of Beep: inc hall.beeps
  of LightOn: inc hall.lightsOn
  of LightOff: inc hall.lightsOff

proc unhandled(hall: Hall, door: Door, act: Act) {.inline.} =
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

# --- 2. Delivery (Preferred, 13 states, 33 triggers, 5 guards, 12 effects, 1 group)

const deliveryMach = dm.deliveryMachine(
  dm.AnonymityLevel.Preferred,
  {dm.DeliveryState.Mix, dm.DeliveryState.Relay, dm.DeliveryState.Lightpush},
  resend = true,
).get()

type DelivCtx = ref object
  state: dm.DeliveryState
  guards: set[dm.Guard]
  effects, ignored: int

proc holds(c: DelivCtx, g: dm.Guard): bool {.inline.} =
  g in c.guards

proc runEffect(c: DelivCtx, e: dm.Effect) {.inline.} =
  inc c.effects

proc unhandled(c: DelivCtx, s: dm.DeliveryState, ev: dm.DeliveryEvent) {.inline.} =
  inc c.ignored

# --- 3. Wide (50 states, 200 rows, 64 triggers, 64 effects, 2 nested groups) ----

type
  WideState = enum
    WS0, WS1, WS2, WS3, WS4, WS5, WS6, WS7, WS8, WS9,
    WS10, WS11, WS12, WS13, WS14, WS15, WS16, WS17, WS18, WS19,
    WS20, WS21, WS22, WS23, WS24, WS25, WS26, WS27, WS28, WS29,
    WS30, WS31, WS32, WS33, WS34, WS35, WS36, WS37, WS38, WS39,
    WS40, WS41, WS42, WS43, WS44, WS45, WS46, WS47, WS48, WS49

  WideTrigger = enum
    WT0, WT1, WT2, WT3, WT4, WT5, WT6, WT7, WT8, WT9,
    WT10, WT11, WT12, WT13, WT14, WT15, WT16, WT17, WT18, WT19,
    WT20, WT21, WT22, WT23, WT24, WT25, WT26, WT27, WT28, WT29,
    WT30, WT31, WT32, WT33, WT34, WT35, WT36, WT37, WT38, WT39,
    WT40, WT41, WT42, WT43, WT44, WT45, WT46, WT47, WT48, WT49,
    WT50, WT51, WT52, WT53, WT54, WT55, WT56, WT57, WT58, WT59,
    WT60, WT61, WT62, WT63

  WideEffect = enum
    WE0, WE1, WE2, WE3, WE4, WE5, WE6, WE7, WE8, WE9,
    WE10, WE11, WE12, WE13, WE14, WE15, WE16, WE17, WE18, WE19,
    WE20, WE21, WE22, WE23, WE24, WE25, WE26, WE27, WE28, WE29,
    WE30, WE31, WE32, WE33, WE34, WE35, WE36, WE37, WE38, WE39,
    WE40, WE41, WE42, WE43, WE44, WE45, WE46, WE47, WE48, WE49,
    WE50, WE51, WE52, WE53, WE54, WE55, WE56, WE57, WE58, WE59,
    WE60, WE61, WE62, WE63

  WideMachine = FsmMachine[WideState, WideTrigger, FsmNoGuard, WideEffect]

func buildWideMachine(): WideMachine =
  result = WideMachine.init(initial = WS0, final = {WS49})
  result.addGroup("outer", {WS1 .. WS30}, entries = {WE0}, exits = {WE1})
  result.addGroup("inner", {WS1 .. WS10}, entries = {WE2}, exits = {WE3})
  # WS1 and WS2 each have 10 rows (first row = WT0, last/10th row = WT9) crossing/staying in groups.
  for s in [WS1, WS2]:
    let other = if s == WS1: WS2 else: WS1
    var trigs: set[WideTrigger]
    for k in 0 ..< 10:
      let t = WideTrigger(k)
      trigs.incl(t)
      result.addAt(
        [
          FsmTransition[WideState, WideTrigger, FsmNoGuard, WideEffect](
            source: s,
            triggers: {t},
            target: other,
            effects: {WideEffect(k * 6)},
          )
        ],
        FsmCodeOrigin(file: "bench_step.nim", line: k + 1),
      )
    result.setTriggers(s, trigs)
  # Fill remaining 180 rows across 47 non-final states (WS0, WS3..WS48) -> 200 total rows.
  var rows = 20
  var nonHotIdx = 0
  for sOrd in 0 .. 48:
    let s = WideState(sOrd)
    if s in {WS1, WS2}:
      continue
    # 39 states * 4 rows + 8 states * 3 rows = 156 + 24 = 180 rows (+ 20 = 200).
    let count = if nonHotIdx < 39: 4 else: 3
    inc nonHotIdx
    var trigs: set[WideTrigger]
    for k in 0 ..< count:
      let t = WideTrigger((sOrd + k) mod 64)
      trigs.incl(t)
      result.addAt(
        [
          FsmTransition[WideState, WideTrigger, FsmNoGuard, WideEffect](
            source: s,
            triggers: {t},
            target: WideState(sOrd + 1),
            effects: {WideEffect((sOrd + k) mod 64)},
          )
        ],
        FsmCodeOrigin(file: "bench_step.nim", line: 100 + rows),
      )
      inc rows
    result.setTriggers(s, trigs)
  doAssert result.totalTransitions() == 200

const wideMach = buildWideMachine()

type WideCtx = ref object
  state: WideState
  effects: int

proc runEffect(c: WideCtx, e: WideEffect) {.inline.} =
  inc c.effects

# --- Timing helpers -------------------------------------------------------------

const
  Steps = 10_000_000
  Script = [Lock, Unlock, Open, Close, Lock, Open, Unlock, Kick, Lock, Kick]
  RandMask = 65_535

type
  DoorInput = object
    act: Act
    key: bool
    strong: bool

  DelivInput = object
    pick: int ## Random index into the triggers accepted by the current state.
    guards: set[dm.Guard]

proc fmtNs(ns: float): string =
  formatFloat(ns, ffDecimal, 2)

proc timedScript(body: Body): tuple[ns: float, hall: Hall] =
  var best = high(int64)
  for _ in 0 ..< 3:
    let hall = Hall(key: true)
    let start = getMonoTime()
    for i in 0 ..< Steps:
      body(hall, Script[i mod Script.len])
    best = min(best, (getMonoTime() - start).inNanoseconds)
    result.hall = hall
  result.ns = best.float / Steps.float

proc timedRandomDoor(inputs: seq[DoorInput], body: Body): tuple[ns: float, hall: Hall] =
  var best = high(int64)
  for _ in 0 ..< 3:
    let hall = Hall()
    let start = getMonoTime()
    for i in 0 ..< Steps:
      let inp = inputs[i and RandMask]
      hall.key = inp.key
      hall.strong = inp.strong
      body(hall, inp.act)
      if hall.door == Broken:
        hall.door = Closed
    best = min(best, (getMonoTime() - start).inNanoseconds)
    result.hall = hall
  result.ns = best.float / Steps.float

proc main() =
  let emptyBody: Body = proc(hall: Hall, act: Act) =
    discard
  let machineBody: Body = proc(hall: Hall, act: Act) =
    discard door.step(hall, hall.door, act)
  let usedBody: Body = proc(hall: Hall, act: Act) =
    let fired = door.step(hall, hall.door, act)
    hall.sink += fired.rank + ord(fired.target)
  let handBody: Body = proc(hall: Hall, act: Act) =
    handStep(hall, act)

  checkEachStep(machineBody, handBody)

  # Precompute fixed-seed random inputs for door and delivery.
  var rng = initRand(20261224)
  var doorInputs = newSeq[DoorInput](RandMask + 1)
  for i in 0 .. RandMask:
    doorInputs[i] = DoorInput(
      act: Act(rng.rand(Act.high.ord)),
      key: rng.rand(1) == 1,
      strong: rng.rand(7) == 0,
    )

  var delivTable: array[dm.DeliveryState, array[64, dm.DeliveryEvent]]
  for s in dm.DeliveryState:
    var ts: seq[dm.Trigger]
    for t in deliveryMach.accepts(s):
      ts.add(t)
    if ts.len > 0:
      for k in 0 ..< 64:
        delivTable[s][k] = dm.DeliveryEvent.init(ts[k mod ts.len])
  var delivInputs = newSeq[DelivInput](RandMask + 1)
  for i in 0 .. RandMask:
    var gs: set[dm.Guard]
    for g in dm.Guard:
      if rng.rand(1) == 1:
        gs.incl(g)
    delivInputs[i] = DelivInput(pick: rng.rand(RandMask), guards: gs)

  let (emptyScriptNs, _) = timedScript(emptyBody)
  let (doorMachNs, doorMachHall) = timedScript(machineBody)
  let (doorUsedNs, doorUsedHall) = timedScript(usedBody)
  let (doorHandNs, doorHandHall) = timedScript(handBody)
  doAssert doorMachHall.counts == doorHandHall.counts
  doAssert doorUsedHall.counts == doorHandHall.counts
  doAssert doorUsedHall.sink != 0

  let (emptyRandNs, _) = timedRandomDoor(doorInputs, emptyBody)
  let (randMachNs, randMachHall) = timedRandomDoor(doorInputs, machineBody)
  let (randHandNs, randHandHall) = timedRandomDoor(doorInputs, handBody)
  doAssert randMachHall.counts == randHandHall.counts

  # Delivery Preferred (13 states, 50 rows, 33 triggers, 5 guards, 12 effects, 1 group)
  type DelivBody = proc(c: DelivCtx, ev: dm.DeliveryEvent)
  let emptyDelivBody: DelivBody = proc(c: DelivCtx, ev: dm.DeliveryEvent) =
    discard
  let stepDelivBody: DelivBody = proc(c: DelivCtx, ev: dm.DeliveryEvent) =
    discard deliveryMach.step(c, c.state, ev)
    if deliveryMach.isFinal(c.state):
      c.state = dm.DeliveryState.Initial

  proc timedDelivery(body: DelivBody): tuple[ns: float, count: int] =
    var best = high(int64)
    for _ in 0 ..< 3:
      let c = DelivCtx(state: dm.DeliveryState.Initial)
      let start = getMonoTime()
      for i in 0 ..< Steps:
        let inp = delivInputs[i and RandMask]
        c.guards = inp.guards
        body(c, delivTable[c.state][inp.pick and 63])
      best = min(best, (getMonoTime() - start).inNanoseconds)
      result.count = c.effects + c.ignored
    result.ns = best.float / Steps.float

  let (delivEmptyNs, _) = timedDelivery(emptyDelivBody)
  let (delivNs, delivCount) = timedDelivery(stepDelivBody)
  doAssert delivCount > 0

  # Wide (50 states, 200 rows, 64 triggers, 64 effects, 2 nested groups): row 0 vs row 9
  type WideBody = proc(c: WideCtx, trig: WideTrigger)
  let emptyWideBody: WideBody = proc(c: WideCtx, trig: WideTrigger) =
    discard
  let stepWideBody: WideBody = proc(c: WideCtx, trig: WideTrigger) =
    discard wideMach.step(c, c.state, trig)

  proc timeWide(trig: WideTrigger, body: WideBody): tuple[ns: float, count: int] =
    var best = high(int64)
    for _ in 0 ..< 3:
      let c = WideCtx(state: WS1)
      let start = getMonoTime()
      for _ in 0 ..< Steps:
        body(c, trig)
      best = min(best, (getMonoTime() - start).inNanoseconds)
      result.count = c.effects
    result.ns = best.float / Steps.float

  let (wideEmptyNs, _) = timeWide(WT0, emptyWideBody)
  let (wideFirstNs, wideFirstCnt) = timeWide(WT0, stepWideBody)
  let (wideLastNs, wideLastCnt) = timeWide(WT9, stepWideBody)
  doAssert wideFirstCnt == Steps and wideLastCnt == Steps

  let doorNet = max(0.01, doorMachNs - emptyScriptNs)
  let doorUsedNet = max(0.01, doorUsedNs - emptyScriptNs)
  let handNet = max(0.01, doorHandNs - emptyScriptNs)
  let randNet = max(0.01, randMachNs - emptyRandNs)
  let randHandNet = max(0.01, randHandNs - emptyRandNs)
  let delivNet = max(0.01, delivNs - delivEmptyNs)
  let wideFirstNet = max(0.01, wideFirstNs - wideEmptyNs)
  let wideLastNet = max(0.01, wideLastNs - wideEmptyNs)

  echo "=== bench_step (", Steps, " steps, best of 3) ==="
  echo "empty body (script harness):   ", fmtNs(emptyScriptNs), " ns/step"
  echo "door script  fefsm:            ", fmtNs(doorMachNs), " ns raw | ", fmtNs(doorNet), " ns net"
  echo "door script  fefsm (used):     ", fmtNs(doorUsedNs), " ns raw | ", fmtNs(doorUsedNet), " ns net"
  echo "door script  hand case:        ", fmtNs(doorHandNs), " ns raw | ", fmtNs(handNet), " ns net (ratio: ", fmtNs(doorNet / handNet), "x net)"
  echo "door random  fefsm:            ", fmtNs(randMachNs), " ns raw | ", fmtNs(randNet), " ns net"
  echo "door random  hand case:        ", fmtNs(randHandNs), " ns raw | ", fmtNs(randHandNet), " ns net (ratio: ", fmtNs(randNet / randHandNet), "x net)"
  echo "delivery (13s,50r,1g,payload): ", fmtNs(delivNs), " ns raw | ", fmtNs(delivNet), " ns net"
  echo "wide 50s/200r/64e first row:   ", fmtNs(wideFirstNs), " ns raw | ", fmtNs(wideFirstNet), " ns net"
  echo "wide 50s/200r/64e last row:    ", fmtNs(wideLastNs), " ns raw | ", fmtNs(wideLastNet), " ns net"

main()
