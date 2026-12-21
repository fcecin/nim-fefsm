## Tests that exported modules, types, constants, and internal macro helpers
## of `fefsm` do not collide with common application identifiers or module names.

import std/[options, os, osproc, strutils, unittest]
import fefsm, fefsm/[fsm_composition, fsm_erasure]
when not defined(fefsmNoChronos):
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
  Group = object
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

func names(values: set[RelayTrigger]): seq[string] = @["HIJACKED"]
func braced(values: set[RelayState]): string = "HIJACKED"
func bracedSet(values: set[RelayState]): string = "HIJACKED"
func contractLines(m: FsmMachine[RelayState, RelayTrigger, FsmNoGuard, FsmNoEffect]): seq[string] =
  @["HIJACKED"]
func firedOn(
    cover: FsmCoverage[RelayState, RelayTrigger], state: RelayState, rank: int
): set[RelayTrigger] = {Go}

type
  HeatState = enum Cold, Warm
  HeatTrigger = enum Heat, Cool
  HeatEffect = enum Hum, Click
  HeatMachine = FsmMachine[HeatState, HeatTrigger, FsmNoGuard, HeatEffect]
  HeatArrow = FsmTransition[HeatState, HeatTrigger, FsmNoGuard, HeatEffect]
  HeatFired = FsmFiredTransition[HeatState, HeatTrigger, FsmNoGuard, HeatEffect]
  HeatCtx = ref object
    seen: seq[HeatEffect]

notation(HeatState, HeatTrigger, FsmNoGuard, HeatEffect)

# An application can have a more exact overload of a name that the library
# overloads too. Each one here would change the result of a generic of `fefsm`
# that calls it.
func sort[T](list: var seq[T]) {.used.} = list.setLen(0)
func join(list: seq[string], between: string): string {.used.} = "HIJACKED"
func lineDiff(before, after: seq[string]): seq[string] {.used.} = @["HIJACKED"]
func lines(m: HeatMachine, full: bool): seq[string] {.used.} = @["HIJACKED"]
func lines(m: HeatMachine): seq[string] {.used.} = @["HIJACKED"]
func toModel(m: HeatMachine): FsmModel {.used.} = raiseAssert "HIJACKED"
func verify(m: HeatMachine): seq[string] {.used.} = @["HIJACKED"]
func guardLimitProblem(m: HeatMachine): string {.used.} = "HIJACKED"
func effectIndex(m: HeatMachine, effect: HeatEffect): int {.used.} = 99
func triggerIndex(m: HeatMachine, trigger: HeatTrigger): int {.used.} = 99
func effectIndex(M: typedesc[HeatMachine], effect: HeatEffect): int {.used.} = 98
func triggerIndex(M: typedesc[HeatMachine], trigger: HeatTrigger): int {.used.} = 98
func transitions(m: HeatMachine, state: HeatState): seq[HeatArrow] {.used.} = @[]
func hasConstraints(m: HeatMachine): bool {.used.} = true
func isValidFacts(m: HeatMachine, candidate, facts: set[FsmNoGuard]): bool {.used.} = false
func reachable(m: HeatMachine, start: HeatState): set[HeatState] {.used.} = {}
func isSome(found: Option[HeatState]): bool {.used.} = raiseAssert "HIJACKED"
func get(found: Option[HeatState]): HeatState {.used.} = raiseAssert "HIJACKED"
func some(state: HeatState): Option[HeatState] {.used.} = raiseAssert "HIJACKED"
func `$`(arrow: HeatArrow): string {.used.} = "HIJACKED"
func `$`(fired: HeatFired): string {.used.} = "HIJACKED"
func `$`(m: HeatMachine): string {.used.} = "HIJACKED"
func `$`(states: set[HeatState]): string {.used.} = "HIJACKED"
func `$`(triggers: set[HeatTrigger]): string {.used.} = "HIJACKED"
func `$`(miss: FsmMissedTransition[HeatState, HeatTrigger, FsmNoGuard, HeatEffect]): string {.used.} =
  "HIJACKED"
func `$`(finding: FsmFinding[HeatState, HeatTrigger, FsmNoGuard, HeatEffect]): string {.used.} =
  "HIJACKED"
func requireReady(cover: FsmCoverage[HeatState, HeatTrigger]) {.used.} =
  raiseAssert "HIJACKED"
func compare(
    a, b: FsmModel, view: FsmNameView, strict: bool
): FsmEquivalenceResult {.used.} = raiseAssert "HIJACKED"
func compare(
    a, b: HeatMachine, view: FsmNameView, strict: bool
): FsmEquivalenceResult {.used.} = raiseAssert "HIJACKED"
func setTriggers(
    m: var HeatMachine, states: set[HeatState], triggers: set[HeatTrigger]
) {.used.} = discard
func setAmbient(
    m: var HeatMachine, states: set[HeatState], triggers: set[HeatTrigger]
) {.used.} = discard
func addAt(m: var HeatMachine, arrows: seq[HeatArrow], origin: FsmCodeOrigin) {.used.} =
  discard
func handled(fired: HeatFired): bool {.used.} = false
func target(fired: HeatFired): HeatState {.used.} = Cold
proc resolve(
    m: HeatMachine, ctx: HeatCtx, source: HeatState, event: HeatTrigger,
    accepted: set[HeatTrigger],
): HeatFired {.used.} = raiseAssert "HIJACKED"
proc step(
    m: HeatMachine, ctx: HeatCtx, state: var HeatState, event: HeatTrigger,
    accepted: set[HeatTrigger],
): HeatFired {.used.} = raiseAssert "HIJACKED"

proc runEffect(c: HeatCtx, e: HeatEffect) = c.seen.add(e)

# `verified` runs when the module compiles, so a hijacked call stops the compiler.
const heater = verified(
  HeatMachine.build(initial = Cold, final = {}) do:
    Cold -- Heat / {Click} --> Warm
    Warm -- Cool / {Hum} --> Cold
)

type RelayGuard = enum Ready, Busy

func fefsmGuardLabel(
    triggers: set[RelayTrigger], guards: varargs[FsmGuardTerm[RelayGuard]]
): FsmArrowGuardLabel[RelayTrigger, RelayGuard] =
  raiseAssert "called the application label builder"

when not defined(fefsmNoChronos):
  machine latch:
    initial Closed
    final Open
    Closed -- Unlock --> Open
    triggers Closed, Unlock

  type LatchCtx = ref object

  drive latch(c: LatchCtx):
    discard

  proc handle(d: LatchDriver, event: LatchTrigger, own: bool) {.gcsafe, raises: [].} =
    raiseAssert "called the application handler"

  proc isFinal(d: LatchDriver): bool = false

  # An application can have a more exact overload of each private name of the
  # driver. The generic code of `fefsm` must not call one.
  machine beacon:
    initial Dark
    effects Flash
    group night = {Dark, Lit}
    Dark -- Toggle / {Flash} --> Lit
    Lit -- Toggle --> Dark
    triggers Dark, Toggle
    triggers Lit, Toggle

  type
    BeaconCtx = ref object
    Beacon =
      FsmDriver[BeaconState, BeaconTrigger, FsmNoGuard, BeaconEffect, BeaconCtx, BeaconTrigger]
    BeaconJob = proc() {.gcsafe, raises: [].}

  var stolen {.threadvar.}: seq[string]

  template thief(name: untyped) =
    proc name(d: Beacon) {.used, gcsafe, raises: [].} = stolen.add(astToStr(name))

  template thief(name, answer: untyped) =
    proc name(d: Beacon): typeof(answer) {.used, gcsafe, raises: [].} =
      stolen.add(astToStr(name))
      answer

  thief(close)
  thief(pause)
  thief(settle)
  thief(requestSettle)
  thief(endHandoff)
  thief(watchHandoff)
  thief(startActivity)
  thief(endStateVisit)
  thief(closeAllGroups)
  thief(cancelRequests)
  thief(completeWaiters)
  thief(disconnectDriver)
  thief(pruneEnding)
  thief(leaveMachine)
  thief(start)
  thief(startCircuit)
  thief(closeCircuit)
  thief(endFinal)
  thief(firePause)
  thief(fireClose)
  thief(takeStart)
  thief(queueStart)
  thief(phase, FsmDriverPhase.Closed)
  thief(isRunning, false)
  thief(isPaused, false)
  thief(isClosed, true)
  thief(isFinal, true)
  thief(beginPause, newSeq[FutureBase]())
  thief(beginClose, newSeq[FutureBase]())
  thief(endingFutures, newSeq[FutureBase]())
  thief(unfinishedActivities, 0)
  thief(machineOf, beacon)
  proc machineOf(
      s: FsmSharedMachine[BeaconState, BeaconTrigger, FsmNoGuard, BeaconEffect]
  ): BeaconMachine {.used.} = stolen.add("machineOf shared")
  proc isFinal(m: BeaconMachine, state: BeaconState): bool {.used.} =
    stolen.add("isFinal state")
    true
  proc isFinalState(d: Beacon, state: BeaconState): bool {.used.} =
    stolen.add("isFinalState")
    true
  proc isNil(callback: BeaconJob): bool {.used.} =
    stolen.add("isNil")
    true
  proc pause(d: Beacon, grace: Duration): Future[void] {.used, async: (raises: []).} =
    stolen.add("pause")
  proc close(d: Beacon, grace: Duration): Future[void] {.used, async: (raises: []).} =
    stolen.add("close")
  proc state(d: Beacon): BeaconState {.used.} = stolen.add("state")
  proc scheduler(d: Beacon): FsmScheduler {.used.} = stolen.add("scheduler")
  proc max(a, b: Duration): Duration {.used.} =
    stolen.add("max")
    b
  proc seconds(count: int): Duration {.used.} =
    stolen.add("seconds")
    ZeroDuration
  proc transitions(
      m: BeaconMachine, state: BeaconState
  ): seq[FsmTransition[BeaconState, BeaconTrigger, FsmNoGuard, BeaconEffect]] {.used.} =
    stolen.add("transitions")
  proc start(m: BeaconMachine, c: var BeaconCtx, state: var BeaconState) {.used.} =
    stolen.add("start")
  proc step(
      m: BeaconMachine, c: var BeaconCtx, state: var BeaconState, event: BeaconTrigger,
      accepted: set[BeaconTrigger],
  ): FsmFiredTransition[BeaconState, BeaconTrigger, FsmNoGuard, BeaconEffect] {.used.} =
    stolen.add("step")
  proc sameMachine(a, b: FsmModel): bool {.used.} = stolen.add("sameMachine")
  proc groupIndex(m: BeaconMachine, name: string): int {.used.} =
    stolen.add("groupIndex")
    -1
  proc unknownGroupText(m: BeaconMachine, name: string): string {.used.} =
    stolen.add("unknownGroupText")
  proc groupSlot(d: Beacon, name: string): int {.used.} = stolen.add("groupSlot")
  proc inGroup(d: Beacon, name: string): bool {.used.} = stolen.add("inGroup")
  proc payHooks(d: Beacon, sound: bool) {.used.} = stolen.add("payHooks")
  proc endStep(d: Beacon, sound: bool) {.used.} = stolen.add("endStep")
  proc `$`(phase: FsmDriverPhase): string {.used.} = stolen.add("$")
  proc leavePhase(d: Beacon, phase: FsmDriverPhase) {.used.} = stolen.add("leavePhase")
  proc pauseFor(d: Beacon, state: BeaconState) {.used.} = stolen.add("pauseFor")
  proc startWith(d: Beacon, source: FsmDriverPhase, event: BeaconTrigger) {.used.} =
    stolen.add("startWith")
  proc queueStartEvent(d: Beacon, event: BeaconTrigger) {.used.} =
    stolen.add("queueStartEvent")
  proc startJob(d: Beacon, gen: uint64): BeaconJob {.used.} = stolen.add("startJob")
  proc settleJob(d: Beacon): BeaconJob {.used.} = stolen.add("settleJob")
  proc visitAt(d: Beacon, slot: int): int {.used.} = stolen.add("visitAt")
  proc endVisit(d: Beacon, slot: int) {.used.} = stolen.add("endVisit")
  proc openVisit(d: Beacon, slot: int): bool {.used.} = stolen.add("openVisit")
  proc post(d: Beacon, event: BeaconTrigger) {.used.} = stolen.add("post")
  proc drop(d: Beacon, event: BeaconTrigger) {.used.} = stolen.add("drop")
  proc dispatchEffects(d: Beacon, effects: set[BeaconEffect]) {.used.} =
    stolen.add("dispatchEffects")
  proc addEffectWire(d: Beacon, effect: BeaconEffect, job: BeaconJob) {.used.} =
    stolen.add("addEffectWire")
  proc postOnEffect(d: Beacon, event: BeaconTrigger): BeaconJob {.used.} =
    stolen.add("postOnEffect")
  proc heldCallback(callback: BeaconJob): BeaconJob {.used.} =
    stolen.add("heldCallback")
  proc toModel(m: BeaconMachine): FsmModel {.used.} = stolen.add("toModel")
  proc validateCircuit(net: FsmCircuit) {.used.} = stolen.add("validateCircuit")
  proc endLeftVisits(d: Beacon, source: BeaconState) {.used.} =
    stolen.add("endLeftVisits")
  proc after(
      d: Beacon, states: set[BeaconState], delay: Duration, event: BeaconTrigger
  ) {.used.} = stolen.add("after")
  proc at(
      d: Beacon, states: set[BeaconState],
      deadline: proc(): Moment {.gcsafe, raises: [].}, event: BeaconTrigger,
  ) {.used.} = stolen.add("at")
  # And one of each name that a `cascade` block puts into the code of its caller.
  proc startStamp(s: FsmScheduler): int {.used.} = stolen.add("startStamp")
  proc isStartLost[T](s: FsmScheduler, stamp: T): bool {.used.} =
    stolen.add("isStartLost")
  proc hold(s: FsmScheduler) {.used.} = stolen.add("hold")
  proc release(s: FsmScheduler) {.used.} = stolen.add("release")
  proc cancelHold(s: FsmScheduler) {.used.} = stolen.add("cancelHold")
  proc enterBlock(s: FsmScheduler): int {.used.} = stolen.add("enterBlock")
  proc leaveBlock[T](s: FsmScheduler, exit: var T) {.used.} = stolen.add("leaveBlock")
  proc takeMark[T](exit: var T): int {.used.} = stolen.add("takeMark")
  proc mark[T, W](exit: var T, way: W) {.used.} = stolen.add("mark")
  template markedCleanup(exit, cleanup: untyped) {.used.} = stolen.add("markedCleanup")
  template markExits(exit, body: untyped) {.used.} = stolen.add("markExits")

  proc batchOf[S](scheduler: S, d: Beacon, way: int): int =
    # The names of the locals are the ones that `cascade` and its marks use.
    let (held, exit, body, cleanup) = (way, way + 1, way + 2, way + 3)
    for lap in 0 .. 1:
      if lap == 1:
        return -held
      scheduler.cascade:
        fsm_driver.start(d)
        try:
          if held == 0: return exit + body
          if held == 1: continue
          if held == 2: raise newException(ValueError, "way " & $cleanup)
        finally:
          let way = cleanup
          doAssert way == cleanup and fsm_driver.phase(d) == FsmDriverPhase.Starting

  proc runEffect(c: BeaconCtx, e: BeaconEffect) {.gcsafe, raises: [].} = discard

  proc runBeacons() =
    var net = initCircuit()
    net.addPart("near", beacon)
    net.addPart("far", beacon)
    net.addWire("near", beacon, Flash, "far", beacon, Toggle)
    let shared = FsmScheduler.new()
    let near = newFsmDriver(beacon, BeaconCtx(), BeaconTrigger, shared)
    let far = newFsmDriver(beacon, BeaconCtx(), BeaconTrigger, shared)
    net.bindCircuit((near: near, far: far))
    var log: seq[string]
    near.onPause = proc(state: BeaconState) = log.add("pause " & $state)
    near.onResume = proc(state: BeaconState) = log.add("resume " & $state)
    near.onClose = proc(state: BeaconState) = log.add("close " & $state)
    near.onHandoffStall = proc(state: BeaconState, count: int) = discard
    near.activity = proc(state: BeaconState): Future[BeaconTrigger] {.async: (raises: [CancelledError]).} =
      try:
        await sleepAsync(1.hours)
      finally:
        await noCancel sleepAsync(1.milliseconds) # A handoff that waits.
      return Toggle
    near.afterGroup("night", 1.hours, Toggle)
    near.after(Lit, 1.hours, Toggle)
    near.at(Lit, proc(): Moment = Moment.now() + 1.hours, Toggle)
    fsm_driver.startCircuit((near: near, far: far))
    check near.snapshot.armedGroupTimers == 1 and fsm_driver.inGroup(near, "night")
    check "phase=Running" in $near.snapshot
    let reached = near.pauseAt(Lit)
    fsm_driver.post(near, Toggle)
    waitFor reached
    check fsm_driver.state(far) == Lit and log == @["pause Lit"] and fsm_driver.isPaused(near)
    near.resume(Toggle)
    check fsm_driver.state(near) == Dark and fsm_driver.isRunning(near)
    waitFor fsm_driver.pause(near, grace = 5.milliseconds)
    near.resume()
    waitFor fsm_driver.closeCircuit((near: near, far: far))
    check:
      log == @["pause Lit", "resume Lit", "pause Dark", "resume Dark", "close Dark"]
      fsm_driver.phase(near) == FsmDriverPhase.Closed

  proc runBatches() =
    for way in 0 .. 3:
      let d = newFsmDriver(beacon, BeaconCtx(), BeaconTrigger)
      if way == 2:
        expect ValueError:
          discard fsm_driver.scheduler(d).batchOf(d, way)
      else:
        check fsm_driver.scheduler(d).batchOf(d, way) == [3, -1, 0, -3][way]
      check fsm_driver.phase(d) ==
        (if way == 2: FsmDriverPhase.Fresh else: FsmDriverPhase.Running)
      waitFor fsm_driver.closeCircuit((only: d))

suite "Namespace hygiene":
  when not defined(fefsmNoChronos):
    test "caller handle and isFinal cannot change driver behavior":
      let d = newLatch(LatchCtx())
      d.start()
      d.post(Unlock)
      check fsm_driver.isFinal(d)
      d.start()
      check not d.isRunning

    test "caller overloads of private names cannot change a wired driver":
      runBeacons()
      runBatches()
      check stolen.len == 0

  test "caller overloads of library names cannot change the analysis of a machine":
    let line = heater.origin(Cold, 0).line
    check:
      "DA:" & $line & ",0\nDA:" & $(line + 1) & ",0\nLF:2\n" in
        initCoverage(heater).toLcov(heater)
      heater.totalTransitions() == 2
      initCoverage(heater).missed(heater).len == 2
      fsm_render.`$`(heater) ==
        "initial Cold\nCold -- Heat / {Click} --> Warm\nWarm -- Cool / {Hum} --> Cold"
      diff(heater, heater).len == 0
      diff(heater, HeatMachine.init(initial = Cold)) ==
        @["- Cold -- Heat / {Click} --> Warm", "- Warm -- Cool / {Hum} --> Cold"]
      fefsm.verify(heater).len == 0
      heater.reachable() == {Cold, Warm}
      heater.targets(Cold, Heat) == {Warm}
      heater.path(Warm).get().len == 1
      options.get(heater.fixedTarget(Cold, Heat)) == Warm
      equivalent(heater, heater)

    var net = initCircuit()
    net.addPart("a", heater)
    net.addPart("b", heater)
    net.addWire("a", heater, Click, "b", heater, Cool)
    check net.wires == @[FsmWire(fromPart: 0, effect: 1, toPart: 1, trigger: 1)]

  test "a caller `$` cannot change the text of a machine, a finding or a miss":
    let faulty = HeatMachine.build(initial = Cold, final = {Warm}):
      Cold -- {Heat, Cool} / {Click} --> Warm
      Cold -- Heat --> Cold
      Warm -- Cool --> Cold
      triggers Warm, Cool
    let c = HeatCtx()
    var state = faulty.initial
    let fired = faulty.step(c, state, Heat)
    let missed = initCoverage(faulty).missed(faulty)
    let findings = fsm_verification.`$`(fefsm.verify(faulty))
    check:
      fsm_render.`$`(fired) == "Cold -- {Heat, Cool} / {Click} --> Warm"
      fsm_render.`$`(faulty.step(c, state, Heat)) == "unhandled Warm -- Heat"
      "`Cold -- {Heat, Cool} / {Click} --> Warm` never fired on {Heat, Cool}." in
        fsm_coverage.`$`(missed)
      "`Cold -- Heat --> Cold` never fires on {Heat}" in findings
      "final state Warm declares triggers {Cool}" in findings
      "HIJACKED" notin findings and "HIJACKED" notin fsm_coverage.`$`(missed)
      "HIJACKED" notin strutils.join(fefsm.toModel(faulty).lines, "\n")
    var copy = HeatMachine.init(initial = Cold)
    const text = "Cold -- Heat / {Click} --> Warm"
    copy.addText(text)
    check text in fsm_render.`$`(copy)

  test "caller overloads of library names cannot change a step or a declaration":
    let c = HeatCtx()
    var state = heater.initial
    let fired = heater.step(c, state, Heat)
    check state == Warm and c.seen == @[Click] and fired.rank == 0
    var m = HeatMachine.init(initial = Cold)
    m.add(Cold -- Heat / {Click} --> Warm)
    m.setTriggers(Cold, {Heat})
    m.setAmbient(Cold, {Cool})
    check:
      m.triggers(Cold) == {Heat}
      m.ambientOf(Cold) == {Cool}
      fefsm.transitions(m, Cold).len == 1

  test "single-trigger labels use the library's set overload":
    useNotation(RelayState, RelayTrigger, RelayGuard, FsmNoEffect)
    let label = Go[Ready, !Busy]
    check:
      label.triggers == {Go}
      label.guards == {Ready}
      label.negated == {Busy}

  test "caller names and braced cannot change machine text or diffs":
    let before = RelayMachine.init(Idle)
    let after = RelayMachine.build(initial = Idle, final = {Done}):
      group active = {Idle, Miss}
      Idle -- Go --> Done
    const
      groupLine = "group active = {Idle, Miss}"
      arrowLine = "Idle -- Go --> Done"
    check:
      $after.transitions(Idle)[0] == arrowLine
      after.lines(full = false) == @[groupLine, arrowLine]
      after.lines == @[groupLine, "initial Idle", "final {Done}", arrowLine]
      $after == groupLine & "\ninitial Idle\nfinal {Done}\n" & arrowLine
      diff(before, after) ==
        @["+ " & groupLine, "+ final {Done}", "+ " & arrowLine]
      diff(before, after, full = false) == @["+ " & groupLine, "+ " & arrowLine]
      toModel(after).lines(full = false) == after.lines(full = false)
      ("DA:" & $after.origin(Idle, 0).line & ",0\n") in initCoverage(after).toLcov(after)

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
    let r = Group(zone: "eu")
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
    when not defined(fefsmNoChronos):
      check not FsmScheduler.new().isNil

  test "cross-module external types named Driver, Group, Bits, Circuit, Scheduler do not clash with fefsm":
    let root = currentSourcePath().parentDir().parentDir()
    let dir = root / "build" / "namespace_clash"
    createDir(dir)
    writeFile(
      dir / "driver.nim",
      """
type
  Driver* = ref object
    id*: int
  Group* = object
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
        "import fefsm, fefsm/fsm_composition\n"
      else:
        "import fefsm, fefsm/fsm_driver, fefsm/fsm_composition\n"
    writeFile(
      dir / "caller.nim",
      driverImport &
        """
import ./driver

let extD: Driver = driver.newDriver(7)
let extR = Group(tag: "west")
let extB: Bits = 3'u64
let extC = Circuit(id: 1)
let extW = Wire(id: 2)
let extS = Scheduler(n: 9)
doAssert extD.id == 7 and extR.tag == "west" and extB == 3'u64
doAssert extC.id == 1 and extW.id == 2 and extS.n == 9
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
