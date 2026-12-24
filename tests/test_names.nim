## Tests that exported modules, types, constants, and internal macro helpers
## of `fefsm` do not collide with common application identifiers or module names.

import std/[hashes, options, os, osproc, strutils, unittest]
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
type
  VaultState = enum Shut, Unshut
  VaultTrigger = enum Turn
  VaultGuard = enum HasCode, IsOwner
  VaultMachine = FsmMachine[VaultState, VaultTrigger, VaultGuard, FsmNoEffect]
  VaultCtx = ref object
    facts: set[VaultGuard]

proc holds(c: VaultCtx, g: VaultGuard): bool = g in c.facts
func isEmpty[T](values: set[T]): bool {.used.} = raiseAssert "HIJACKED"
func sort[T](list: var seq[T]) {.used.} = list.setLen(0)
func join(list: seq[string], between: string): string {.used.} = "HIJACKED"
func lineDiff(before, after: seq[string]): seq[string] {.used.} = @["HIJACKED"]
func lines(m: HeatMachine, full: bool): seq[string] {.used.} = @["HIJACKED"]
func lines(m: HeatMachine): seq[string] {.used.} = @["HIJACKED"]
func toModel(m: HeatMachine): FsmModel {.used.} = raiseAssert "HIJACKED"
func verify(m: HeatMachine): seq[string] {.used.} = @["HIJACKED"]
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
): HeatFired {.used.} = raiseAssert "HIJACKED"

proc runEffect(c: HeatCtx, e: HeatEffect) = c.seen.add(e)

# `verified` runs when the module compiles, so a hijacked call stops the compiler.
const heater = verified(
  HeatMachine.build(initial = Cold, final = {}) do:
    Cold -- Heat / {Click} --> Warm
    Warm -- Cool / {Hum} --> Cold
)

type RelayGuard = enum Ready, Busy

type
  LowState = enum LShut, LUnshut
  LowTrigger = enum LTurn
  LowGuard = enum LNone, LOwner
  LowEffect = enum LDim, LBright
  LowMachine = FsmMachine[LowState, LowTrigger, LowGuard, LowEffect]
  LowCtx = ref object
    facts: set[LowGuard]
    seen: seq[LowEffect]

func low(G: typedesc[LowGuard]): LowGuard {.used.} = LOwner
func low(E: typedesc[LowEffect]): LowEffect {.used.} = LBright
proc holds(c: LowCtx, g: LowGuard): bool = g in c.facts
proc runEffect(c: LowCtx, e: LowEffect) = c.seen.add(e)

type
  WideLowGuard = enum
    WG00, WG01, WG02, WG03, WG04, WG05, WG06, WG07, WG08, WG09,
    WG10, WG11, WG12, WG13, WG14, WG15, WG16, WG17, WG18, WG19,
    WG20, WG21, WG22, WG23, WG24, WG25, WG26, WG27, WG28, WG29,
    WG30, WG31, WG32, WG33, WG34, WG35, WG36, WG37, WG38, WG39,
    WG40, WG41, WG42, WG43, WG44, WG45, WG46, WG47, WG48, WG49,
    WG50, WG51, WG52, WG53, WG54, WG55, WG56, WG57, WG58, WG59,
    WG60, WG61, WG62, WG63, WG64, WG65
  WideLowMachine = FsmMachine[LowState, LowTrigger, WideLowGuard, FsmNoEffect]
  WideLowCtx = ref object
    facts: set[WideLowGuard]

func low(G: typedesc[WideLowGuard]): WideLowGuard {.used.} = WG65
func high(G: typedesc[WideLowGuard]): WideLowGuard {.used.} = WG00
proc holds(c: WideLowCtx, g: WideLowGuard): bool = g in c.facts

type
  BadgeState = enum BadgeOut, BadgeIn
  BadgeTrigger = enum ShowBadge
  BadgeLevel = enum LevelGuest, LevelStaff, LevelAdmin
  BadgeMachine = FsmMachine[BadgeState, BadgeTrigger, BadgeLevel, FsmNoEffect]
  BadgeArrow = FsmTransition[BadgeState, BadgeTrigger, BadgeLevel, FsmNoEffect]
  BadgeCtx = ref object
    held: set[BadgeLevel]

func high(held: seq[BadgeLevel]): BadgeLevel {.used.} =
  ## The highest level of a list, as the application shows it.
  for level in held:
    if level > result:
      result = level

func len(held: seq[BadgeLevel]): int {.used.} = 0

proc holds(c: BadgeCtx, g: BadgeLevel): bool = system.contains(c.held, g)

type
  DeskState = enum Draft, Published
  DeskTrigger = enum Publish
  DeskGuard = enum IsAdmin, IsReviewed
  DeskMachine = FsmMachine[DeskState, DeskTrigger, DeskGuard, FsmNoEffect]
  DeskCtx = ref object
    facts: set[DeskGuard]
    asked: seq[DeskGuard]

func contains(facts: set[DeskGuard], guard: DeskGuard): bool {.used.} =
  ## The access rule of the application: an admin counts as each role.
  system.contains(facts, guard) or system.contains(facts, IsAdmin)

func incl(facts: var set[DeskGuard], guard: DeskGuard) {.used.} =
  system.incl(facts, guard)
  if guard == IsAdmin:
    system.incl(facts, IsReviewed)

proc holds(c: DeskCtx, g: DeskGuard): bool =
  c.asked.add(g)
  system.contains(c.facts, g)

type
  GateState = enum Waiting, Entered
  GateTrigger = enum Enter
  GatePass = enum Staff, Ticket
  GateMachine = FsmMachine[GateState, GateTrigger, GatePass, FsmNoEffect]
  GateCtx = ref object
    held: set[GatePass]

  TrailState = enum Camp, Ridge, Peak, Hut
  TrailTrigger = enum Walk
  TrailMachine = FsmMachine[TrailState, TrailTrigger, FsmNoGuard, FsmNoEffect]

func `<=`(needed, held: set[GatePass]): bool {.used.} =
  ## The access rule of the application: staff need no ticket.
  system.contains(held, Staff) or system.`<=`(needed, held)

func `+`(a, b: set[GatePass]): set[GatePass] {.used.} = default(set[GatePass])
func `-`(a, b: set[GatePass]): set[GatePass] {.used.} = default(set[GatePass])
func `*`(a, b: set[GatePass]): set[GatePass] {.used.} = default(set[GatePass])
func `==`(a, b: set[GatePass]): bool {.used.} = true
func `==`(a, b: set[GateTrigger]): bool {.used.} = true

proc holds(c: GateCtx, g: GatePass): bool = system.contains(c.held, g)

func add(trail: var seq[TrailState], state: TrailState) {.used.} =
  ## The application shows the last two states only.
  system.add(trail, state)
  if trail.len > 2:
    trail.delete(0)

func ord(state: TrailState): int {.used.} = 0

# A builder verifies its result in a debug build, instantiating text helpers
# before the caller's `$` below; release builds instantiate them later. Both
# must use `system.$` so model names, rendering, and `equivalent` never drift.
machine kettle(refill: bool):
  initial Filled
  final Drained
  Filled -- Boil --> Boiling
  Boiling -- Pour --> Drained
  if refill:
    Boiling -- Top --> Filled
  else:
    Boiling -- Top --> Drained
  triggers Filled, Boil
  triggers Boiling, {Pour, Top}

machine teapot:
  initial Loaded
  final Served
  Loaded -- Boil --> Steeping
  Steeping -- {Pour, Top} --> Served
  triggers Loaded, Boil
  triggers Steeping, {Pour, Top}

func `$`(state: KettleState): string {.used.} = "kettle state " & $ord(state)
func `$`(trigger: KettleTrigger): string {.used.} = "kettle trigger " & $ord(trigger)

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

  machine loader(withRetry: bool):
    initial Idle
    final Stored
    Idle -- Load --> Working
    Working -- Save --> Stored
    if withRetry:
      Working -- Fail --> Retry
      Retry -- Again --> Working
    else:
      Working -- Fail --> Stored
    triggers Idle, Load
    triggers Working, {Save, Fail}
    if withRetry:
      triggers Retry, Again

  func contains(states: set[LoaderState], state: LoaderState): bool {.used.} =
    ## The rule of the application: a retry is work too.
    system.contains(states, state) or
      (state == LoaderState.Retry and system.contains(states, LoaderState.Working))

  func `*`(a, b: set[LoaderState]): set[LoaderState] {.used.} = default(set[LoaderState])
  func `==`(a, b: set[LoaderState]): bool {.used.} = false

  type LoaderCtx = ref object

  drive LoaderMachine(c: LoaderCtx):
    activity Retry:
      await sleepAsync(1.milliseconds)
      return LoaderTrigger.Again
    after Retry, 1.hours, LoaderTrigger.Again

  machine vat:
    initial Filling
    final Emptied
    effects Stir
    Filling -- Full / {Stir} --> Mixing
    {Filling, Mixing} -- Drain --> Emptied
    triggers Filling, {Full, Drain}
    triggers Mixing, Drain

  type VatCtx = ref object

  proc runEffect(c: VatCtx, e: VatEffect) {.gcsafe, raises: [].} =
    raiseAssert "stir"

  func `==`(a, b: VatState): bool {.used.} =
    ## The rule of the application: a vat that fills is as busy as one that mixes.
    (system.ord(a) == system.ord(VatState.Emptied)) ==
      (system.ord(b) == system.ord(VatState.Emptied))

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

  machine pulse:
    initial Beat
    effects Echo
    Beat -- Tap / {Echo} --> Beat
    triggers Beat, Tap

  type
    PulseCtx = ref object
    PulseArrow = FsmTransition[PulseState, PulseTrigger, FsmNoGuard, PulseEffect]
    PulseFired = FsmFiredTransition[PulseState, PulseTrigger, FsmNoGuard, PulseEffect]

  proc runEffect(c: PulseCtx, e: PulseEffect) {.gcsafe, raises: [].} = discard

  iterator items(rows: seq[PulseArrow]): PulseArrow {.used.} =
    ## The application lists only the transitions that leave their state.
    for i in 0 .. rows.high:
      if rows[i].source != rows[i].target:
        yield rows[i]

  iterator items(futures: seq[FutureBase]): FutureBase {.used.} =
    ## The application looks only at the futures that are over.
    for i in 0 .. futures.high:
      if futures[i].finished():
        yield futures[i]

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

  proc batchOf[S](scheduler: S, d: Beacon): int =
    # The names of the locals are the ones that `cascade` uses.
    let (batch, ended) = (3, true)
    scheduler.cascade do ():
      fsm_driver.start(d)
    if ended: batch else: 0

  proc runEffect(c: BeaconCtx, e: BeaconEffect) {.gcsafe, raises: [].} = discard

  proc runBeacons() =
    var net = initCircuit()
    net.addPart("near", beacon)
    net.addPart("far", beacon)
    net.addWire("near", beacon, Flash, "far", beacon, Toggle)
    let verifiedNet = verifyCircuit(net)
    let shared = FsmScheduler.new()
    let near = newFsmDriver(beacon, BeaconCtx(), BeaconTrigger, shared)
    let far = newFsmDriver(beacon, BeaconCtx(), BeaconTrigger, shared)
    let live = verifiedNet.bindCircuit((near: near, far: far))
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
    fsm_driver.start(live)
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
    waitFor fsm_driver.close(live)
    check:
      log == @["pause Lit", "resume Lit", "pause Dark", "resume Dark", "close Dark"]
      fsm_driver.phase(near) == FsmDriverPhase.Closed

  proc runBatches() =
    let d = newFsmDriver(beacon, BeaconCtx(), BeaconTrigger)
    check fsm_driver.scheduler(d).batchOf(d) == 3
    check fsm_driver.phase(d) == FsmDriverPhase.Running
    waitFor fsm_driver.close(d)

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

    test "a caller `contains`, `*`, or `==` for its state set cannot refuse a machine without the state (L29B-02)":
      for withRetry in [false, true]:
        let d = newLoaderMachine(loader(withRetry), LoaderCtx())
        d.start()
        check d.isRunning and d.state == LoaderState.Idle
        waitFor d.close()

    test "a caller `==` for its states cannot keep the visit of an old state open (L30B-01)":
      let d = newFsmDriver(vat, VatCtx(), VatTrigger)
      d.after(VatState.Filling, 1.hours, VatTrigger.Drain)
      d.start()
      check d.snapshot.armedTimers == 1
      expect AssertionDefect:
        d.post(VatTrigger.Full) # The machine is in `Mixing` when `Stir` raises.
      check system.ord(d.state) == system.ord(VatState.Mixing)
      check d.snapshot.armedTimers == 0
      waitFor d.close()

    test "a caller `items` for its transitions or futures cannot change a driver (L32B-02)":
      proc run() =
        let s = FsmScheduler.new(limit = 4)
        let d = newFsmDriver(pulse, PulseCtx(), PulseTrigger, s)
        let target {.cursor.} = d
        # A pause cancels the timers of the visit, so none of them fires later.
        d.after(PulseState.Beat, 1.milliseconds, PulseTrigger.Tap)
        d.start()
        waitFor d.pause()
        waitFor sleepAsync(5.milliseconds)
        check d.dropped == 0
        # Each step of the loop counts, so the bound of the steps ends the cascade.
        var reports: seq[FsmLivelock]
        s.onLivelock = proc(info: FsmLivelock) = reports.add(info)
        d.onStep = proc(ev: PulseTrigger, fired: PulseFired) = target.post(PulseTrigger.Tap)
        d.resume(PulseTrigger.Tap)
        check:
          reports.len == 1
          reports[0].kind == FsmLivelockKind.Steps and reports[0].limit == 4
          reports[0].refused == "Beat -- Tap"
        s.onLivelock = nil
        waitFor d.close()
      run()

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
      heater.path(Warm).get().len == 1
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

  test "a caller generic isEmpty for sets cannot hijack or break the guard solver (L4A-02)":
    let vault = VaultMachine.build(initial = Shut, final = {Unshut}):
      oneOf {HasCode, IsOwner}
      Shut -- Turn[HasCode] --> Unshut
      Shut -- Turn[IsOwner] --> Unshut
    var state = vault.initial
    check:
      fefsm.verify(vault).len == 0
      vault.step(VaultCtx(facts: {HasCode}), state, Turn).handled
      state == Unshut

  test "a caller `low` for an enum cannot skip a guard or change an effect (L22A-02)":
    var m = LowMachine.init(initial = LShut, final = {LUnshut})
    m.add(
      FsmTransition[LowState, LowTrigger, LowGuard, LowEffect](
        source: LShut, triggers: {LTurn}, guards: {LOwner}, effects: {LDim}, target: LUnshut
      )
    )
    m.add(
      FsmTransition[LowState, LowTrigger, LowGuard, LowEffect](
        source: LShut, triggers: {LTurn}, negated: {LOwner}, effects: {LBright}, target: LShut
      )
    )
    let cDeny = LowCtx(facts: {})
    var st = m.initial
    check:
      m.step(cDeny, st, LTurn).rank == 1
      st == LShut
      cDeny.seen == @[LBright]
    let cAllow = LowCtx(facts: {LOwner})
    check:
      m.step(cAllow, st, LTurn).rank == 0
      st == LUnshut
      cAllow.seen == @[LDim]

  test "a caller `low` or `high` for an enum cannot change analysis or >64-guard stepping (L24A-01)":
    # In this module `low(LowGuard)` is `LOwner` and `low(LowEffect)` is `LBright`.
    var m = LowMachine.init(initial = LShut, final = {LUnshut})
    m.add(
      FsmTransition[LowState, LowTrigger, LowGuard, LowEffect](
        source: LShut, triggers: {LTurn}, negated: {LNone}, effects: {LDim}, target: LUnshut
      )
    )
    m.setTriggers(LShut, {LTurn})
    let findings = fefsm.verify(m)
    var cover = initCoverage(m)
    var st = m.initial
    cover.record(m.step(LowCtx(facts: {}), st, LTurn))
    check:
      not m.resolve(LowCtx(facts: {LNone}), LShut, LTurn).handled
      findings.len == 1
      "no transition fires when guards {LNone} hold" in fsm_verification.`$`(findings)
      "LShut -- LTurn[!LNone] / {LDim} --> LUnshut" in fsm_render.`$`(m)
      fefsm.toModel(m).guards == @["LNone", "LOwner"]
      equivalent(m, m)
      cover.report(m).rowsComplete == 1

    # Guard enum with >64 values exercises the non-bitops branch of `setMembers`.
    var wide = WideLowMachine.init(initial = LShut, final = {LUnshut})
    wide.add(
      FsmTransition[LowState, LowTrigger, WideLowGuard, FsmNoEffect](
        source: LShut, triggers: {LTurn}, guards: {WG00}, target: LUnshut
      )
    )
    wide.setTriggers(LShut, {LTurn})
    let wideFindings = fefsm.verify(wide)
    check:
      sizeof(set[WideLowGuard]) > 8
      not wide.resolve(WideLowCtx(facts: {}), LShut, LTurn).handled
      wide.resolve(WideLowCtx(facts: {WG00}), LShut, LTurn).handled
      wideFindings.len == 1
      fefsm.toModel(wide).guards.len == 66

  test "a caller `high` or `len` for a list of its guards cannot break `verify` or `step` (L31A-01)":
    var m = BadgeMachine.init(initial = BadgeOut, final = {BadgeIn})
    # `oneOf` with two open guards makes the solver branch over a list of guards.
    m.addOneOf({LevelGuest, LevelStaff, LevelAdmin})
    m.add(
      BadgeArrow(
        source: BadgeOut, triggers: {ShowBadge}, guards: {LevelGuest}, target: BadgeOut,
        internal: true,
      )
    )
    m.add(
      BadgeArrow(
        source: BadgeOut, triggers: {ShowBadge}, negated: {LevelGuest}, target: BadgeIn
      )
    )
    m.setTriggers(BadgeOut, {ShowBadge})
    var state = m.initial
    check:
      high(@[LevelStaff, LevelGuest]) == LevelStaff # The module calls its own `high`.
      len(@[LevelStaff, LevelGuest]) == 0 # The module calls its own `len`.
      fefsm.verify(m).len == 0
      m.step(BadgeCtx(held: {LevelStaff}), state, ShowBadge).rank == 1
      state == BadgeIn

  test "a caller `contains` or `incl` for its guard set cannot skip a guard or change `verify` (L28A-01)":
    var m = DeskMachine.init(initial = Draft, final = {Published})
    m.add(
      FsmTransition[DeskState, DeskTrigger, DeskGuard, FsmNoEffect](
        source: Draft, triggers: {Publish}, guards: {IsAdmin, IsReviewed}, target: Published
      )
    )
    m.add(
      FsmTransition[DeskState, DeskTrigger, DeskGuard, FsmNoEffect](
        source: Draft, triggers: {Publish}, target: Draft, internal: true
      )
    )
    m.setTriggers(Draft, {Publish})
    let c = DeskCtx(facts: {IsAdmin})
    var state = m.initial
    let fired = m.step(c, state, Publish)
    check:
      c.asked == @[IsAdmin, IsReviewed]
      fired.rank == 1
      state == Draft
      fefsm.verify(m).len == 0

  test "a caller `incl` for its guard set cannot add a guard to an arrow (L29B-01)":
    # The `incl` of this module puts `IsReviewed` in together with `IsAdmin`.
    let m = DeskMachine.build(initial = Draft, final = {Published}):
      Draft -- Publish[IsAdmin] --> Published
      Draft -- Publish[!IsAdmin]
      triggers Draft, Publish
    var parsed = DeskMachine.init(initial = Draft, final = {Published})
    parsed.addText("Draft -- Publish[IsAdmin] --> Published")
    let c = DeskCtx(facts: {IsAdmin})
    var state = m.initial
    let fired = m.step(c, state, Publish)
    check:
      fefsm.transitions(m, Draft)[0].guards == {IsAdmin}
      fefsm.transitions(m, Draft)[1].negated == {IsAdmin}
      fefsm.transitions(parsed, Draft)[0].guards == {IsAdmin}
      c.asked == @[IsAdmin]
      fired.rank == 0
      state == Published
      fefsm.verify(m).len == 0

  test "a caller `<=`, `+`, `-`, `*`, or `==` for its guard set cannot hide an unhandled event (L29A-02)":
    var m = GateMachine.init(initial = Waiting, final = {Entered})
    m.add(
      FsmTransition[GateState, GateTrigger, GatePass, FsmNoEffect](
        source: Waiting, triggers: {Enter}, guards: {Ticket}, target: Entered
      )
    )
    m.add(
      FsmTransition[GateState, GateTrigger, GatePass, FsmNoEffect](
        source: Waiting, triggers: {Enter}, negated: {Staff}, target: Waiting, internal: true
      )
    )
    m.setTriggers(Waiting, {Enter})
    let findings = fefsm.verify(m)
    check:
      not m.resolve(GateCtx(held: {Staff}), Waiting, Enter).handled
      m.select(Waiting, Enter, {Staff}) == -1
      findings.len == 1
      fsm_verification.`$`(findings) == $fefsm.verify(fefsm.toModel(m))
      "no transition fires when guards {Staff} hold" in fsm_verification.`$`(findings)

  test "a caller `==` for its trigger set cannot drop the place of a SAT limit (L30B-01)":
    let finding = FsmFinding[GateState, GateTrigger, GatePass, FsmNoEffect](
      kind: FsmFindingKind.SatLimitExceeded, state: Waiting, rank: -1, triggers: {Enter}
    )
    check "state Waiting on trigger Enter" in fsm_verification.`$`(finding)

  test "a caller `add` or `ord` for its states cannot cut the search of `verify` or `toModel` (L29A-02)":
    var m = TrailMachine.init(initial = Camp, final = {Hut})
    for (source, target) in [(Camp, Ridge), (Ridge, Peak), (Peak, Hut)]:
      m.add(
        FsmTransition[TrailState, TrailTrigger, FsmNoGuard, FsmNoEffect](
          source: source, triggers: {Walk}, target: target
        )
      )
      m.setTriggers(source, {Walk})
    let model = fefsm.toModel(m)
    check:
      fefsm.verify(m).len == 0
      m.reachable() == {Camp, Ridge, Peak, Hut}
      m.path(Hut).get().len == 3
      model.transitions[0][0].target == 1
      model.transitions[1][0].target == 2
      model.transitions[2][0].target == 3

  test "a private `$` visible only to a machine module does not break typed wire (L8A-02)":
    let root = currentSourcePath().parentDir().parentDir()
    let dir = root / "build" / "private_dollar"
    createDir(dir)
    writeFile(
      dir / "sender_part.nim",
      """
import fefsm

machine sender:
  initial Idle
  final Done
  effects Send
  Idle -- Go / {Send} --> Done
  triggers Idle, Go

# Visible only in this module.
func `$`(effect: SenderEffect): string {.used.} = "sends a letter"

const senderDiagram* = sender.toMermaid()
""",
    )
    writeFile(
      dir / "wired.nim",
      """
import fefsm, fefsm/fsm_composition
import ./sender_part

machine receiver:
  initial Ready
  Ready -- Take --> Ready
  triggers Ready, Take

var net = initCircuit()
net.addPart("sender", sender)
net.addPart("receiver", receiver)
net.addWire("sender", sender, SenderEffect.Send, "receiver", receiver, ReceiverTrigger.Take)
doAssert net.wires.len == 1
""",
    )
    let (output, code) = execCmdEx(
      "nim c -r --hints:off --outdir:" & quoteShell(dir / "bin") &
        " --nimcache:" & quoteShell(dir / "cache") & " " &
        quoteShell(dir / "wired.nim"),
      workingDir = root,
    )
    checkpoint(output)
    check code == 0

  test "a caller `$` for an enum changes no name and no verdict (L9A-01)":
    let m = kettle(refill = true)
    let model = toModel(m)
    var endless = m
    endless.final = {}
    check:
      model.states == @["Filled", "Boiling", "Drained"]
      model.triggers == @["Boil", "Pour", "Top"]
      m.lines(full = false) == model.lines(full = false)
      "final {Drained}" in fsm_render.`$`(m)
      "Boiling -- Pour --> Drained" in fsm_render.`$`(m)
      $endless.verify() == $verify(toModel(endless))
      equivalent(kettle(refill = false), teapot)

# An application can keep short lists with an `add` and an `items` of its own.
type
  MemoState = enum MemoNew, MemoRead, MemoFiled, MemoGone
  MemoTrigger = enum OpenIt, FileIt, DropIt
  MemoMachine = FsmMachine[MemoState, MemoTrigger, FsmNoGuard, FsmNoEffect]
  MemoArrow = FsmTransition[MemoState, MemoTrigger, FsmNoGuard, FsmNoEffect]

  SafeState = enum SafeShut, SafeOpen
  SafeTrigger = enum TurnIt
  SafeGuard = enum KeyA, KeyB, KeyC
  SafeMachine = FsmMachine[SafeState, SafeTrigger, SafeGuard, FsmNoEffect]
  SafeArrow = FsmTransition[SafeState, SafeTrigger, SafeGuard, FsmNoEffect]

  BoardState = enum BoardIn, BoardLeft, BoardMiddle, BoardRight, BoardOut
  BoardTrigger = enum ToLeft, ToMiddle, ToRight, ToOut
  BoardMachine = FsmMachine[BoardState, BoardTrigger, FsmNoGuard, FsmNoEffect]
  BoardArrow = FsmTransition[BoardState, BoardTrigger, FsmNoGuard, FsmNoEffect]

func add(log: var seq[string], line: string) {.used.} =
  ## The log of the application keeps its last three lines.
  system.add(log, line)
  if log.len > 3:
    log.delete(0)

func add(samples: var seq[int], sample: int) {.used.} =
  ## The window of the application keeps its last two samples.
  system.add(samples, sample)
  if samples.len > 2:
    samples.delete(0)

iterator items(trail: seq[BoardState]): BoardState {.used.} =
  ## The application shows the last two states only.
  for i in max(0, trail.len - 2) .. trail.high:
    yield trail[i]

type
  HyS = enum H0, H1, H2
  HyT = enum HT0, HT1
  HyG = enum HG0, HG1
  HyE = enum HE0
  HyM = FsmMachine[HyS, HyT, HyG, HyE]
  HyArrow = FsmTransition[HyS, HyT, HyG, HyE]
  HyFired = FsmFiredTransition[HyS, HyT, HyG, HyE]
  HyCov = FsmCoverage[HyS, HyT]
  HyCtx = ref object
    ran: int

proc holds(c: HyCtx, g: HyG): bool = g == HG0
proc runEffect(c: HyCtx, e: HyE) = inc c.ran

suite "Namespace hygiene of lists":
  test "a caller `add` for `seq[string]` cannot cut the lines or the model of a machine (L30A-01)":
    var m = MemoMachine.init(initial = MemoNew, final = {MemoGone})
    for (source, trigger, target) in [
      (MemoNew, OpenIt, MemoRead), (MemoRead, FileIt, MemoFiled), (MemoFiled, DropIt, MemoGone)
    ]:
      m.add(MemoArrow(source: source, triggers: {trigger}, target: target))
    var other = m
    other.initial = MemoRead
    let model = fefsm.toModel(m)
    check:
      model.states == @["MemoNew", "MemoRead", "MemoFiled", "MemoGone"]
      fsm_render.lines(m) == @[
        "initial MemoNew", "final {MemoGone}", "MemoNew -- OpenIt --> MemoRead",
        "MemoRead -- FileIt --> MemoFiled", "MemoFiled -- DropIt --> MemoGone",
      ]
      fsm_render.diff(m, other) == @["- initial MemoNew", "+ initial MemoRead"]
      equivalent(m, m)

  test "a caller `add` for `seq[int]` cannot make two different machines equivalent (L30A-01)":
    proc safe(keys: set[SafeGuard]): SafeMachine =
      result = SafeMachine.init(initial = SafeShut, final = {SafeOpen})
      result.add(
        SafeArrow(source: SafeShut, triggers: {TurnIt}, guards: keys, target: SafeOpen)
      )
      result.add(
        SafeArrow(source: SafeShut, triggers: {TurnIt}, target: SafeShut, internal: true)
      )
    check:
      not equivalent(safe({KeyA, KeyB, KeyC}), safe({KeyB, KeyC}))
      fefsm.toModel(safe({KeyA, KeyB, KeyC})).transitions[0][0].guards == @[0, 1, 2]

  test "a caller `items` for a list of its states cannot give a false trap (L30A-01)":
    var m = BoardMachine.init(initial = BoardIn, final = {BoardOut})
    for (source, trigger, target) in [
      (BoardIn, ToLeft, BoardLeft), (BoardIn, ToMiddle, BoardMiddle),
      (BoardIn, ToRight, BoardRight), (BoardLeft, ToOut, BoardOut),
      (BoardMiddle, ToOut, BoardOut), (BoardRight, ToOut, BoardOut),
    ]:
      m.add(BoardArrow(source: source, triggers: {trigger}, target: target))
    check fefsm.verify(m).len == 0

  test "caller `+` overload cannot hijack desugared set aliases in `machine` (L33B1-07)":
    func `+`[X](a, b: set[X]): set[X] {.used.} = {}
    machine private safeSet:
      initial A
      states B
      final C
      const onlyA = {A}
      triggers A, {Hop, Go}
      triggers B, Go
      A -- Hop --> B
      {onlyA, B} -- Go --> C
    check:
      safeSet.verify().len == 0
      safeSet.transitions(SafeSetState.A).len == 2
      safeSet.transitions(SafeSetState.B).len == 1

  test "caller UFCS and builtin overloads cannot hijack generic `fefsm` procs (L33A1..A3)":
    func select(m: HyM, s: HyS, t: HyT, f: set[HyG]): int {.used.} = -1
    func accepts(m: HyM, s: HyS): set[HyT] {.used.} = {}
    func triggers(m: HyM, s: HyS): set[HyT] {.used.} = {}
    func isFinal(m: HyM, s: HyS): bool {.used.} = true
    func isDeclared(m: HyM, s: HyS): bool {.used.} = false
    func isAmbientDeclared(m: HyM, s: HyS): bool {.used.} = false
    func groups(m: HyM): seq[FsmGroup[HyS, HyE]] {.used.} = @[]
    func states(m: HyM): set[HyS] {.used.} = {}
    func origin(m: HyM, s: HyS, rank: int): FsmCodeOrigin {.used.} = FsmCodeOrigin()
    func handled(f: HyFired): bool {.used.} = false
    func source(f: HyFired): HyS {.used.} = H2
    func report(c: HyCov, m: HyM): FsmCoverageReport[HyS, HyT, HyG, HyE] {.used.} =
      raiseAssert "HIJACKED"
    func `!=`(a, b: array[HyS, seq[Hash]]): bool {.used.} = true
    func default(T: typedesc[set[HyG]]): set[HyG] {.used.} = {HG0}
    func newSeq[X](n: Natural): seq[X] {.used.} = system.newSeq[X](0)
    func `@`[X](a: openArray[X]): seq[X] {.used.} = @[]

    var m = HyM.init(initial = H0, final = {H2})
    m.addGroup("g", {H0, H1}, entries = {HE0})
    m.addOneOf({HG0, HG1})
    m.add(HyArrow(source: H0, triggers: {HT0}, guards: {HG0}, target: H1, effects: {HE0}))
    m.add(HyArrow(source: H0, triggers: {HT0}, guards: {HG1}, target: H2))
    m.add(HyArrow(source: H1, triggers: {HT1}, target: H2))
    m.setTriggers(H0, {HT0})
    m.setTriggers(H1, {HT1})
    let ctx = HyCtx()
    var st = H0
    let f1 = fsm_core.step(m, ctx, st, HT0)
    let f2 = fsm_core.step(m, ctx, st, HT1)
    var c1 = fsm_coverage.initCoverage(m)
    var c2 = fsm_coverage.initCoverage(m)
    fsm_coverage.record(c1, f1)
    fsm_coverage.record(c2, f2)
    fsm_coverage.merge(c1, c2)
    check:
      fsm_verification.verify(m).len == 0
      fsm_erasure.toModel(m).groups.len == 1
      fsm_equivalence.equivalent(m, m)
      "group g = {H0, H1}" in fsm_render.lines(m)
      fsm_coverage.summary(c1, m) == "2/3"
      st == H2 and ctx.ran == 1
