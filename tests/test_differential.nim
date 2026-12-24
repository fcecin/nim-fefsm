## Differential test verifying that `fefsm/fsm_composition` (`FsmProduct`) and live
## `fefsm/fsm_driver` instances sharing a `FsmScheduler` produce identical part states
## and effect sets across random 3-machine circuits (including positive/negated
## guards, state effects, groups, start effects, internal transitions, and
## open/closed circuits).

import std/[random, sequtils, sets, strutils, tables, unittest]
import fefsm, fefsm/[fsm_composition, fsm_driver, fsm_erasure]
import fefsm/private/layout

type
  AS = enum a0, a1, a2, a3
  AT = enum aIn1, aIn2, aFromB, aFromC
  AG = enum ag1, ag2, ag3
  AE = enum aToB, aToC, aLog, aEnter, aLeave, aRegIn, aRegOut

  BS = enum b0, b1, b2
  BT = enum bFromA, bExt, bFromC
  BG = enum bg1, bg2
  BE = enum bToA, bToC, bRegIn

  CS = enum c0, c1, c2
  CT = enum cFromA, cFromB, cTick
  CG = enum cg1
  CE = enum cToA, cToB

  AM = FsmMachine[AS, AT, AG, AE]
  BM = FsmMachine[BS, BT, BG, BE]
  CM = FsmMachine[CS, CT, CG, CE]

proc subset[T](r: var Rand, chance: float): set[T] =
  for value in T:
    if r.rand(1.0) < chance:
      result.incl(value)

proc randomMachine[S, T, G, E](
    r: var Rand, ambient: set[T], addGroupFlag: bool, addConstraints: bool
): FsmMachine[S, T, G, E] =
  result = FsmMachine[S, T, G, E].init(initial = S.low, final = {S.high}, ambient = ambient)
  if r.rand(1.0) < 0.3:
    result.startEffects = subset[E](r, 0.3)
  if addGroupFlag:
    var regStates: set[S]
    for s in S.low ..< S.high:
      if r.rand(1.0) < 0.65:
        regStates.incl(s)
    if regStates != {}:
      # When outer has >= 2 states, sometimes create a nested inner group and
      # randomly declare inner BEFORE outer to exercise laminar normalization.
      var innerStates: set[S]
      if regStates.card >= 2 and r.rand(1.0) < 0.6:
        for s in regStates:
          innerStates.incl(s)
          break
      let innerFirst = innerStates != {} and r.rand(1.0) < 0.5
      if innerFirst:
        result.addGroup(
          "rInner", innerStates, entries = subset[E](r, 0.25), exits = subset[E](r, 0.25)
        )
      result.addGroup(
        "rOuter", regStates, entries = subset[E](r, 0.25), exits = subset[E](r, 0.25)
      )
      if innerStates != {} and not innerFirst:
        result.addGroup(
          "rInner", innerStates, entries = subset[E](r, 0.25), exits = subset[E](r, 0.25)
        )
  if addConstraints:
    var gs: seq[G]
    for g in G:
      gs.add(g)
    if gs.len >= 2:
      case r.rand(0 .. 3)
      of 0: result.addExclusive({gs[0], gs[1]})
      of 1: result.addOneOf({gs[0], gs[1]})
      of 2: result.addImplies(gs[0], gs[1])
      else:
        if gs.len >= 3:
          result.addOneOf({gs[0], gs[1]})
          result.addImplies(gs[2], gs[0])
        else:
          result.addExhaustive({gs[0], gs[1]})
  for source in S.low ..< S.high:
    for _ in 0 .. r.rand(4):
      var arrow = FsmTransition[S, T, G, E](source: source, target: S(r.rand(ord(S.high))))
      arrow.triggers.incl(T(r.rand(ord(T.high))))
      if r.rand(1.0) < 0.3:
        arrow.triggers.incl(T(r.rand(ord(T.high))))
      for g in G:
        let roll = r.rand(1.0)
        if roll < 0.2:
          arrow.guards.incl(g)
        elif roll < 0.35:
          arrow.negated.incl(g)
      arrow.effects = subset[E](r, 0.35)
      if r.rand(1.0) < 0.2:
        arrow.target = source
        arrow.internal = true
      result.addAt([arrow], FsmCodeOrigin(file: "random", line: 0))
    if r.rand(1.0) < 0.25:
      result.add FsmStateEffects[S, E](states: {source}, exit: false, effects: subset[E](r, 0.3))
    if r.rand(1.0) < 0.25:
      result.add FsmStateEffects[S, E](states: {source}, exit: true, effects: subset[E](r, 0.3))

type
  Oracle = ref object
    layout: FsmProductLayout
    facts: seq[seq[HashSet[int]]] ## facts[part][occurrence-1] -> holding guard ordinals
    counts: array[3, int]
    asked: array[3, bool]
    effects: HashSet[int]

  CtxA = ref object
    oracle: Oracle
  CtxB = ref object
    oracle: Oracle
  CtxC = ref object
    oracle: Oracle

proc evalFact(o: Oracle, part, guard: int): bool =
  o.asked[part] = true
  let occ = o.counts[part]
  if occ < o.facts[part].len:
    guard in o.facts[part][occ]
  else:
    false

proc recordEffect(o: Oracle, part, effect: int) =
  o.effects.incl(o.layout.effectId(part, effect))

proc holds(c: CtxA, g: AG): bool {.gcsafe, raises: [].} = evalFact(c.oracle, 0, ord(g))
proc holds(c: CtxB, g: BG): bool {.gcsafe, raises: [].} = evalFact(c.oracle, 1, ord(g))
proc holds(c: CtxC, g: CG): bool {.gcsafe, raises: [].} = evalFact(c.oracle, 2, ord(g))

proc runEffect(c: CtxA, e: AE) {.gcsafe, raises: [].} = recordEffect(c.oracle, 0, ord(e))
proc runEffect(c: CtxB, e: BE) {.gcsafe, raises: [].} = recordEffect(c.oracle, 1, ord(e))
proc runEffect(c: CtxC, e: CE) {.gcsafe, raises: [].} = recordEffect(c.oracle, 2, ord(e))

proc productStep(
    p: FsmProduct, state: int, trigger: int, facts: HashSet[int]
): tuple[target: int, effects: HashSet[int]] =
  if state in p.finals:
    return (state, initHashSet[int]())
  let accepted = p.stateTriggers.getOrDefault(state) + p.ambient.getOrDefault(state)
  if trigger notin accepted:
    return (state, initHashSet[int]())
  for row in p.transitions.getOrDefault(state):
    if trigger notin row.triggers:
      continue
    var ok = true
    for g in row.guards:
      if g notin facts:
        ok = false
        break
    if ok:
      for g in row.negated:
        if g in facts:
          ok = false
          break
    if ok:
      var fx: HashSet[int]
      for e in row.effects:
        fx.incl(e)
      return (row.target, fx)
  (state, initHashSet[int]())

proc partGuardsSet(o: Oracle): HashSet[int] =
  for p in 0 .. 2:
    for occ in 0 ..< o.facts[p].len:
      for g in o.facts[p][occ]:
        result.incl(o.layout.guardId(p, g, occ + 1))

proc validGuardAssignments(part: FsmModel): seq[HashSet[int]] =
  let n = part.guards.len
  for mask in 0 ..< (1 shl n):
    var tBits, fBits: FsmBits
    var s = initHashSet[int]()
    for g in 0 ..< n:
      if (mask and (1 shl g)) != 0:
        tBits.incl(g)
        s.incl(g)
      else:
        fBits.incl(g)
    if part.isSatisfiable(tBits, fBits):
      result.add(s)

proc runDifferential(): tuple[circuits, cascades, modelVerified: int] =
  var rng = initRand(20261208)
  for seed in 0 ..< 250:
    let openCircuit = (seed mod 3 == 0)
    let ma = randomMachine[AS, AT, AG, AE](
      rng, {aIn1}, addGroupFlag = true, addConstraints = (seed mod 2 == 0)
    )
    let mb = randomMachine[BS, BT, BG, BE](
      rng, {}, addGroupFlag = (seed mod 2 == 0), addConstraints = (seed mod 3 == 1)
    )
    let mc = randomMachine[CS, CT, CG, CE](
      rng, {}, addGroupFlag = false, addConstraints = false
    )

    var wires: seq[FsmWire]
    if rng.rand(1.0) < 0.8: wires.add(FsmWire(fromPart: 0, effect: ord(aToB), toPart: 1, trigger: ord(bFromA)))
    if rng.rand(1.0) < 0.7: wires.add(FsmWire(fromPart: 0, effect: ord(aToC), toPart: 2, trigger: ord(cFromA)))
    if rng.rand(1.0) < 0.6: wires.add(FsmWire(fromPart: 1, effect: ord(bToA), toPart: 0, trigger: ord(aFromB)))
    if rng.rand(1.0) < 0.6: wires.add(FsmWire(fromPart: 1, effect: ord(bToC), toPart: 2, trigger: ord(cFromB)))
    if rng.rand(1.0) < 0.5: wires.add(FsmWire(fromPart: 2, effect: ord(cToA), toPart: 0, trigger: ord(aFromC)))
    if rng.rand(1.0) < 0.5: wires.add(FsmWire(fromPart: 2, effect: ord(cToB), toPart: 1, trigger: ord(bFromC)))
    if rng.rand(1.0) < 0.4: wires.add(FsmWire(fromPart: 0, effect: ord(aRegIn), toPart: 1, trigger: ord(bFromA)))

    let circuit = FsmCircuit(
      names: @["a", "b", "c"],
      parts: @[toModel(ma), toModel(mb), toModel(mc)],
      wires: wires,
      occurrences: 2,
      open: openCircuit,
    )
    let product = compose(circuit)
    var skip = false
    for f in product.findings:
      if f.kind in {FsmCompositionKind.Livelock, FsmCompositionKind.TooManySteps, FsmCompositionKind.GuardedStart}:
        skip = true
        break
    if skip:
      continue

    if product.findings.len == 0:
      # Spot-check that verify(toModel(product)) runs cleanly without crashing on
      # arbitrary composed products with constraints and nested groups.
      let pModel = toModel(product)
      discard verify(pModel)
      inc result.modelVerified

    inc result.circuits
    let prodLayout = layoutOf(circuit.parts, circuit.occurrences)
    let validFacts = @[
      validGuardAssignments(circuit.parts[0]),
      validGuardAssignments(circuit.parts[1]),
      validGuardAssignments(circuit.parts[2]),
    ]
    let sched = FsmScheduler.new()
    let oracle = Oracle(
      layout: prodLayout,
      facts: @[
        @[initHashSet[int](), initHashSet[int]()],
        @[initHashSet[int](), initHashSet[int]()],
        @[initHashSet[int](), initHashSet[int]()],
      ],
    )
    let da = newFsmDriver(ma, CtxA(oracle: oracle), AT, sched)
    let db = newFsmDriver(mb, CtxB(oracle: oracle), BT, sched)
    let dc = newFsmDriver(mc, CtxC(oracle: oracle), CT, sched)
    let cleanCircuit = product.findings.len == 0 and verify(toModel(product)).len == 0
    if cleanCircuit:
      let verifiedNet = verifyCircuit(circuit)
      let live = verifiedNet.bindCircuit((a: da, b: db, c: dc))
      live.start()
    else:
      for w in circuit.wires:
        case w.fromPart
        of 0:
          case w.toPart
          of 0: da.wire(AE(w.effect), da, AT(w.trigger))
          of 1: da.wire(AE(w.effect), db, BT(w.trigger))
          of 2: da.wire(AE(w.effect), dc, CT(w.trigger))
          else: discard
        of 1:
          case w.toPart
          of 0: db.wire(BE(w.effect), da, AT(w.trigger))
          of 1: db.wire(BE(w.effect), db, BT(w.trigger))
          of 2: db.wire(BE(w.effect), dc, CT(w.trigger))
          else: discard
        of 2:
          case w.toPart
          of 0: dc.wire(CE(w.effect), da, AT(w.trigger))
          of 1: dc.wire(CE(w.effect), db, BT(w.trigger))
          of 2: dc.wire(CE(w.effect), dc, CT(w.trigger))
          else: discard
        else: discard
    defer:
      waitFor da.close()
      waitFor db.close()
      waitFor dc.close()

    da.onStep = proc(ev: AT, f: FsmFiredTransition[AS, AT, AG, AE]) {.gcsafe, raises: [].} =
      if oracle.asked[0]:
        inc oracle.counts[0]
        oracle.asked[0] = false
    db.onStep = proc(ev: BT, f: FsmFiredTransition[BS, BT, BG, BE]) {.gcsafe, raises: [].} =
      if oracle.asked[1]:
        inc oracle.counts[1]
        oracle.asked[1] = false
    dc.onStep = proc(ev: CT, f: FsmFiredTransition[CS, CT, CG, CE]) {.gcsafe, raises: [].} =
      if oracle.asked[2]:
        inc oracle.counts[2]
        oracle.asked[2] = false

    if not cleanCircuit:
      sched.cascade do ():
        da.start()
        db.start()
        dc.start()

    var pState = product.initial
    var expectedStart: HashSet[int]
    for e in product.startEffects:
      expectedStart.incl(e)
    doAssert @[ord(da.state), ord(db.state), ord(dc.state)] == product.partStates[pState]
    doAssert oracle.effects == expectedStart

    for _ in 0 ..< 80:
      if pState in product.finals:
        break
      let ext = (product.stateTriggers.getOrDefault(pState) + product.ambient.getOrDefault(pState)).members()
      if ext.len == 0:
        break
      let trigId = ext[rng.rand(ext.high)]
      let (partIdx, localTrig) = prodLayout.splitTrigger(trigId)
      oracle.counts = [0, 0, 0]
      oracle.asked = [false, false, false]
      oracle.effects.clear()
      for p in 0 .. 2:
        for occ in 0 .. 1:
          oracle.facts[p][occ] = validFacts[p][rng.rand(validFacts[p].high)]

      let pFacts = oracle.partGuardsSet()
      let (nextPState, expectedEffects) = productStep(product, pState, trigId, pFacts)

      case partIdx
      of 0: da.post(AT(localTrig))
      of 1: db.post(BT(localTrig))
      of 2: dc.post(CT(localTrig))
      else: discard

      inc result.cascades
      pState = nextPState
      doAssert @[ord(da.state), ord(db.state), ord(dc.state)] == product.partStates[pState]
      doAssert oracle.effects == expectedEffects

suite "Differential composition vs chronos driver":
  test "random circuits with nested groups, negated guards, and constraints match drivers cascade by cascade":
    let (circuitsRun, cascadesRun, modelVerified) = runDifferential()
    check:
      circuitsRun >= 80
      cascadesRun >= 2000
      modelVerified > 0

machine sender:
  initial First / {Pulse}
  final Last
  effects Pulse, OuterIn, InnerIn, StateIn, StateOut, InnerOut, OuterOut, Cross, Arrive
  group outer = {First, Middle}
  group inner = {First}
  group endZone = {Last}
  outer.entry / {OuterIn}
  inner.entry / {InnerIn}
  First.entry / {StateIn, Pulse}
  First.exit / {StateOut}
  inner.exit / {InnerOut}
  outer.exit / {OuterOut}
  endZone.entry / {Arrive}
  Last.entry / {Pulse}
  First -- Skip / {Pulse, Cross} --> Last
  First -- Advance --> Middle
  Middle -- Advance --> Last
  triggers First, {Skip, Advance}
  triggers Middle, Advance

machine relay:
  initial Listening
  effects Forward
  Listening -- Receive / {Forward}
  triggers Listening, Receive

machine listener:
  initial Ready
  Ready -- {Direct, Relayed}
  triggers Ready, {Direct, Relayed}

type
  Trace = ref object
    log: seq[string]
  Letter = object # An event with data for `listener`.
    trigger: ListenerTrigger

proc runEffect(c: Trace, e: SenderEffect) {.gcsafe, raises: [].} = c.log.add($e)
proc runEffect(c: Trace, e: RelayEffect) {.gcsafe, raises: [].} = c.log.add($e)

func orderedNet(): FsmCircuit =
  result = initCircuit()
  result.addPart("source", sender)
  result.addPart("middle", relay)
  result.addPart("sink", listener)
  for e in SenderEffect:
    result.addWire("source", sender, e, "middle", relay, Receive)
  result.addWire("source", sender, Pulse, "sink", listener, Direct)
  result.addWire("middle", relay, Forward, "sink", listener, Relayed)

suite "Live circuit binding":
  test "start and nested lifecycle effects keep multiplicity and FIFO fan-out":
    proc run() =
      let net = orderedNet()
      let verifiedNet = verifyCircuit(net)
      let product = compose(net)
      check product.findings.len == 0
      let trace = Trace()
      let s = FsmScheduler.new()
      let a = newFsmDriver(sender, trace, SenderTrigger, s)
      let b = newFsmDriver(relay, trace, RelayTrigger, s)
      let c = newFsmDriver(listener, trace, ListenerTrigger, s)
      c.onStep = proc(event: ListenerTrigger,
          fired: FsmFiredTransition[ListenerState, ListenerTrigger, FsmNoGuard, FsmNoEffect]) =
        trace.log.add($event)
      let live = verifiedNet.bindCircuit((source: a, middle: b, sink: c))
      live.start()
      check trace.log == @[
        "Pulse", "OuterIn", "InnerIn", "Pulse", "StateIn",
        "Forward", "Direct", "Forward", "Forward", "Forward", "Direct", "Forward",
        "Relayed", "Relayed", "Relayed", "Relayed", "Relayed"]
      check @[ord(a.state), ord(b.state), ord(c.state)] == product.partStates[product.initial]
      trace.log.setLen(0)
      a.post(Skip)
      check trace.log == @[
        "StateOut", "InnerOut", "OuterOut", "Pulse", "Cross", "Arrive", "Pulse",
        "Forward", "Forward", "Forward", "Forward", "Direct", "Forward", "Forward",
        "Forward", "Direct", "Relayed", "Relayed", "Relayed", "Relayed", "Relayed",
        "Relayed", "Relayed"]
      let target = productStep(product, product.initial, ord(Skip), initHashSet[int]()).target
      check @[ord(a.state), ord(b.state), ord(c.state)] == product.partStates[target]
      waitFor live.close()
    run()

  test "each refused binding names the part and the reason":
    proc run() =
      let net = verifyCircuit(orderedNet())
      let trace = Trace()
      let s = FsmScheduler.new()
      let a = newFsmDriver(sender, trace, SenderTrigger, s)
      let b = newFsmDriver(relay, trace, RelayTrigger, s)
      let c = newFsmDriver(listener, trace, ListenerTrigger, s)
      let payload = newFsmDriver(listener, trace, Letter, s)
      template refusal(body: untyped): string =
        block:
          var message = ""
          try:
            discard body
          except AssertionDefect as e:
            message.add(e.msg)
          message
      let absent: typeof(c) = nil
      check:
        "requires a verified circuit" in
          refusal(FsmVerifiedCircuit().bindCircuit((source: a, middle: b, sink: c)))
        "`relay` where the circuit has the part `middle`" in
          refusal(net.bindCircuit((source: a, relay: b, sink: c)))
        "`extra` where the circuit has no part" in
          refusal(net.bindCircuit((source: a, middle: b, sink: c, extra: c)))
        "got 2 drivers for 3 parts" in refusal(net.bindCircuit((source: a, middle: b)))
        "the part `sink` is nil" in
          refusal(net.bindCircuit((source: a, middle: b, sink: absent)))
        "`sink` takes payload events" in
          refusal(net.bindCircuit((source: a, middle: b, sink: payload)))
      var twins = initCircuit()
      twins.addPart("one", relay)
      twins.addPart("two", relay)
      let verifiedTwins = verifyCircuit(twins)
      check "`two` is the driver of another part too" in
        refusal(verifiedTwins.bindCircuit((one: b, two: b)))
      # A timer emitting a wired trigger on a closed circuit is refused at bind time.
      let timedSink = newFsmDriver(listener, trace, ListenerTrigger, s)
      timedSink.after(Ready, 1.seconds, Direct)
      check "timer emitting wired trigger `Direct` on a closed circuit" in
        refusal(net.bindCircuit((source: a, middle: b, sink: timedSink)))
      waitFor timedSink.close()
      # A driver that cannot run the circuit from its beginning.
      waitFor c.close()
      let begun = newFsmDriver(listener, trace, ListenerTrigger, s)
      begun.start()
      let saved = newFsmDriver(listener, trace, ListenerTrigger, s).restore(Ready)
      let queued = newFsmDriver(listener, trace, ListenerTrigger, s)
      check:
        "the part `sink` is closed" in
          refusal(net.bindCircuit((source: a, middle: b, sink: c)))
        "the part `sink` has begun; bind the circuit before `start` and `restore`" in
          refusal(net.bindCircuit((source: a, middle: b, sink: begun)))
        "the part `sink` has begun" in
          refusal(net.bindCircuit((source: a, middle: b, sink: saved)))
      var queuedErr = ""
      s.cascade do ():
        queued.start()
        queuedErr = refusal(net.bindCircuit((source: a, middle: b, sink: queued)))
      check "the part `sink` has begun" in queuedErr
      waitFor begun.pause()
      check "the part `sink` has begun" in
        refusal(net.bindCircuit((source: a, middle: b, sink: begun)))
      # No refusal left a wire behind.
      s.cascade do ():
        a.start()
        b.start()
      check "Forward" notin trace.log
      for d in [begun, saved, queued]:
        waitFor d.close()
      waitFor a.close()
      waitFor b.close()
      waitFor payload.close()
    run()

  test "a driver is bound one time, restore after bind resumes in live.start, and closed timers are rejected":
    let net = verifyCircuit(orderedNet())
    let trace = Trace()
    let s = FsmScheduler.new()
    let a = newFsmDriver(sender, trace, SenderTrigger, s)
    let b = newFsmDriver(relay, trace, RelayTrigger, s)
    let c = newFsmDriver(listener, trace, ListenerTrigger, s)
    let fresh = newFsmDriver(sender, trace, SenderTrigger, s)
    let live = net.bindCircuit((source: a, middle: b, sink: c))
    for source in [a, fresh]:
      var message = ""
      try:
        discard net.bindCircuit((source: source, middle: b, sink: c))
      except AssertionDefect as e:
        message = e.msg
      let part = if source == a: "source" else: "middle"
      check ("the part `" & part & "` is bound to a circuit already") in message
    # Adding a timer for a wired trigger after binding a closed circuit raises.
    expect AssertionDefect:
      c.after(Ready, 1.seconds, Direct)
    # The refused bindings did not count for `fresh`, and `restore` after bind resumes in `live.start()`.
    let single = verifyCircuit(block:
      var net = initCircuit()
      net.addPart("source", sender)
      net
    )
    let singleLive = single.bindCircuit((source: fresh))
    discard fresh.restore(Middle)
    singleLive.start()
    check fresh.isRunning and fresh.state == Middle
    waitFor singleLive.pause()
    check fresh.isPaused
    singleLive.resume()
    check fresh.isRunning
    live.start()
    check trace.log.count("Forward") == 5
    waitFor singleLive.close()
    waitFor live.close()

  test "a machine that is declared on other lines is the same machine":
    # The same two rows as `relay`, in other places, and one with another row.
    var elsewhere = FsmMachine[RelayState, RelayTrigger, FsmNoGuard, RelayEffect].init(
      initial = Listening
    )
    for arrow in relay.transitions(Listening):
      elsewhere.add(arrow)
    elsewhere.setTriggers(Listening, {Receive})
    check:
      elsewhere.origin(Listening, 0) != relay.origin(Listening, 0)
      elsewhere.origin(Listening, 0).line > 0
    var other = elsewhere
    other.setTriggers(Listening, {})
    let trace = Trace()
    let s = FsmScheduler.new()
    let a = newFsmDriver(sender, trace, SenderTrigger, s)
    let b = newFsmDriver(elsewhere, trace, RelayTrigger, s)
    let wrong = newFsmDriver(other, trace, RelayTrigger, s)
    let c = newFsmDriver(listener, trace, ListenerTrigger, s)
    let net = verifyCircuit(orderedNet())
    expect AssertionDefect:
      discard net.bindCircuit((source: a, middle: wrong, sink: c))
    let live = net.bindCircuit((source: a, middle: b, sink: c))
    live.start()
    check trace.log.count("Forward") == 5
    waitFor live.close()
    waitFor wrong.close()

  test "a mismatched machine or scheduler rejects the whole binding":
    proc run() =
      let net = verifyCircuit(orderedNet())
      let trace = Trace()
      let s = FsmScheduler.new()
      let a = newFsmDriver(sender, trace, SenderTrigger, s)
      let b = newFsmDriver(relay, trace, RelayTrigger, s)
      var changed = listener
      changed.final = {ListenerState.Ready}
      let wrong = newFsmDriver(changed, trace, ListenerTrigger, s)
      let separate = newFsmDriver(listener, trace, ListenerTrigger)
      expect AssertionDefect:
        discard net.bindCircuit((source: a, middle: b, sink: wrong))
      expect AssertionDefect:
        discard net.bindCircuit((source: a, middle: b, sink: separate))
      s.cascade do ():
        a.start()
        b.start()
      check "Forward" notin trace.log
      waitFor a.close()
      waitFor b.close()
    run()
