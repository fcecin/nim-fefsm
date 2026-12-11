## Differential test verifying that `fefsm/fsm_composition` (`FsmProduct`) and live
## `fefsm/fsm_driver` instances sharing a `FsmScheduler` produce identical part states
## and effect sets across random 3-machine circuits (including positive/negated
## guards, state effects, regions, start effects, internal transitions, and
## open/closed circuits).

import std/[random, sets, tables, unittest]
import fefsm, fefsm/fsm_driver, fefsm/fsm_composition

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
    r: var Rand, ambient: set[T], addRegionFlag: bool, addConstraints: bool
): FsmMachine[S, T, G, E] =
  result = FsmMachine[S, T, G, E].init(initial = S.low, final = {S.high}, ambient = ambient)
  if r.rand(1.0) < 0.3:
    result.startEffects = subset[E](r, 0.3)
  if addRegionFlag:
    var regStates: set[S]
    for s in S.low ..< S.high:
      if r.rand(1.0) < 0.65:
        regStates.incl(s)
    if regStates != {}:
      # When outer has >= 2 states, sometimes create a nested inner region and
      # randomly declare inner BEFORE outer to exercise laminar normalization.
      var innerStates: set[S]
      if regStates.card >= 2 and r.rand(1.0) < 0.6:
        for s in regStates:
          innerStates.incl(s)
          break
      let innerFirst = innerStates != {} and r.rand(1.0) < 0.5
      if innerFirst:
        result.addRegion(
          "rInner", innerStates, entries = subset[E](r, 0.25), exits = subset[E](r, 0.25)
        )
      result.addRegion(
        "rOuter", regStates, entries = subset[E](r, 0.25), exits = subset[E](r, 0.25)
      )
      if innerStates != {} and not innerFirst:
        result.addRegion(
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
    wires: seq[FsmWire]
    facts: seq[seq[HashSet[int]]] ## facts[part][occurrence-1] -> holding guard ordinals
    counts: array[3, int]
    asked: array[3, bool]
    effects: HashSet[int]
    postA: proc(t: AT) {.gcsafe, raises: [].}
    postB: proc(t: BT) {.gcsafe, raises: [].}
    postC: proc(t: CT) {.gcsafe, raises: [].}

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

proc emitWires(o: Oracle, part, effect: int) =
  o.effects.incl(o.layout.effectId(part, effect))
  for w in o.wires:
    if w.fromPart == part and w.effect == effect:
      case w.toPart
      of 0: o.postA(AT(w.trigger))
      of 1: o.postB(BT(w.trigger))
      of 2: o.postC(CT(w.trigger))
      else: discard

proc holds(c: CtxA, g: AG): bool {.gcsafe, raises: [].} = evalFact(c.oracle, 0, ord(g))
proc holds(c: CtxB, g: BG): bool {.gcsafe, raises: [].} = evalFact(c.oracle, 1, ord(g))
proc holds(c: CtxC, g: CG): bool {.gcsafe, raises: [].} = evalFact(c.oracle, 2, ord(g))

proc runEffect(c: CtxA, e: AE) {.gcsafe, raises: [].} = emitWires(c.oracle, 0, ord(e))
proc runEffect(c: CtxB, e: BE) {.gcsafe, raises: [].} = emitWires(c.oracle, 1, ord(e))
proc runEffect(c: CtxC, e: CE) {.gcsafe, raises: [].} = emitWires(c.oracle, 2, ord(e))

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
      rng, {aIn1}, addRegionFlag = true, addConstraints = (seed mod 2 == 0)
    )
    let mb = randomMachine[BS, BT, BG, BE](
      rng, {}, addRegionFlag = (seed mod 2 == 0), addConstraints = (seed mod 3 == 1)
    )
    let mc = randomMachine[CS, CT, CG, CE](
      rng, {}, addRegionFlag = false, addConstraints = false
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
      # arbitrary composed products with constraints and nested regions.
      let pModel = toModel(product)
      let mf = verify(pModel)
      if product.finals.len > 0 and product.traps().len == 0:
        for f in mf:
          doAssert f.kind != FsmFindingKind.Trap
      inc result.modelVerified

    inc result.circuits
    let validFacts = @[
      validGuardAssignments(circuit.parts[0]),
      validGuardAssignments(circuit.parts[1]),
      validGuardAssignments(circuit.parts[2]),
    ]
    let sched = FsmScheduler.new()
    let oracle = Oracle(
      layout: product.layout,
      wires: wires,
      facts: @[
        @[initHashSet[int](), initHashSet[int]()],
        @[initHashSet[int](), initHashSet[int]()],
        @[initHashSet[int](), initHashSet[int]()],
      ],
    )
    let da = newFsmDriver(ma, CtxA(oracle: oracle), AT, sched)
    let db = newFsmDriver(mb, CtxB(oracle: oracle), BT, sched)
    let dc = newFsmDriver(mc, CtxC(oracle: oracle), CT, sched)
    oracle.postA = proc(t: AT) {.gcsafe, raises: [].} = da.post(t)
    oracle.postB = proc(t: BT) {.gcsafe, raises: [].} = db.post(t)
    oracle.postC = proc(t: CT) {.gcsafe, raises: [].} = dc.post(t)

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

    sched.cascade:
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
      let (partIdx, localTrig) = product.layout.splitTrigger(trigId)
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
  test "random circuits with nested regions, negated guards, and constraints match drivers cascade by cascade":
    let (circuitsRun, cascadesRun, modelVerified) = runDifferential()
    check:
      circuitsRun >= 80
      cascadesRun >= 2000
      modelVerified > 0
