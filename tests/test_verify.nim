## Verification tests covering all 10 FindingKinds, negated guards, guard
## constraints, multi-row shadowing, outcomes, targets, fixedTarget, reachable,
## path, and the candidate guard limit.

import std/[sequtils, strutils, unittest]
import fefsm, fefsm/fsm_composition

type
  S = enum
    Idle
    Wait
    Run
    Stuck
    Ghost
    Done

  T = enum
    Go
    Tick
    Cancel
    Extra

  G = enum
    A
    B
    C

  E = enum
    Fx

notation(S, T, G, E)

type
  M = FsmMachine[S, T, G, E]
  VerifyDummyCtx = object

proc holds(c: VerifyDummyCtx, g: G): bool =
  true

machine g16Mach:
  initial Idle
  final Done
  guards K0, K1, K2, K3, K4, K5, K6, K7, K8, K9, K10, K11, K12, K13, K14, K15
  Idle -- Go[K0] --> Done
  Idle -- Go[K1] --> Done
  Idle -- Go[K2] --> Done
  Idle -- Go[K3] --> Done
  Idle -- Go[K4] --> Done
  Idle -- Go[K5] --> Done
  Idle -- Go[K6] --> Done
  Idle -- Go[K7] --> Done
  Idle -- Go[K8] --> Done
  Idle -- Go[K9] --> Done
  Idle -- Go[K10] --> Done
  Idle -- Go[K11] --> Done
  Idle -- Go[K12] --> Done
  Idle -- Go[K13] --> Done
  Idle -- Go[K14] --> Done
  Idle -- Go[K15] --> Done
  Idle -- Go --> Done
  triggers Idle, Go

func kinds(findings: seq[FsmFinding[S, T, G, E]]): seq[FsmFindingKind] =
  findings.mapIt(it.kind)

suite "Verification":
  test "detects Unhandled with widest failing fact set and shortest path":
    let m = M.build(initial = Idle, final = {Done}):
      Idle -- Go --> Wait
      Wait -- Tick[A] --> Done
      triggers Idle, Go
      triggers Wait, Tick
    let fs = m.verify()
    check:
      fs.kinds == @[FsmFindingKind.Unhandled]
      fs[0].state == Wait
      fs[0].triggers == {Tick}
      fs[0].facts == {}
      fs[0].path.len == 1
      "unhandled: state Wait" in $fs[0]

  test "detects Impossible transitions (self-contradictory or violating constraints)":
    let m1 = M.build(initial = Idle, final = {Done}):
      Idle -- Go[A, !A] --> Done
      Idle -- Go --> Done
    let fs1 = m1.verify()
    check:
      fs1.kinds == @[FsmFindingKind.Impossible]
      "impossible:" in $fs1[0]

    let m2 = M.build(initial = Idle, final = {Done}):
      exclusive {A, B}
      Idle -- Go[A, B] --> Done
      Idle -- Go --> Done
    let fs2 = m2.verify()
    check fs2.kinds == @[FsmFindingKind.Impossible]

    let m3 = M.build(initial = Idle, final = {Done}):
      implies A, B
      Idle -- Go[A, !B] --> Done
      Idle -- Go --> Done
    let fs3 = m3.verify()
    check fs3.kinds == @[FsmFindingKind.Impossible]

  test "detects single-row, multi-row, and constraint-induced Shadowed transitions":
    # Single-row shadowing
    let m1 = M.build(initial = Idle, final = {Done}):
      Idle -- Go --> Done
      Idle -- Go[A] --> Done
    let fs1 = m1.verify()
    check:
      fs1.kinds == @[FsmFindingKind.Shadowed]
      fs1[0].earlier.line > 0

    # Multi-row shadowing: [A] + [!A] completely cover unguarded fallback!
    let m2 = M.build(initial = Idle, final = {Done}):
      Idle -- Go[A] --> Done
      Idle -- Go[!A] --> Done
      Idle -- Go --> Done
    let fs2 = m2.verify()
    check:
      fs2.kinds == @[FsmFindingKind.Shadowed]
      fs2[0].rank == 2
      "earlier transitions and guard constraints" in $fs2[0]

    # Constraint-induced shadowing: oneOf {A, B} covers fallback
    let m3 = M.build(initial = Idle, final = {Done}):
      oneOf {A, B}
      Idle -- Go[A] --> Done
      Idle -- Go[B] --> Done
      Idle -- Go --> Done
    let fs3 = m3.verify()
    check fs3.kinds == @[FsmFindingKind.Shadowed]

  test "guard constraints eliminate false Unhandled findings":
    let m = M.build(initial = Idle, final = {Done}):
      oneOf {A, B, C}
      Idle -- Go[A] --> Done
      Idle -- Go[B] --> Done
      Idle -- Go[C] --> Done
      triggers Idle, Go
    check m.verify().len == 0

  test "detects Empty, Undeclared, Unreachable, FinalExit, FinalTriggers, Trap, and DeadEnd":
    # Empty
    var mEmpty = M.init(initial = Idle, final = {Done})
    mEmpty.add Idle -- Go --> Done
    mEmpty.addAt([FsmTransition[S, T, G, E](source: Idle, target: Done)], FsmCodeOrigin(file: "t", line: 1))
    check mEmpty.verify().kinds == @[FsmFindingKind.Empty]

    # Undeclared
    let mUndec = M.build(initial = Idle, final = {Done}):
      Idle -- Go --> Done
      Idle -- Extra --> Done
      triggers Idle, Go
    check mUndec.verify().kinds == @[FsmFindingKind.Undeclared]

    # Unreachable (including states only named in a region or single transition)
    let mUnreach = M.build(initial = Idle, final = {Done}):
      region unused = {Ghost}
      Idle -- Go --> Done
      Ghost -- Go --> Done
    let unreachF = mUnreach.verify()
    check:
      unreachF.kinds == @[FsmFindingKind.Unreachable]
      unreachF[0].state == Ghost
      "Transition out of Ghost" in $unreachF
      "FsmTransition out of" notin $unreachF

    # FinalExit and FinalTriggers
    let mFinal = M.build(initial = Idle, final = {Done}):
      Idle -- Go --> Done
      Done -- Go --> Idle
      triggers Idle, Go
      triggers Done, Go
    check:
      FsmFindingKind.FinalExit in mFinal.verify().kinds
      FsmFindingKind.FinalTriggers in mFinal.verify().kinds

    # Trap (ambient trigger cannot rescue a trap)
    let mTrap = M.build(initial = Idle, final = {Done}, ambient = {Cancel}):
      {Idle, Stuck} -- Cancel --> Done
      Idle -- Go --> Stuck
      Stuck -- Tick --> Stuck
      triggers Idle, {Go, Cancel}
      triggers Stuck, Tick
    check:
      mTrap.verify().kinds == @[FsmFindingKind.Trap]
      mTrap.verify()[0].state == Stuck

    # DeadEnd (no final states, reachable state with no local trigger)
    let mDead = M.build(initial = Idle, ambient = {Cancel}):
      {Idle, Stuck} -- Cancel --> Idle
      Idle -- Go --> Stuck
      triggers Idle, Go
      triggers Stuck, {}
    check:
      mDead.verify().kinds == @[FsmFindingKind.DeadEnd]
      mDead.verify()[0].state == Stuck

  test "targets, fixedTarget, reachable, and path respect guards and constraints":
    let m = M.build(initial = Idle, final = {Done}):
      exclusive {A, B}
      Idle -- Go[A] --> Wait
      Idle -- Go[B] --> Run
      Idle -- Go --> Wait
      Wait -- Tick --> Done
      Run -- Tick --> Done
    check:
      m.targets(Idle, Go) == {Wait, Run}
      m.fixedTarget(Idle, Go).isNone()
      m.fixedTarget(Wait, Tick) == some(Done)
      m.reachable() == {Idle, Wait, Run, Done}
      m.path(Done).get().len == 2

  test "more than FsmMaxCandidateGuards stops verification with clear message":
    type Many = enum
      g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16
    var m = FsmMachine[S, T, Many, FsmNoEffect].init(initial = Idle, final = {Done})
    var all: set[Many]
    for g in Many:
      all.incl(g)
    m.addAt([FsmTransition[S, T, Many, FsmNoEffect](source: Idle, triggers: {Go}, guards: all, target: Done)], FsmCodeOrigin(file: "x", line: 1))
    expect AssertionDefect:
      discard m.verify()

  test "verify(FsmModel) detects all 10 FindingKinds matching typed verify":
    func modelKinds(fs: seq[FsmModelFinding]): seq[FsmFindingKind] =
      fs.mapIt(it.kind)

    # Clean verified machine -> 0 findings on model
    let clean = M.build(initial = Idle, final = {Done}):
      oneOf {A, B}
      Idle -- Go[A] --> Wait
      Idle -- Go[B] --> Done
      Wait -- Tick --> Done
      triggers Idle, Go
      triggers Wait, Tick
    check verify(toModel(clean)).len == 0

    # Unhandled
    let mUnh = M.build(initial = Idle, final = {Done}):
      Idle -- Go --> Wait
      Wait -- Tick[A] --> Done
      triggers Idle, Go
      triggers Wait, Tick
    let mfUnh = verify(toModel(mUnh))
    check:
      mfUnh.modelKinds == @[FsmFindingKind.Unhandled]
      "unhandled: state Wait" in $mfUnh

    # Impossible (self-contradictory and constraint-violating)
    let mImp1 = M.build(initial = Idle, final = {Done}):
      Idle -- Go[A, !A] --> Done
      Idle -- Go --> Done
    let mImp2 = M.build(initial = Idle, final = {Done}):
      exclusive {A, B}
      Idle -- Go[A, B] --> Done
      Idle -- Go --> Done
    check:
      verify(toModel(mImp1)).modelKinds == @[FsmFindingKind.Impossible]
      verify(toModel(mImp2)).modelKinds == @[FsmFindingKind.Impossible]

    # Shadowed (single-row and multi-row constraint-induced)
    let mShad = M.build(initial = Idle, final = {Done}):
      oneOf {A, B}
      Idle -- Go[A] --> Done
      Idle -- Go[B] --> Done
      Idle -- Go --> Done
    check verify(toModel(mShad)).modelKinds == @[FsmFindingKind.Shadowed]

    # Empty
    var mEmpty = M.init(initial = Idle, final = {Done})
    mEmpty.add Idle -- Go --> Done
    mEmpty.addAt([FsmTransition[S, T, G, E](source: Idle, target: Done)], FsmCodeOrigin(file: "t", line: 1))
    check verify(toModel(mEmpty)).modelKinds == @[FsmFindingKind.Empty]

    # Undeclared
    let mUndec = M.build(initial = Idle, final = {Done}):
      Idle -- Go --> Done
      Idle -- Extra --> Done
      triggers Idle, Go
    check verify(toModel(mUndec)).modelKinds == @[FsmFindingKind.Undeclared]

    # Unreachable
    let mUnreach = M.build(initial = Idle, final = {Done}):
      region unused = {Ghost}
      Idle -- Go --> Done
    check verify(toModel(mUnreach)).modelKinds == @[FsmFindingKind.Unreachable]

    # FinalExit and FinalTriggers
    let mFinal = M.build(initial = Idle, final = {Done}):
      Idle -- Go --> Done
      Done -- Go --> Idle
      triggers Idle, Go
      triggers Done, Go
    let mfFinal = verify(toModel(mFinal)).modelKinds
    check:
      FsmFindingKind.FinalExit in mfFinal
      FsmFindingKind.FinalTriggers in mfFinal

    # Trap
    let mTrap = M.build(initial = Idle, final = {Done}, ambient = {Cancel}):
      {Idle, Stuck} -- Cancel --> Done
      Idle -- Go --> Stuck
      Stuck -- Tick --> Stuck
      triggers Idle, {Go, Cancel}
      triggers Stuck, Tick
    check verify(toModel(mTrap)).modelKinds == @[FsmFindingKind.Trap]

    # DeadEnd
    let mDead = M.build(initial = Idle, ambient = {Cancel}):
      {Idle, Stuck} -- Cancel --> Idle
      Idle -- Go --> Stuck
      triggers Idle, Go
      triggers Stuck, {}
    check verify(toModel(mDead)).modelKinds == @[FsmFindingKind.DeadEnd]

  test "verify(toModel(product)) verifies composed products directly":
    # Clean client-server circuit -> 0 findings
    let client = M.build(initial = Idle, final = {Done}):
      Idle -- Go / {Fx} --> Wait
      Wait -- Tick --> Done
      triggers Idle, Go
      triggers Wait, Tick
    let server = M.build(initial = Idle, final = {Done}):
      Idle -- Go / {Fx} --> Done
      triggers Idle, Go
    let cleanCircuit = FsmCircuit(
      names: @["c", "s"],
      parts: @[toModel(client), toModel(server)],
      wires: @[
        FsmWire(fromPart: 0, effect: ord(Fx), toPart: 1, trigger: ord(Go)),
        FsmWire(fromPart: 1, effect: ord(Fx), toPart: 0, trigger: ord(Tick)),
      ],
    )
    let pClean = compose(cleanCircuit)
    check:
      pClean.findings.len == 0
      verify(toModel(pClean)).len == 0

    # Trapped product: server only replies on branch A; branch B enters Stuck with no reply.
    let clientTrap = M.build(initial = Idle, final = {Done}):
      Idle -- Go[A] / {Fx} --> Wait
      Idle -- Go[!A] --> Stuck
      Wait -- Tick --> Done
      Stuck -- Tick --> Done
      triggers Idle, Go
      triggers Wait, Tick
      triggers Stuck, Tick
    let trapCircuit = FsmCircuit(
      names: @["c", "s"],
      parts: @[toModel(clientTrap), toModel(server)],
      wires: @[
        FsmWire(fromPart: 0, effect: ord(Fx), toPart: 1, trigger: ord(Go)),
        FsmWire(fromPart: 1, effect: ord(Fx), toPart: 0, trigger: ord(Tick)),
      ],
    )
    let pTrap = compose(trapCircuit)
    check FsmFindingKind.Trap in verify(toModel(pTrap)).mapIt(it.kind)

    # FsmProduct with an unverified part having an unhandled guarded external trigger.
    let partUnh = M.build(initial = Idle, final = {Done}):
      Idle -- Go[A] / {Fx} --> Done
      triggers Idle, Go
    let unhCircuit = FsmCircuit(
      names: @["c", "s"],
      parts: @[toModel(partUnh), toModel(server)],
      wires: @[FsmWire(fromPart: 0, effect: ord(Fx), toPart: 1, trigger: ord(Go))],
    )
    let pUnh = compose(unhCircuit)
    check FsmFindingKind.Unhandled in verify(toModel(pUnh)).mapIt(it.kind)

  test "verify(FsmModel) matches typed verify findings, origins, empty ambient, and guardLimitProblem":
    # Multi-row shadowing, unreachable state with transition origin, and empty-ambient unreachable state.
    var m = M.build(initial = Idle, final = {Done}):
      Idle -- Go[A] --> Done
      Idle -- Go[A, B] --> Wait
      Idle -- Go[A, C] --> Run
      Idle -- Go --> Done
      Wait -- Tick --> Done
      Run -- Tick --> Done
      Stuck -- Go --> Done
      triggers Idle, Go
      triggers Wait, Tick
      triggers Run, Tick
      triggers Stuck, Go
    m.setAmbient(Ghost, {})

    let typedFindings = verify(m)
    let modelFindings = verify(toModel(m))
    check:
      typedFindings.mapIt((it.kind, it.earlier, $it)) ==
        modelFindings.mapIt((it.kind, it.earlier, $it))
      modelFindings.filterIt(it.kind == FsmFindingKind.Shadowed).len == 2
      modelFindings.filterIt(it.kind == FsmFindingKind.Shadowed).allIt(it.earlier.line > 0)
      modelFindings.filterIt(it.kind == FsmFindingKind.Unreachable).len == 4

    # Empty origin must not emit a bogus `(0): ` prefix.
    var mNoOrig = M.init(initial = Idle, final = {Done})
    mNoOrig.add FsmTransition[S, T, G, E](source: Idle, triggers: {Go}, guards: {A}, target: Done)
    mNoOrig.setTriggers(Idle, {Go})
    let fTyped = verify(mNoOrig)
    let fModel = verify(toModel(mNoOrig))
    check:
      fTyped.len == 1
      "(0):" notin $fTyped[0]
      fTyped.mapIt($it) == fModel.mapIt($it)

    # guardLimitProblem matches on FsmModel too.
    type
      BigG = enum
        G0, G1, G2, G3, G4, G5, G6, G7, G8, G9, G10, G11, G12, G13, G14, G15, G16
      BigM = FsmMachine[S, T, BigG, FsmNoEffect]
    var mBig = BigM.init(initial = Idle, final = {Done})
    for g in BigG:
      mBig.add FsmTransition[S, T, BigG, FsmNoEffect](
        source: Idle, triggers: {Go}, guards: {g}, target: Done
      )
    mBig.add FsmTransition[S, T, BigG, FsmNoEffect](source: Idle, triggers: {Go}, target: Done)
    mBig.setTriggers(Idle, {Go})
    check:
      mBig.guardLimitProblem().len > 0
      toModel(mBig).guardLimitProblem().len > 0
      mBig.guardLimitProblem() == toModel(mBig).guardLimitProblem()

  test "verify(toModel(product)) catches Trap when closed circuit reaches zero final states, and rejects empty FsmModel":
    # Both parts declare final states, yet no product final state is reachable (client loops forever).
    let loopPart = M.build(initial = Idle, final = {Done}):
      Idle -- Go --> Idle
      triggers Idle, Go
    let closedCircuit = FsmCircuit(names: @["p"], parts: @[toModel(loopPart)])
    let prod = compose(closedCircuit)
    let mf = verify(toModel(prod))
    check:
      prod.finals.len == 0
      prod.traps().len == 1
      FsmFindingKind.Trap in mf.mapIt(it.kind)

    expect AssertionDefect:
      discard verify(FsmModel())

  test "compile-time verified handles 16 guards on a single pair within Nim VM limits":
    check:
      g16Mach.initial == G16MachState.Idle
      g16Mach.verify().len == 0

  test "typed verify and verify(FsmModel) produce identical minimal-cardinality witnesses via Gray-code parity":
    # In Gray-code order, {A, B} could be visited before {B} on Idle -- Go[B] --> Wait.
    # Both typed verify and verify(FsmModel) must choose the minimal fact set {B} (not {A, B}).
    let m = M.build(initial = Idle, final = {Done}):
      Idle -- Go[B] --> Wait
      Idle -- Go[A] --> Run
      Idle -- Go --> Done
      Wait -- Tick[A] --> Done
      Run -- Tick --> Done
      triggers Idle, Go
      triggers Wait, Tick
      triggers Run, Tick
    let tf = verify(m)
    let mf = verify(toModel(m))
    check:
      tf.len == 1
      mf.len == 1
      tf[0].kind == FsmFindingKind.Unhandled
      mf[0].kind == FsmFindingKind.Unhandled
      tf[0].path.len == 1
      tf[0].path[0].facts == {B}
      mf[0].path.len == 1
      mf[0].path[0].facts == toBits([ord(B)])
      $tf[0] == $mf[0]

  test "verify(FsmModel) rejects malformed model arrays and out-of-range indices":
    let baseM = M.build(initial = Idle, final = {Done}):
      Idle -- Go[A] / {Fx} --> Done
      Idle -- Go --> Done
      triggers Idle, Go
    let base = toModel(baseM)
    var badEntries = base
    badEntries.entries.setLen(0)
    expect AssertionDefect:
      discard verify(badEntries)

    var badExits = base
    badExits.exits.setLen(0)
    expect AssertionDefect:
      discard verify(badExits)

    var badTarget = base
    badTarget.transitions[0][0].target = 99
    expect AssertionDefect:
      discard verify(badTarget)

    var badTrigger = base
    badTrigger.transitions[0][0].triggers.incl(99)
    expect AssertionDefect:
      discard verify(badTrigger)

    var badGuard = base
    badGuard.transitions[0][0].guards = @[99]
    expect AssertionDefect:
      discard verify(badGuard)

    var badNegated = base
    badNegated.transitions[0][0].negated = @[-1]
    expect AssertionDefect:
      discard verify(badNegated)

    var badEffect = base
    badEffect.transitions[0][0].effects = @[99]
    expect AssertionDefect:
      discard verify(badEffect)

    var badFinal = base
    badFinal.final.incl(99)
    expect AssertionDefect:
      discard verify(badFinal)

    var badStateTrig = base
    badStateTrig.stateTriggers[0].incl(99)
    expect AssertionDefect:
      discard verify(badStateTrig)

    var badAmbient = base
    badAmbient.ambient[0].incl(99)
    expect AssertionDefect:
      discard verify(badAmbient)

    var badStartFx = base
    badStartFx.startEffects = @[99]
    expect AssertionDefect:
      discard verify(badStartFx)

    var badEntry = base
    badEntry.entries[0] = @[99]
    expect AssertionDefect:
      discard verify(badEntry)

    var badExit = base
    badExit.exits[0] = @[99]
    expect AssertionDefect:
      discard verify(badExit)

    var badRegion = base
    badRegion.regions = @[FsmModelRegion(name: "r", states: toBits([99]))]
    expect AssertionDefect:
      discard verify(badRegion)

    var badExcl = base
    badExcl.exclusives = @[toBits([99])]
    expect AssertionDefect:
      discard verify(badExcl)

    var badExh = base
    badExh.exhaustives = @[toBits([99])]
    expect AssertionDefect:
      discard verify(badExh)

    var badImp = base
    badImp.implications = @[(0, 99)]
    expect AssertionDefect:
      discard verify(badImp)

  test "verify catches globally contradictory guard constraints and core resolve never exits final states":
    let mContra = M.build(initial = Done, final = {Done}):
      exhaustive {A}
      implies A, B
      exclusive {A, B}
    let tf = verify(mContra)
    let mf = verify(toModel(mContra))
    check:
      tf.len == 1
      tf[0].kind == FsmFindingKind.Impossible
      "contradictory" in $tf[0]
      mf.len == 1
      mf[0].kind == FsmFindingKind.Impossible
      $mf[0] == $tf[0]

    # Even on an unverified machine with a FinalExit row, core resolve refuses to leave a final state.
    let mFinalExit = M.build(initial = Done, final = {Done}):
      Done -- Go --> Idle
    var dummy: VerifyDummyCtx
    let fired = mFinalExit.resolve(dummy, Done, Go, {Go})
    check not fired.handled

  test "guard constraint SAT solver enforces FsmMaxSatNodes cap on exponential instances":
    # Regression: solveGuardConstraints previously had no node limit on DPLL branching,
    # allowing pathological unsatisfiable guard constraints to hang the Nim VM or runtime
    # indefinitely. Pigeonhole principle PHP(10, 9) (10 pigeons into 9 holes: 90 guards,
    # 10 exhaustives of size 9, 9 exclusives of size 10; 9! = 362,880 > FsmMaxSatNodes)
    # must fail fast with AssertionDefect instead of hanging.
    const
      pigeons = 10
      holes = 9
    var model = FsmModel(
      states: @["Idle", "Done"],
      triggers: @["Go"],
      guards: newSeq[string](pigeons * holes),
      initial: 0,
      final: toBits([1]),
      transitions: @[@[FsmModelTransition(triggers: toBits([0]), target: 1)], @[]],
      stateTriggers: @[toBits([0]), FsmBits()],
      declared: toBits([0]),
      ambient: @[FsmBits(), FsmBits()],
      entries: @[@[], @[]],
      exits: @[@[], @[]],
    )
    for i in 0 ..< pigeons * holes:
      model.guards[i] = "p" & $i
    for p in 0 ..< pigeons:
      var row: FsmBits
      for h in 0 ..< holes:
        row.incl(p * holes + h)
      model.exhaustives.add(row)
    for h in 0 ..< holes:
      var col: FsmBits
      for p in 0 ..< pigeons:
        col.incl(p * holes + h)
      model.exclusives.add(col)
    expect AssertionDefect:
      discard model.isSatisfiable(FsmBits(), FsmBits())
