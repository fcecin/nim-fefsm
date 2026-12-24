## Verification tests covering all 10 FindingKinds, negated guards, guard
## constraints, multi-row shadowing, outcomes, targets, fixedTarget, reachable,
## path, and the candidate guard limit.

import std/[options, random, sequtils, strutils, unittest]
import fefsm, fefsm/[fsm_composition, fsm_erasure]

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

  LowState = enum LowIdle = 1, LowBusy, LowDone
  LowTrigger = enum LowGo = 1
  LowMachine = FsmMachine[LowState, LowTrigger, FsmNoGuard, FsmNoEffect]

func `$`(state: LowState): string {.used.} =
  case ord(state)
  of 1: "LowIdle"
  of 2: "LowBusy"
  of 3: "LowDone"
  else: raiseAssert "LowState has no value " & $ord(state)

proc randomSet[X: enum](rng: var Rand, chance: float): set[X] =
  ## Each value of `X` with the probability `chance`.
  for x in X:
    if rng.rand(1.0) < chance:
      result.incl(x)

proc randomMachine(rng: var Rand): M =
  ## A machine with no care for its rules: rows out of final states, empty
  ## trigger sets, guards that contradict, triggers and ambient triggers on
  ## any state, groups and guard constraints. `verify` has much to find.
  proc state(rng: var Rand): S =
    S(rng.rand(S.high.ord))

  proc fx(rng: var Rand): set[E] =
    if rng.rand(2) == 0: {Fx} else: {}

  let final: set[S] =
    if rng.rand(4) == 0: {} else: randomSet[S](rng, 0.25)
  result = M.init(
    initial = rng.state,
    final = final,
    ambient = randomSet[T](rng, 0.25),
    startEffects = rng.fx,
  )

  # Groups: one, or one with a strict part of it, or two apart.
  let outer = randomSet[S](rng, 0.5)
  if outer != {} and rng.rand(2) > 0:
    result.addGroup("outer", outer, entries = rng.fx, exits = rng.fx)
    case rng.rand(2)
    of 0:
      if outer.card >= 2:
        var inner = outer
        for st in outer:
          inner.excl(st)
          break
        result.addGroup("inner", inner, entries = rng.fx, exits = rng.fx)
    of 1:
      let side = {S.low .. S.high} - outer
      if side != {}:
        result.addGroup("side", side, entries = rng.fx, exits = rng.fx)
    else:
      discard

  case rng.rand(7)
  of 0:
    result.addExclusive({A, B})
  of 1:
    result.addExhaustive({B, C})
  of 2:
    result.addOneOf({A, C})
  of 3:
    result.addImplies(A, B)
  of 4:
    # `A` can never hold.
    result.addImplies(A, B)
    result.addExclusive({A, B})
  of 5:
    # No assignment satisfies these.
    result.addExhaustive({A})
    result.addImplies(A, B)
    result.addExclusive({A, B})
  else:
    discard

  for _ in 0 ..< rng.rand(3 .. 12):
    let source = rng.state
    let internal = rng.rand(5) == 0
    result.add(
      FsmTransition[S, T, G, E](
        source: source,
        triggers: randomSet[T](rng, 0.4),
        guards: randomSet[G](rng, 0.25),
        negated: randomSet[G](rng, 0.2),
        target: (if internal: source else: rng.state),
        effects: rng.fx,
        internal: internal,
      )
    )

  for st in S:
    if rng.rand(2) == 0:
      result.setTriggers(st, randomSet[T](rng, 0.5))
    if rng.rand(3) == 0:
      result.setAmbient(st, randomSet[T](rng, 0.4))
    if rng.rand(5) == 0:
      result.add(FsmStateEffects[S, E](states: {st}, exit: rng.rand(1) == 0, effects: {Fx}))

func ords[X: enum](values: set[X]): seq[int] =
  for value in values:
    result.add(ord(value))

proc verifyMismatch[S, T, G, E](m: FsmMachine[S, T, G, E]): string =
  ## The first difference between the typed `verify` and the `verify` of the
  ## erased model of `m`, or "" when each finding is the same in both.
  let typed = m.verify()
  let erased = verify(toModel(m))
  if typed.len != erased.len:
    return "typed verify has " & $typed.len & " findings, erased verify has " &
      $erased.len & ":\n" & $typed & "\n---\n" & $erased
  for i, finding in typed:
    let other = erased[i]
    if finding.kind != other.kind or ord(finding.state) != other.state or
        finding.rank != other.rank or finding.triggers.ords != other.triggers.members or
        finding.facts.ords != other.facts.members or finding.origin != other.origin or
        finding.earlier != other.earlier or finding.origins != other.origins or
        finding.path.len != other.path.len or $finding != other.text:
      return "finding " & $i & " differs:\n" & $finding & "\n---\n" & other.text
  ""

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

    # Unreachable (including states only named in a group or single transition)
    let mUnreach = M.build(initial = Idle, final = {Done}):
      group unused = {Ghost}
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

  test "reachable and path respect guards and constraints":
    let m = M.build(initial = Idle, final = {Done}):
      exclusive {A, B}
      Idle -- Go[A] --> Wait
      Idle -- Go[B] --> Run
      Idle -- Go --> Wait
      Wait -- Tick --> Done
      Run -- Tick --> Done
    check:
      m.reachable() == {Idle, Wait, Run, Done}
      m.path(Done).get().len == 2

  test "more than FsmMaxCandidateGuards reports TooManyGuards without raising or false Trap/Unreachable":
    type Many = enum
      g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16
    var m = FsmMachine[S, T, Many, FsmNoEffect].init(initial = Idle, final = {Done})
    var all: set[Many]
    for g in Many:
      all.incl(g)
    m.addAt([FsmTransition[S, T, Many, FsmNoEffect](source: Idle, triggers: {Go}, guards: all, target: Done)], FsmCodeOrigin(file: "x", line: 1))
    let tf = m.verify()
    let mf = toModel(m).verify()
    check:
      tf.mapIt(it.kind) == @[FsmFindingKind.TooManyGuards]
      mf.mapIt(it.kind) == @[FsmFindingKind.TooManyGuards]
      tf.mapIt($it) == mf.mapIt($it)
      "exceeds 16 distinct guards on trigger Go" in $tf[0]

  test "outcomes, reachable and path raise at the guard limit that verify reports (L18C-01)":
    type Many = enum
      g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16
    var m = FsmMachine[S, T, Many, FsmNoEffect].init(initial = Idle, final = {Done})
    m.addAt(
      [
        FsmTransition[S, T, Many, FsmNoEffect](
          source: Idle, triggers: {Go}, guards: {g0 .. g16}, target: Done
        )
      ],
      FsmCodeOrigin(file: "x", line: 1),
    )
    check m.verify().mapIt(it.kind) == @[FsmFindingKind.TooManyGuards]
    expect AssertionDefect:
      for item in m.outcomes(Idle, Go):
        discard item
    expect AssertionDefect:
      discard m.reachable()
    expect AssertionDefect:
      discard m.path(Done)

  test "verify(FsmModel) reports Undeclared even when hand-built model leaves declared empty (A01-01)":
    let m = M.build(initial = Idle, final = {Done}):
      Idle -- Go --> Done
      Idle -- Extra --> Done
      triggers Idle, Go
    let marked = toModel(m)
    var unmarked = marked
    unmarked.declared = FsmBits()
    let fs = verify(unmarked)
    check:
      fs.mapIt(it.kind) == @[FsmFindingKind.Undeclared]
      fs.mapIt(it.triggers.members) == @[@[ord(Extra)]]
      fs.mapIt($it) == verify(marked).mapIt($it)
    let inferred = M.build(initial = Idle, final = {Done}):
      Idle -- Go --> Done
      Idle -- Extra --> Done
    check verify(toModel(inferred)).len == 0

  test "verify(FsmModel) reports Unreachable for a state that only stateTriggers names (L4A-03)":
    let m = M.build(initial = Idle, final = {Done}):
      Idle -- Go --> Done
      triggers Idle, Go
      triggers Wait, Go
    let marked = toModel(m)
    var unmarked = marked
    unmarked.declared = FsmBits()
    check:
      m.verify().mapIt(it.kind) == @[FsmFindingKind.Unreachable]
      m.verify()[0].state == Wait
      verify(marked).mapIt($it) == m.verify().mapIt($it)
      verify(unmarked).mapIt($it) == verify(marked).mapIt($it)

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
      group unused = {Ghost}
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

    # TooManyGuards matches identically across typed and erased engines.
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
    let bigTyped = mBig.verify()
    let bigModel = toModel(mBig).verify()
    check:
      bigTyped.mapIt(it.kind) == @[FsmFindingKind.TooManyGuards]
      bigModel.mapIt(it.kind) == @[FsmFindingKind.TooManyGuards]
      bigTyped.mapIt($it) == bigModel.mapIt($it)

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

    var badGroup = base
    badGroup.groups = @[FsmModelGroup(name: "r", states: toBits([99]))]
    expect AssertionDefect:
      discard verify(badGroup)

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
    let fired = mFinalExit.resolve(dummy, Done, Go)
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
    # Total `verify` and `compare` report the SAT limit instead of raising.
    let vf = verify(model)
    check vf.mapIt(it.kind) == @[FsmFindingKind.SatLimitExceeded]
    let cmp = compare(model, model)
    check not cmp.equal and cmp.invalid and "FsmMaxSatNodes" in cmp.message

  test "a per-state ambient on a final state is a FinalTriggers finding":
    # Regression: `ambient Done, {Cancel}` was stored and then ignored, because
    # a final state accepts no event. Only `triggers Done, {...}` was reported.
    let mAmbient = M.build(initial = Idle, final = {Done}):
      Idle -- Go --> Done
      triggers Idle, Go
      ambient Done, {Cancel}
    let typed = mAmbient.verify()
    let erased = verify(toModel(mAmbient))
    check:
      typed.kinds == @[FsmFindingKind.FinalTriggers]
      typed[0].state == Done
      typed[0].triggers == {Cancel}
      $typed[0] ==
        "final triggers: final state Done declares triggers {Cancel}, but final states do not accept events."
      erased.len == 1
      erased[0].kind == FsmFindingKind.FinalTriggers
      erased[0].state == ord(Done)
      erased[0].triggers.members == @[ord(Cancel)]
      erased[0].text == $typed[0]
      # The final state still accepts nothing, and the model keeps the declaration.
      mAmbient.ambientOf(Done) == {}
      mAmbient.accepts(Done) == {}
      toModel(mAmbient).ambient[ord(Done)].members == @[ord(Cancel)]

    # Local and ambient triggers on one final state are one finding with both.
    let mBoth = M.build(initial = Idle, final = {Done}):
      Idle -- Go --> Done
      triggers Idle, Go
      triggers Done, Tick
      ambient Done, {Cancel}
    check:
      mBoth.verify().kinds == @[FsmFindingKind.FinalTriggers]
      mBoth.verify()[0].triggers == {Tick, Cancel}
      verifyMismatch(mBoth) == ""

    # A set of states with a final state in it: a finding for the final state only.
    let mSet = M.build(initial = Idle, final = {Done}):
      Idle -- Go --> Done
      Idle -- Cancel --> Done
      triggers Idle, Go
      ambient {Idle, Done}, {Cancel}
    check:
      mSet.verify().kinds == @[FsmFindingKind.FinalTriggers]
      mSet.verify()[0].state == Done
      mSet.ambientOf(Idle) == {Cancel}
      verifyMismatch(mSet) == ""

    # An empty override declares no trigger, and a machine-wide ambient does
    # not reach a final state. Neither is a finding.
    let mEmpty = M.build(initial = Idle, final = {Done}, ambient = {Cancel}):
      Idle -- Go --> Done
      Idle -- Cancel --> Done
      triggers Idle, Go
      ambient Done, {}
    check:
      mEmpty.verify().len == 0
      verify(toModel(mEmpty)).len == 0
      toModel(mEmpty).ambient[ord(Done)].isEmpty

    # The declaration changes no behavior, so the machines stay equivalent.
    let mPlain = M.build(initial = Idle, final = {Done}):
      Idle -- Go --> Done
      triggers Idle, Go
    check:
      equivalent(mAmbient, mPlain)
      equivalent(mAmbient, mPlain, strict = true)

    # A model written by hand follows the same rule: `ambientDeclared` marks
    # the declaration, as `declared` marks the one of local triggers.
    var byHand = toModel(mPlain)
    byHand.ambient[ord(Done)] = toBits([ord(Cancel)])
    check verify(byHand).len == 0
    byHand.ambientDeclared.incl(ord(Done))
    check verify(byHand).mapIt(it.kind) == @[FsmFindingKind.FinalTriggers]

  test "typed verify and verify(FsmModel) agree on 60 random machines":
    # The two `verify` implementations are separate code. Random machines that
    # break each rule must give the same findings in both, in the same order:
    # kind, state, rank, triggers, facts, origins, path length and text.
    var rng = initRand(20261220)
    var seen: set[FsmFindingKind]
    var clean, total = 0
    for i in 0 ..< 60:
      let m = randomMachine(rng)
      let mismatch = verifyMismatch(m)
      checkpoint("random machine " & $i)
      check mismatch == ""
      let findings = m.verify()
      if findings.len == 0:
        inc clean
      total += findings.len
      for finding in findings:
        seen.incl(finding.kind)
    # The generator reaches each rule, so the comparison is not empty.
    check seen == {FsmFindingKind.low .. FsmFindingKind.DeadEnd}
    check total > 200
    checkpoint("machines with no finding: " & $clean)

  test "typed machines and their models give the same lines on 60 random machines":
    # `lines` of a typed machine and of a model are separate code, too.
    var rng = initRand(20261221)
    var previous = randomMachine(rng)
    for i in 0 ..< 60:
      let m = randomMachine(rng)
      let model = toModel(m)
      checkpoint("random machine " & $i)
      check:
        m.lines(full = false) == model.lines(full = false)
        diff(previous, m, full = false) == diff(toModel(previous), model, full = false)
        diff(m, m).len == 0
        diff(model, model).len == 0
        # The short lines stay in the full ones, in the same order.
        m.lines.filterIt(it in m.lines(full = false)) == m.lines(full = false)
        model.lines.filterIt(it in model.lines(full = false)) == model.lines(full = false)
      previous = m

  test "pruned Gray-code outcomes match naive subset filtering in exact order (P03-04)":
    type
      G8 = enum G8_0, G8_1, G8_2, G8_3, G8_4, G8_5, G8_6, G8_7
      M8 = FsmMachine[S, T, G8, FsmNoEffect]
    var rng = initRand(20261224)
    for seed in 0 ..< 25:
      var m = M8.init(initial = Idle, final = {Done})
      m.setTriggers(Idle, {Go})
      # Add random constraints across G8_0 .. G8_7.
      for _ in 0 ..< rng.rand(1 .. 5):
        let a = G8(rng.rand(7))
        let b = G8(rng.rand(7))
        if a != b:
          case rng.rand(3)
          of 0: m.addImplies(a, b)
          of 1: m.addExclusive({a, b})
          of 2: m.addExhaustive({a, b})
          else: m.addOneOf({a, b})
      # Add transitions touching all 8 guards.
      for k in 0 ..< 8:
        let g = G8(k)
        m.addAt(
          [
            FsmTransition[S, T, G8, FsmNoEffect](
              source: Idle, triggers: {Go}, guards: {g}, target: Done
            )
          ],
          FsmCodeOrigin(file: "p03_04", line: k + 1),
        )
      m.addAt(
        [
          FsmTransition[S, T, G8, FsmNoEffect](
            source: Idle, triggers: {Go}, target: Done
          )
        ],
        FsmCodeOrigin(file: "p03_04", line: 99),
      )
      var got: seq[(set[G8], int)]
      for item in m.outcomes(Idle, Go):
        got.add(item)
      # Naive reference in exact Gray-code order.
      let guards = m.guardsOf(Idle, Go)
      var list: seq[G8]
      for g in guards:
        list.add(g)
      var expected: seq[(set[G8], int)]
      for idx in 0 ..< (1 shl list.len):
        let code = idx xor (idx shr 1)
        var facts: set[G8]
        for b in 0 ..< list.len:
          if ((code shr b) and 1) != 0:
            facts.incl(list[b])
        if m.isValidFacts(guards, facts):
          expected.add((facts, m.select(Idle, Go, facts)))
      checkpoint("seed " & $seed)
      check got == expected
      check verifyMismatch(m) == ""

  test "two-state 16-guard implies chain verifies at compile time within default VM loop budget (P03-04)":
    machine private chain16:
      initial S0
      final Done
      guards G0, G1, G2, G3, G4, G5, G6, G7, G8, G9, G10, G11, G12, G13, G14, G15
      implies G0, G1
      implies G1, G2
      implies G2, G3
      implies G3, G4
      implies G4, G5
      implies G5, G6
      implies G6, G7
      implies G7, G8
      implies G8, G9
      implies G9, G10
      implies G10, G11
      implies G11, G12
      implies G12, G13
      implies G13, G14
      implies G14, G15
      S0 -- Step[G0] --> S1
      S0 -- Step[G1] --> S1
      S0 -- Step[G2] --> S1
      S0 -- Step[G3] --> S1
      S0 -- Step[G4] --> S1
      S0 -- Step[G5] --> S1
      S0 -- Step[G6] --> S1
      S0 -- Step[G7] --> S1
      S0 -- Step[G8] --> S1
      S0 -- Step[G9] --> S1
      S0 -- Step[G10] --> S1
      S0 -- Step[G11] --> S1
      S0 -- Step[G12] --> S1
      S0 -- Step[G13] --> S1
      S0 -- Step[G14] --> S1
      S0 -- Step[G15] --> S1
      S0 -- Step --> S1
      S1 -- Step[G0] --> Done
      S1 -- Step[G1] --> Done
      S1 -- Step[G2] --> Done
      S1 -- Step[G3] --> Done
      S1 -- Step[G4] --> Done
      S1 -- Step[G5] --> Done
      S1 -- Step[G6] --> Done
      S1 -- Step[G7] --> Done
      S1 -- Step[G8] --> Done
      S1 -- Step[G9] --> Done
      S1 -- Step[G10] --> Done
      S1 -- Step[G11] --> Done
      S1 -- Step[G12] --> Done
      S1 -- Step[G13] --> Done
      S1 -- Step[G14] --> Done
      S1 -- Step[G15] --> Done
      S1 -- Step --> Done
      triggers S0, Step
      triggers S1, Step

    check:
      chain16.verify().len == 0
      verify(toModel(chain16)).len == 0

  test "200-state pipeline FsmModel detects single Trap in O(S + E) (P03-03)":
    const N = 200
    var model = FsmModel(
      states: (0 ..< N).toSeq().mapIt("S" & $it),
      triggers: @["Next", "Side"],
      initial: 0,
      final: toBits([N - 2]),
    )
    model.transitions.setLen(N)
    model.entries.setLen(N)
    model.exits.setLen(N)
    model.stateTriggers.setLen(N)
    model.ambient.setLen(N)
    # Chain 0 -> 1 -> ... -> N-2 (Final); state N-1 is a trap reached from 100.
    for s in 0 ..< N - 2:
      model.stateTriggers[s] = toBits([0])
      model.declared.incl(s)
      model.transitions[s].add(
        FsmModelTransition(triggers: toBits([0]), target: s + 1)
      )
    model.stateTriggers[100].incl(1)
    model.transitions[100].add(
      FsmModelTransition(triggers: toBits([1]), target: N - 1)
    )
    model.stateTriggers[N - 1] = toBits([0])
    model.declared.incl(N - 1)
    model.transitions[N - 1].add(
      FsmModelTransition(triggers: toBits([0]), target: N - 1)
    )
    let findings = verify(model)
    check:
      findings.len == 1
      findings[0].kind == FsmFindingKind.Trap
      findings[0].state == N - 1
      findings[0].path.len == 101

  test "witness paths of a verify report share the FsmMaxReportHops budget (L3A-01)":
    # A 2,000-state ring with expectFinal = true produces 2,000 Traps whose
    # uncapped paths would total 1,999,000 hops; the budget bounds total hops
    # while keeping every finding and marking omitted paths explicitly.
    const N = 2_000
    var model = FsmModel(
      states: (0 ..< N).toSeq().mapIt("S" & $it),
      triggers: @["Next"],
      initial: 0,
      expectFinal: true,
    )
    model.transitions.setLen(N)
    model.entries.setLen(N)
    model.exits.setLen(N)
    model.stateTriggers.setLen(N)
    model.ambient.setLen(N)
    for s in 0 ..< N:
      model.stateTriggers[s] = toBits([0])
      model.declared.incl(s)
      model.transitions[s].add(
        FsmModelTransition(triggers: toBits([0]), target: (s + 1) mod N)
      )
    let findings = verify(model)
    var hops = 0
    var omittedCount = 0
    for finding in findings:
      hops += finding.path.len
      if finding.pathOmitted:
        inc omittedCount
        check:
          finding.path.len == 0
          "omitted; report hop budget reached" in finding.text
    check:
      findings.len == N
      findings.allIt(it.kind == FsmFindingKind.Trap)
      not findings[0].pathOmitted and findings[0].path.len == 0
      not findings[100].pathOmitted and findings[100].path.len == 100
      omittedCount > 0
      hops <= FsmMaxReportHops

  test "only toModel refuses a non-zero-based enum while typed verify allows it (L4C-05)":
    type
      OneState = enum OneOff = 1, OneOn
      OneTrigger = enum OneGo = 1
      OneMachine = FsmMachine[OneState, OneTrigger, FsmNoGuard, FsmNoEffect]
    var m = OneMachine.init(initial = OneOff, final = {OneOn})
    m.addAt(
      [
        FsmTransition[OneState, OneTrigger, FsmNoGuard, FsmNoEffect](
          source: OneOff, triggers: {OneGo}, target: OneOn
        )
      ],
      FsmCodeOrigin(file: "one.nim", line: 1),
    )
    m.setTriggers(OneOff, {OneGo})
    check:
      m.verify().len == 0
      not compiles(toModel(m))

  test "finding text does not format an uninitialized transition on non-0-based enums (L5A-02)":
    var m = LowMachine.init(initial = LowIdle)
    m.addAt(
      [
        FsmTransition[LowState, LowTrigger, FsmNoGuard, FsmNoEffect](
          source: LowIdle, triggers: {LowGo}, target: LowBusy
        )
      ],
      FsmCodeOrigin(file: "low.nim", line: 1),
    )
    check $m.verify() ==
      "dead end: state LowBusy has no transition on its local triggers (path: LowIdle -- LowGo --> LowBusy)"

  test "iterative SAT solver and FsmBits > 64 handle deep exhaustive chains and multi-word ops (P03-05, P03-07)":
    # Multi-word FsmBits parity across inline0 (0..63) and extra (64+).
    var a, b: FsmBits
    for bit in [0, 1, 63, 64, 65, 127, 128, 255]:
      a.incl(bit)
    for bit in [63, 64, 128, 192]:
      b.incl(bit)
    check:
      a.card == 8
      (a * b).members == @[63, 64, 128]
      (a - b).members == @[0, 1, 65, 127, 255]
      (a + b).members == @[0, 1, 63, 64, 65, 127, 128, 192, 255]
      (a * b) <= a
      not (b <= a)
    var c = a
    c.excl(255)
    c.excl(128)
    c.excl(127)
    c.excl(65)
    c.excl(64)
    check c.members == @[0, 1, 63]
    var d = toBits([0, 1, 63])
    check c == d and hash(c) == hash(d)

    # 300 disjoint oneOf pairs (600 guards) + an unrelated transition: iterative
    # DPLL solves globally without stack recursion and restrictedClauses avoids
    # touching the 300 unrelated pairs on the transition's guards.
    var model = FsmModel(
      states: @["Idle", "Done"],
      triggers: @["Go"],
      guards: (0 ..< 604).toSeq().mapIt("G" & $it),
      initial: 0,
      final: toBits([1]),
      transitions: @[
        @[
          FsmModelTransition(triggers: toBits([0]), guards: @[600, 601], target: 1),
          FsmModelTransition(triggers: toBits([0]), target: 1),
        ],
        @[],
      ],
      entries: @[@[], @[]],
      exits: @[@[], @[]],
      stateTriggers: @[toBits([0]), FsmBits()],
      ambient: @[FsmBits(), FsmBits()],
      declared: toBits([0]),
    )
    for k in 0 ..< 300:
      let pair = toBits([2 * k, 2 * k + 1])
      model.exclusives.add(pair)
      model.exhaustives.add(pair)
    check:
      model.isSatisfiable(FsmBits(), FsmBits())
      verify(model).len == 0

  test "a witness path with long state names takes more of the hop budget (L14A-01)":
    const N = 700
    var model = FsmModel(
      states: (0 ..< N).toSeq().mapIt("S" & $it & "_" & "x".repeat(400)),
      triggers: @["Next"],
      initial: 0,
      expectFinal: true,
    )
    model.transitions.setLen(N)
    model.entries.setLen(N)
    model.exits.setLen(N)
    model.stateTriggers.setLen(N)
    model.ambient.setLen(N)
    for s in 0 ..< N:
      model.stateTriggers[s] = toBits([0])
      model.declared.incl(s)
      model.transitions[s].add(
        FsmModelTransition(triggers: toBits([0]), target: (s + 1) mod N)
      )
    let findings = verify(model)
    check:
      findings.len == N
      findings.allIt(it.kind == FsmFindingKind.Trap)
      not findings[100].pathOmitted and findings[100].path.len == 100
      findings[^1].pathOmitted

  test "a witness path with a long trigger or long guard names takes more of the hop budget (L15A-01)":
    const N = 700
    proc ring(trigger: string, guards: seq[string]): FsmModel =
      result = FsmModel(
        states: (0 ..< N).toSeq().mapIt("S" & $it),
        triggers: @[trigger],
        guards: guards,
        initial: 0,
        expectFinal: true,
      )
      result.transitions.setLen(N)
      result.entries.setLen(N)
      result.exits.setLen(N)
      result.stateTriggers.setLen(N)
      result.ambient.setLen(N)
      for s in 0 ..< N:
        result.stateTriggers[s] = toBits([0])
        result.declared.incl(s)
        result.transitions[s].add(
          FsmModelTransition(
            triggers: toBits([0]),
            guards: (0 ..< guards.len).toSeq(),
            target: (s + 1) mod N,
          )
        )
        if guards.len > 0:
          result.transitions[s].add(FsmModelTransition(triggers: toBits([0]), target: s))

    let long = "x".repeat(200)
    for model in [
      ring("Next_" & long & long, @[]), ring("Next", @["G0_" & long, "G1_" & long])
    ]:
      let findings = verify(model)
      var chars = 0
      for finding in findings:
        if not finding.pathOmitted:
          chars += finding.text.len
      check:
        findings.len == N
        findings.allIt(it.kind == FsmFindingKind.Trap)
        not findings[100].pathOmitted and findings[100].path.len == 100
        findings[^1].pathOmitted
        chars < FsmMaxReportHops * 64

  test "a witness path whose guards have high ids takes more of the hop budget (L16A-01)":
    const (N, spare) = (300, 100_000)
    var model = FsmModel(
      states: (0 ..< N).toSeq().mapIt("S" & $it),
      triggers: @["Next"],
      guards: newSeq[string](spare) & @["Go"],
      initial: 0,
      expectFinal: true,
    )
    model.transitions.setLen(N)
    model.entries.setLen(N)
    model.exits.setLen(N)
    model.stateTriggers.setLen(N)
    model.ambient.setLen(N)
    for s in 0 ..< N:
      model.stateTriggers[s] = toBits([0])
      model.declared.incl(s)
      model.transitions[s] = @[
        FsmModelTransition(
          triggers: toBits([0]), guards: @[spare], target: (s + 1) mod N
        ),
        FsmModelTransition(triggers: toBits([0]), target: s),
      ]
    let findings = verify(model)
    var factBytes = 0
    for finding in findings:
      for hop in finding.path:
        for guard in hop.facts:
          factBytes += guard div 8
    check:
      findings.len == N
      findings.allIt(it.kind == FsmFindingKind.Trap)
      not findings[50].pathOmitted and findings[50].path.len == 50
      findings[^1].pathOmitted
      factBytes <= FsmMaxReportHops * 64
