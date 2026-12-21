## Tests for behavioral equivalence (`compare`, `equivalent`), `FsmNameView`, `withoutParts`,
## and `strict = true` mode (ordered effects, internal vs self-loop, local vs ambient).

import std/[strutils, unittest]
import fefsm, fefsm/fsm_composition

type
  S1 = enum A0, A1, A2
  S2 = enum B0, B1, B2
  T = enum Go, Ping, Reset
  G = enum Ready, Alt
  E = enum First, Second

notation(S1, T, G, E)
notation(S2, T, G, E)

type
  M1 = FsmMachine[S1, T, G, E]
  M2 = FsmMachine[S2, T, G, E]
  PS = enum P0, P1
  PT = enum PGo, PStep
  PG = enum PReady, Other1, Other2
  PE = enum PFx

notation(PS, PT, PG, PE)
type PM = FsmMachine[PS, PT, PG, PE]

# Parts for the test of guard names that unrelated parts share. Each part has
# guard names of its own, so `withoutParts()` maps two guards to one name only
# where a test wants it.
machine eqLeftBoth:
  initial LOnly
  effects FxStart, FxHot, FxNot
  exclusive {Hot, Cold}
  LOnly -- Start / {FxStart} --> LOnly
  LOnly -- Heat[Hot] / {FxHot} --> LOnly
  LOnly -- Heat[!Hot] / {FxNot} --> LOnly
  triggers LOnly, {Start, Heat}

machine eqRightPoke:
  initial ROnly
  effects FxPoke
  ROnly -- Poke / {FxPoke} --> ROnly
  triggers ROnly, Poke

machine eqLeftStart:
  initial LOnly
  effects FxStart
  LOnly -- Start / {FxStart} --> LOnly
  triggers LOnly, Start

machine eqRightBoth:
  initial ROnly
  effects FxHot, FxNot, FxPoke
  exclusive {Hot, Cold}
  ROnly -- Heat[Hot] / {FxHot} --> ROnly
  ROnly -- Heat[!Hot] / {FxNot} --> ROnly
  ROnly -- Poke / {FxPoke} --> ROnly
  triggers ROnly, {Heat, Poke}

machine eqWetOne:
  initial WOnly
  effects FxWet1
  WOnly -- Rain1[Dry] / {FxWet1} --> WOnly
  WOnly -- Rain1[!Dry] --> WOnly
  triggers WOnly, Rain1

machine eqWetTwo:
  initial WOnly
  effects FxWet2
  WOnly -- Rain2[Dry] / {FxWet2} --> WOnly
  WOnly -- Rain2[!Dry] --> WOnly
  triggers WOnly, Rain2

machine eqWetWarm:
  initial WOnly
  effects FxWet2
  WOnly -- Rain2[Warm] / {FxWet2} --> WOnly
  WOnly -- Rain2[!Warm] --> WOnly
  triggers WOnly, Rain2

machine eqWetHot:
  initial WOnly
  effects FxWet2
  WOnly -- Rain2[Hot] / {FxWet2} --> WOnly
  WOnly -- Rain2[!Hot] --> WOnly
  triggers WOnly, Rain2

machine eqDampOne:
  initial WOnly
  effects FxWet1
  exclusive {Dry, Wet}
  WOnly -- Rain1[Dry] / {FxWet1} --> WOnly
  WOnly -- Rain1[!Dry] --> WOnly
  triggers WOnly, Rain1

machine eqDampOneFree:
  initial WOnly
  effects FxWet1
  guards Dry, Wet
  WOnly -- Rain1[Dry] / {FxWet1} --> WOnly
  WOnly -- Rain1[!Dry] --> WOnly
  triggers WOnly, Rain1

machine eqDampTwo:
  initial WOnly
  effects FxWet2
  exclusive {Dry, Wet}
  WOnly -- Rain2[Dry] / {FxWet2} --> WOnly
  WOnly -- Rain2[!Dry] --> WOnly
  triggers WOnly, Rain2

# A part that never steps: its initial state is final.
machine eqIdleExcl:
  initial ZOnly
  final ZOnly
  ambient Nope
  guards Hot, Cold
  exclusive {Hot, Cold}

machine eqIdleFree:
  initial ZOnly
  final ZOnly
  ambient Nope
  guards Hot, Cold

suite "Equivalence":
  test "equivalent ignores state names and proves structurally isomorphic machines equal":
    let m1 = M1.build(initial = A0, final = {A2}):
      A0 -- Go[Ready] / {First} --> A1
      A0 -- Go[!Ready] --> A2
      A1 -- Ping / {Second} --> A2

    let m2 = M2.build(initial = B0, final = {B2}):
      B0 -- Go[Ready] / {First} --> B1
      B0 -- Go --> B2
      B1 -- Ping / {Second} --> B2

    check equivalent(m1, m2)
    check equivalent(m1, m2, strict = true)

  test "default mode treats effects as set, strict mode catches effect order and multiplicity":
    # m1 runs First (exit) then Second (transition); m2 runs Second (exit) then First (transition).
    let m1 = M1.build(initial = A0, final = {A2}):
      A0.exit / {First}
      A0 -- Go / {Second} --> A2

    let m2 = M2.build(initial = B0, final = {B2}):
      B0.exit / {Second}
      B0 -- Go / {First} --> B2

    check equivalent(m1, m2, strict = false)
    let diff = compare(m1, m2, strict = true)
    check:
      not diff.equal
      "[First, Second] vs [Second, First]" in diff.message

  test "strict mode distinguishes internal transition from self-loop":
    let mInternal = M1.build(initial = A0, final = {A2}):
      A0 -- Ping / {First}
      A0 -- Go --> A2

    let mSelfLoop = M2.build(initial = B0, final = {B2}):
      B0 -- Ping / {First} --> B0
      B0 -- Go --> B2

    check equivalent(mInternal, mSelfLoop, strict = false)
    let diff = compare(mInternal, mSelfLoop, strict = true)
    check:
      not diff.equal
      "internal in only one machine" in diff.message

  test "strict mode distinguishes local triggers from ambient triggers":
    let mLocal = M1.build(initial = A0, final = {A2}):
      A0 -- Go --> A2
      A0 -- Reset --> A0
      triggers A0, {Go, Reset}

    let mAmbient = M2.build(initial = B0, final = {B2}, ambient = {Reset}):
      B0 -- Go --> B2
      B0 -- Reset --> B0
      triggers B0, {Go}

    check equivalent(mLocal, mAmbient, strict = false)
    let diff = compare(mLocal, mAmbient, strict = true)
    check:
      not diff.equal
      "local triggers differ" in diff.message

  test "equivalent catches FsmNameView collisions instead of silently hiding differences":
    let m1 = M1.build(initial = A0, final = {A2}):
      A0 -- Go --> A2
      A0 -- Ping --> A0
    let m2 = M2.build(initial = B0, final = {B2}):
      B0 -- Go --> B2
      B0 -- Ping --> B2

    let badView = FsmNameView(
      trigger: proc(n: string): string {.noSideEffect, gcsafe, raises: [].} = "Same",
      guard: proc(n: string): string {.noSideEffect, gcsafe, raises: [].} = n,
      effect: proc(n: string): string {.noSideEffect, gcsafe, raises: [].} = n,
    )
    let res = compare(m1, m2, badView)
    check:
      not res.equal and res.invalid
      "both map to `Same`" in res.message
      not equivalent(m1, m2, badView)
      # A machine cannot be compared under that view, not even with itself.
      compare(m1, m1, badView).invalid

  test "equivalent respects guard constraints shared by both machines":
    let m1 = M1.build(initial = A0, final = {A2}):
      oneOf {Ready, Alt}
      A0 -- Go[Ready] / {First} --> A2
      A0 -- Go[Alt] / {Second} --> A2

    let m2 = M2.build(initial = B0, final = {B2}):
      oneOf {Ready, Alt}
      B0 -- Go[Alt] / {Second} --> B2
      B0 -- Go[Ready] / {First} --> B2

    check equivalent(m1, m2, strict = true)

  test "equivalent enforces guard constraints even when one machine omits a constrained guard on a branch":
    # Both machines declare `exclusive {Ready, Alt}`.
    # m1 only mentions `Ready` on Go; m2 mentions both `Ready` and `Alt`.
    # Under impossible `{Ready, Alt}`, m1 picks Ready -> First while m2 would pick Alt -> Second;
    # because both machines forbid `{Ready, Alt}`, they must compare equivalent!
    let m1 = M1.build(initial = A0, final = {A2}):
      exclusive {Ready, Alt}
      A0 -- Go[Ready] / {First} --> A2
      A0 -- Go / {Second} --> A2

    let m2 = M2.build(initial = B0, final = {B2}):
      exclusive {Ready, Alt}
      B0 -- Go[Alt] / {Second} --> B2
      B0 -- Go[Ready] / {First} --> B2
      B0 -- Go / {Second} --> B2

    check equivalent(m1, m2, strict = true)

    # Without the constraint on m1, `{Ready, Alt}` IS valid in m1, so they MUST differ!
    let m1Unconstrained = M1.build(initial = A0, final = {A2}):
      A0 -- Go[Ready] / {First} --> A2
      A0 -- Go / {Second} --> A2

    check not equivalent(m1Unconstrained, m2, strict = true)

  test "equivalent enforces constraints even when one machine's transition is completely unguarded":
    # m1 declares `exclusive {Ready, Alt}` and uses an unguarded row on Go.
    # m2 has a dead row guarded by `[Ready, Alt]` (impossible under m1's exclusive) before fallback.
    # Because `{Ready, Alt}` is invalid in both machines, they must compare equivalent.
    let m1 = M1.build(initial = A0, final = {A2}):
      exclusive {Ready, Alt}
      A0 -- Go / {First} --> A2
    let m2 = M2.build(initial = B0, final = {B2}):
      exclusive {Ready, Alt}
      B0 -- Go[Ready, Alt] / {Second} --> B1
      B0 -- Go / {First} --> B2
      B1 -- Ping --> B2
    check equivalent(m1, m2, strict = true)

  test "withoutParts hides effects of specified parts while stripping prefixes":
    let view = withoutParts(["a"])
    check:
      view.trigger("a.Go") == "Go"
      view.trigger("b.Go") == "Go"
      view.effect("a.Fx") == ""
      view.effect("b.Fx") == "Fx"
      view.guard("b.Ok") == "Ok"

  test "equivalent detects guard-view collision across constraint clauses even when one guard is unmentioned on the trigger":
    let m1 = M1.build(initial = A0, final = {A2}):
      exclusive {Ready, Alt}
      A0 -- Go[Ready] / {First} --> A2
      A0 -- Go / {Second} --> A2
    let m2 = M2.build(initial = B0, final = {B2}):
      exclusive {Ready, Alt}
      B0 -- Go / {Second} --> B2
    let collapsingView = FsmNameView(
      trigger: proc(n: string): string {.noSideEffect, gcsafe, raises: [].} = n,
      guard: proc(n: string): string {.noSideEffect, gcsafe, raises: [].} =
        if n == "Alt": "Ready" else: n,
      effect: proc(n: string): string {.noSideEffect, gcsafe, raises: [].} = n,
    )
    let res = compare(m1, m2, collapsingView)
    check:
      not res.equal and res.invalid
      "both map to `Ready`" in res.message

  test "equivalent does not report false view clash on unconstrained guards when another part has unrelated constraints":
    # Part a has an unrelated exclusive constraint on {Other1, Other2} and never constrains PReady.
    let partA = PM.build(initial = P0, final = {P1}):
      exclusive {Other1, Other2}
      P0 -- PGo[Other1] / {PFx} --> P1
      P0 -- PGo[Other2] / {PFx} --> P1
      P0 -- PGo / {PFx} --> P1
      triggers P0, PGo
    # Part b uses unconstrained guard PReady.
    let partB = PM.build(initial = P0, final = {P1}):
      P0 -- PStep[PReady] --> P1
      P0 -- PStep --> P1
      triggers P0, PStep
    let prod = compose(
      FsmCircuit(
        names: @["a", "b"],
        parts: @[toModel(partA), toModel(partB)],
        wires: @[FsmWire(fromPart: 0, effect: ord(PFx), toPart: 1, trigger: ord(PStep))],
      )
    )
    # Stripping part prefixes maps both a.PReady (unused, unconstrained) and b.PReady to `PReady`.
    # Only constrained guards widen guard sets, so comparing prod to itself under withoutParts must succeed!
    check equivalent(toModel(prod), toModel(prod), withoutParts())

  test "equivalent does not leak one part's constraint onto another part's same-named unconstrained guards":
    # Part a declares `oneOf {Other1, Other2}`; part b has unconstrained Other1/Other2 and fallback!
    let partA = PM.build(initial = P0, final = {P1}):
      oneOf {Other1, Other2}
      P0 -- PGo[Other1] --> P1
      P0 -- PGo[Other2] --> P1
      triggers P0, PGo
    let partB1 = PM.build(initial = P0, final = {P1}):
      P0 -- PStep[Other1] --> P1
      P0 -- PStep[Other2] --> P1
      P0 -- PStep --> P1
      triggers P0, PStep
    let partB2 = PM.build(initial = P0, final = {P1}):
      P0 -- PStep[Other1] --> P1
      P0 -- PStep[Other2] --> P1
      P0 -- PStep / {PFx} --> P1
      triggers P0, PStep
    let prod1 = compose(FsmCircuit(names: @["a", "b"], parts: @[toModel(partA), toModel(partB1)]))
    let prod2 = compose(FsmCircuit(names: @["a", "b"], parts: @[toModel(partA), toModel(partB2)]))
    # On `PStep` with neither Other1 nor Other2 holding, partB1 and partB2 MUST differ!
    check not equivalent(toModel(prod1), toModel(prod2), withoutParts())

  test "equivalent allows withoutParts when two separate parts constrain same-named guards on separate triggers":
    let partA = PM.build(initial = P0, final = {P1}):
      oneOf {Other1, Other2}
      P0 -- PGo[Other1] --> P1
      P0 -- PGo[Other2] --> P1
      triggers P0, PGo
    let partB = PM.build(initial = P0, final = {P1}):
      oneOf {Other1, Other2}
      P0 -- PStep[Other1] --> P1
      P0 -- PStep[Other2] --> P1
      triggers P0, PStep
    let prod = compose(FsmCircuit(names: @["a", "b"], parts: @[toModel(partA), toModel(partB)]))
    check equivalent(toModel(prod), toModel(prod), withoutParts())

  test "equivalent does not report false clash when one product is unguarded on part a and both parts constrain same-named guards":
    let partA1 = PM.build(initial = P0, final = {P1}):
      exclusive {Other1, Other2}
      P0 -- PGo / {PFx} --> P1
      triggers P0, PGo
    let partA2 = PM.build(initial = P0, final = {P1}):
      exclusive {Other1, Other2}
      P0 -- PGo[Other1] / {PFx} --> P1
      P0 -- PGo / {PFx} --> P1
      triggers P0, PGo
    let partB = PM.build(initial = P0, final = {P1}):
      exclusive {Other1, Other2}
      P0 -- PStep[Other1] --> P1
      P0 -- PStep --> P1
      triggers P0, PStep
    let prod1 = compose(FsmCircuit(names: @["a", "b"], parts: @[toModel(partA1), toModel(partB)]))
    let prod2 = compose(FsmCircuit(names: @["a", "b"], parts: @[toModel(partA2), toModel(partB)]))
    check equivalent(toModel(prod1), toModel(prod2), withoutParts())

  test "equivalent enforces constraint symmetry/transitivity and rejects malformed FsmModel":
    let m1 = M1.build(initial = A0, final = {A2}):
      oneOf {Ready, Alt}
      A0 -- Go[Ready] / {First} --> A2
      A0 -- Go[Alt] / {Second} --> A2
      triggers A0, Go
    let m2 = M1.build(initial = A0, final = {A2}):
      oneOf {Ready, Alt}
      A0 -- Go[Alt] / {Second} --> A2
      A0 -- Go[Ready] / {First} --> A2
      triggers A0, Go
    let m3Unconstrained = M1.build(initial = A0, final = {A2}):
      A0 -- Go[Ready] / {First} --> A2
      A0 -- Go[Alt] / {Second} --> A2
      triggers A0, Go
    check:
      equivalent(m1, m2, strict = true)
      not equivalent(m1, m3Unconstrained, strict = true)
      not equivalent(m2, m3Unconstrained, strict = true)
    expect AssertionDefect:
      discard equivalent(FsmModel(), FsmModel())

  test "equivalent scopes withoutParts constraints strictly to active parts and catches mixed clashes":
    # Part a constrains Other1; unrelated part b has unguarded vs guarded PStep -> must NOT leak a's constraint!
    let partA = PM.build(initial = P0, final = {P1}):
      exhaustive {Other1}
      P0 -- PGo[Other1] --> P1
      triggers P0, PGo
    let partB1 = PM.build(initial = P0, final = {P1}):
      P0 -- PStep / {PFx} --> P1
      triggers P0, PStep
    let partB2 = PM.build(initial = P0, final = {P1}):
      exhaustive {Other1}
      P0 -- PStep[Other1] / {PFx} --> P1
      triggers P0, PStep
    let prod1 = compose(FsmCircuit(names: @["a", "b"], parts: @[toModel(partA), toModel(partB1)]))
    let prod2 = compose(FsmCircuit(names: @["a", "b"], parts: @[toModel(partA), toModel(partB2)]))
    check not equivalent(toModel(prod1), toModel(prod2), withoutParts())

    # Unconstrained direct guard colliding with constrained guard under custom view must be caught.
    let mA = PM.build(initial = P0, final = {P1}):
      exclusive {Other1, Other2}
      P0 -- PGo[PReady] / {PFx} --> P1
      P0 -- PGo[!PReady] --> P1
      triggers P0, PGo
    let mB = PM.build(initial = P0, final = {P1}):
      exclusive {Other1, Other2}
      P0 -- PGo[Other1] / {PFx} --> P1
      P0 -- PGo[!Other1] --> P1
      triggers P0, PGo
    let badView = FsmNameView(
      trigger: proc(n: string): string {.noSideEffect, gcsafe, raises: [].} = n,
      guard: proc(n: string): string {.noSideEffect, gcsafe, raises: [].} =
        if n == "Other1": "PReady" else: n,
      effect: proc(n: string): string {.noSideEffect, gcsafe, raises: [].} = n,
    )
    let res = compare(mA, mB, badView)
    check:
      not res.equal
      "both map to `PReady`" in res.message

  test "equivalent is transitive across guard constraints and handles silent cascaded parts and dotted names":
    # 1. Verified transitivity triple: a == b, b != c, a != c.
    let a = M1.build(initial = A0, final = {A2}):
      oneOf {Ready, Alt}
      A0 -- Go[Ready] / {First} --> A2
      A0 -- Go[Alt] / {First} --> A2
      triggers A0, Go
    let b = M1.build(initial = A0, final = {A2}):
      oneOf {Ready, Alt}
      A0 -- Go / {First} --> A2
      triggers A0, Go
    let c = M1.build(initial = A0, final = {A2}):
      A0 -- Go / {First} --> A2
      triggers A0, Go
    check:
      equivalent(a, b)
      not equivalent(b, c)
      not equivalent(a, c)

    # 2. Globally contradictory machines never compare equivalent even if both have invalid constraints.
    let contra1 = M1.build(initial = A0, final = {A2}):
      exhaustive {Ready}
      implies Ready, Alt
      exclusive {Ready, Alt}
      A0 -- Go / {First} --> A2
    let contra2 = M1.build(initial = A0, final = {A2}):
      exhaustive {Ready}
      implies Ready, Alt
      exclusive {Ready, Alt}
      A0 -- Go / {Second} --> A2
    check not equivalent(contra1, contra2)
    let sound = M1.build(initial = A0, final = {A2}):
      A0 -- Go / {First} --> A2
    for (first, second, which) in [(contra1, sound, "first"), (sound, contra1, "second")]:
      let res = compare(first, second)
      check:
        res.invalid and not res.equal
        res.message == which & " machine has globally contradictory guard constraints"

    # 3. Silent cascaded part: part a wires PFx -> b.PStep; b1 reads PReady, b2 omits it (no effect on b).
    let partA = PM.build(initial = P0, final = {P1}):
      P0 -- PGo / {PFx} --> P1
      triggers P0, PGo
    let partB1 = PM.build(initial = P0, final = {P1}):
      exhaustive {PReady}
      P0 -- PStep[PReady] --> P1
      triggers P0, PStep
    let partB2 = PM.build(initial = P0, final = {P1}):
      exhaustive {PReady}
      P0 -- PStep --> P1
      triggers P0, PStep
    let prod1 = compose(
      FsmCircuit(
        names: @["a", "b"],
        parts: @[toModel(partA), toModel(partB1)],
        wires: @[FsmWire(fromPart: 0, effect: ord(PFx), toPart: 1, trigger: ord(PStep))],
      )
    )
    let prod2 = compose(
      FsmCircuit(
        names: @["a", "b"],
        parts: @[toModel(partA), toModel(partB2)],
        wires: @[FsmWire(fromPart: 0, effect: ord(PFx), toPart: 1, trigger: ord(PStep))],
      )
    )
    let mono = PM.build(initial = P0, final = {P1}):
      exhaustive {PReady}
      P0 -- PGo[PReady] / {PFx} --> P1
      triggers P0, PGo
    check:
      equivalent(toModel(prod1), toModel(prod2))
      equivalent(toModel(prod1), toModel(prod2), withoutParts())
      equivalent(toModel(prod2), toModel(mono), withoutParts())

    # 4. Single uncomposed machines with dotted trigger names are not misclassified as composed products.
    var dm1 = toModel(a)
    var dm2 = toModel(b)
    dm1.triggers[ord(Go)] = "net.Go"
    dm2.triggers[ord(Go)] = "net.Go"
    check equivalent(dm1, dm2)

  test "equivalent handles mixed product-monolith transitivity, guardless products, and no-op wires":
    # 1. Mixed product-vs-monolith transitivity triple (`prod(b) != mono(c)`).
    let mB = M1.build(initial = A0, final = {A2}):
      oneOf {Ready, Alt}
      A0 -- Go / {First} --> A2
      triggers A0, Go
    let mC = M1.build(initial = A0, final = {A2}):
      A0 -- Go / {First} --> A2
      triggers A0, Go
    let pB = compose(FsmCircuit(names: @["p"], parts: @[toModel(mB)]))
    let pC = compose(FsmCircuit(names: @["p"], parts: @[toModel(mC)]))
    check:
      equivalent(toModel(pB), toModel(mB), withoutParts())
      equivalent(toModel(pC), toModel(mC), withoutParts())
      not equivalent(toModel(pB), toModel(mC), withoutParts())
      not equivalent(toModel(pC), toModel(mB), withoutParts())
      not equivalent(toModel(pB), toModel(pC), withoutParts())

    # 2. No-op wire to a constrained part does not cause a false difference under sameNames().
    let pA = PM.build(initial = P0, final = {P1}):
      P0 -- PGo / {PFx} --> P1
      triggers P0, PGo
    let pNoop = PM.build(initial = P0):
      exhaustive {PReady}
      P0 -- PStep --> P0
      triggers P0, PStep
    let withWire = compose(
      FsmCircuit(
        names: @["a", "c"],
        parts: @[toModel(pA), toModel(pNoop)],
        wires: @[FsmWire(fromPart: 0, effect: ord(PFx), toPart: 1, trigger: ord(PStep))],
        open: true,
      )
    )
    let noWire = compose(
      FsmCircuit(
        names: @["a", "c"],
        parts: @[toModel(pA), toModel(pNoop)],
        open: true,
      )
    )
    check:
      equivalent(toModel(withWire), toModel(noWire))
      equivalent(toModel(noWire), toModel(withWire))

    # 3. Guardless product (FsmNoGuard) vs constrained product detects differing constraints.
    type PlainM = FsmMachine[PS, PT, FsmNoGuard, PE]
    var pPlain = PlainM.init(initial = P0, final = {P1})
    pPlain.add(FsmTransition[PS, PT, FsmNoGuard, PE](source: P0, triggers: {PStep}, target: P1))
    pPlain.setTriggers(P0, {PStep})
    let pConst = PM.build(initial = P0, final = {P1}):
      oneOf {Other1, Other2}
      P0 -- PStep --> P1
      triggers P0, PStep
    let prodConst = compose(FsmCircuit(names: @["a", "b"], parts: @[toModel(pA), toModel(pConst)]))
    let prodPlain = compose(FsmCircuit(names: @["a", "b"], parts: @[toModel(pA), toModel(pPlain)]))
    check not equivalent(toModel(prodConst), toModel(prodPlain))

    # Regression: under withoutParts(), bindMissingConstrained and resolveGuardTwoStep
    # previously fell back to any matching stripped guard name across the whole product
    # when the active part had no matching guard (such as a FsmNoGuard part). That leaked
    # inactive part `a`'s `exhaustive {Other1}` constraint onto part `b`, which:
    # 1. Falsely reported equivalence (`none()`) when comparing FsmNoGuard part `b` against
    #    a constrained `exhaustive {Other1}; PStep[Other1]` part `b` (`prodConstB`).
    # 2. Misreported `prodNoGuardB` vs unconstrained `prodUnconstB` as a constraint mismatch
    #    instead of an actual firing difference (`fires in only one machine`).
    let partAConst = PM.build(initial = P0, final = {P1}):
      exhaustive {Other1}
      P0 -- PGo[Other1] --> P1
      triggers P0, PGo
    let partBGuarded = PM.build(initial = P0, final = {P1}):
      P0 -- PStep[Other1] --> P1
      triggers P0, PStep
    let partBConst = PM.build(initial = P0, final = {P1}):
      exhaustive {Other1}
      P0 -- PStep[Other1] --> P1
      triggers P0, PStep
    let prodNoGuardB = compose(
      FsmCircuit(names: @["a", "b"], parts: @[toModel(partAConst), toModel(pPlain)])
    )
    let prodUnconstB = compose(
      FsmCircuit(names: @["a", "b"], parts: @[toModel(partAConst), toModel(partBGuarded)])
    )
    let prodConstB = compose(
      FsmCircuit(names: @["a", "b"], parts: @[toModel(partAConst), toModel(partBConst)])
    )
    let diffUnconst1 = compare(toModel(prodNoGuardB), toModel(prodUnconstB), withoutParts())
    let diffUnconst2 = compare(toModel(prodUnconstB), toModel(prodNoGuardB), withoutParts())
    check:
      not equivalent(toModel(prodNoGuardB), toModel(prodConstB), withoutParts())
      not equivalent(toModel(prodConstB), toModel(prodNoGuardB), withoutParts())
      not diffUnconst1.equal
      "fires in only one machine" in diffUnconst1.message
      not diffUnconst2.equal
      "fires in only one machine" in diffUnconst2.message

  test "a guard name that unrelated parts share does not change the verdict":
    # Regression: with a guard name that two parts share, `equivalent` did not
    # compare the constraints of the whole machines. It compared the
    # constraints of the parts of each step, also for a constraint that had
    # nothing to do with the shared name. So the same two machines got another
    # verdict when unrelated parts were added to both.
    proc product(names: seq[string], parts: seq[FsmModel]): FsmModel =
      let made = compose(FsmCircuit(names: names, parts: parts))
      doAssert made.findings.len == 0, $made.findings
      toModel(made)

    const constraintDiffers =
      "at start, guard constraints differ: first machine forbids {Hot, Cold} simultaneously, but second machine allows it"

    # 1. The same behavior and the same constraint, with `Heat` and its guards
    #    in the left part of the first product and in the right part of the
    #    second one. The products are equivalent, and they stay equivalent
    #    with the same two unrelated parts in both.
    check equivalent(
      product(@["left", "right"], @[toModel(eqLeftBoth), toModel(eqRightPoke)]),
      product(@["left", "right"], @[toModel(eqLeftStart), toModel(eqRightBoth)]),
      withoutParts(),
    )
    for (title, noise) in [
      ("no shared name", @[toModel(eqWetOne), toModel(eqWetWarm)]),
      ("`Dry` shared, not constrained", @[toModel(eqWetOne), toModel(eqWetTwo)]),
      ("`Dry` and `Wet` shared and constrained", @[toModel(eqDampOne), toModel(eqDampTwo)]),
    ]:
      checkpoint(title)
      let names = @["left", "right", "u1", "u2"]
      let first = product(names, @[toModel(eqLeftBoth), toModel(eqRightPoke)] & noise)
      let second = product(names, @[toModel(eqLeftStart), toModel(eqRightBoth)] & noise)
      check equivalent(first, second, withoutParts())
      check equivalent(second, first, withoutParts())

    # 2. A part that never steps declares `exclusive {Hot, Cold}` in the first
    #    product only. That is a difference, with the same text whether the
    #    unrelated part names its guard `Warm` or `Hot`.
    for extra in [toModel(eqWetWarm), toModel(eqWetHot)]:
      let names = @["core", "idle", "extra"]
      let first = product(names, @[toModel(eqLeftStart), toModel(eqIdleExcl), extra])
      let second = product(names, @[toModel(eqLeftStart), toModel(eqIdleFree), extra])
      check compare(first, second, withoutParts()).message == constraintDiffers

    # 3. A constraint on a name that constrained guards of two parts share is
    #    still compared, in the part scope of the step: here only the first
    #    product has `exclusive {Dry, Wet}` in part `u1`.
    let names = @["core", "u1", "u2"]
    let withBoth =
      product(names, @[toModel(eqLeftStart), toModel(eqDampOne), toModel(eqDampTwo)])
    let withOne =
      product(names, @[toModel(eqLeftStart), toModel(eqDampOneFree), toModel(eqDampTwo)])
    let found = compare(withBoth, withOne, withoutParts())
    check not found.equal
    check "first machine forbids {Dry, Wet} simultaneously" in found.message
    check equivalent(withBoth, withBoth, withoutParts())

  test "compare gives the verdict of equivalent with the steps to the difference":
    template same(a, b: untyped, isStrict = false) =
      ## `compare` and `equivalent` agree on the verdict, and a message tells why.
      let compared = compare(a, b, strict = isStrict)
      check:
        compared.equal == equivalent(a, b, strict = isStrict)
        compared.equal == equivalent(toModel(a), toModel(b), strict = isStrict)
        compared.equal == (compared.message.len == 0)
        not compared.invalid # Machines that only differ are valid inputs.
        $compared == (if compared.equal: "equivalent" else: compared.message)

    let m1 = M1.build(initial = A0, final = {A2}):
      A0 -- Go[Ready] / {First} --> A1
      A0 -- Go[!Ready] --> A2
      A1 -- Ping / {Second} --> A2
    let twin = M2.build(initial = B0, final = {B2}):
      B0 -- Go[Ready] / {First} --> B1
      B0 -- Go[!Ready] --> B2
      B1 -- Ping / {Second} --> B2
    let equalResult = compare(m1, twin)
    check:
      equalResult.equal
      equalResult == FsmEquivalenceResult(equal: true)
      compare(toModel(m1), toModel(twin)).equal
    same(m1, twin)

    # The second step differs: it is the last one of the trace.
    let otherEffect = M2.build(initial = B0, final = {B2}):
      B0 -- Go[Ready] / {First} --> B1
      B0 -- Go[!Ready] --> B2
      B1 -- Ping --> B2
    let step = compare(m1, otherEffect)
    check:
      not step.equal
      step.trace == @["Go[Ready]", "Ping"]
      step.message == "after Go[Ready], Ping runs {Second} vs {}"
      compare(toModel(m1), toModel(otherEffect)) == step
    same(m1, otherEffect)

    # The states after the first step differ: the trace ends at them.
    let endless = M2.build(initial = B0, final = {B2}):
      B0 -- Go[Ready] / {First} --> B1
      B0 -- Go[!Ready] --> B1
      B1 -- Ping / {Second} --> B2
    let state = compare(m1, endless)
    check:
      state.trace == @["Go"]
      state.message == "after Go, A2 and B1 differ on finality"
    same(m1, endless)

    # A difference at the start has no steps.
    let started = M2.build(initial = B0 / {First}, final = {B2}):
      B0 -- Go --> B2
    let start = compare(m1, started)
    check:
      start.trace.len == 0
      start.message == "at start, initial effects differ: {} vs {First}"
    same(m1, started)

    # `strict` finds more.
    let selfLoop = M1.build(initial = A0):
      A0 -- Go --> A0
    let internal = M1.build(initial = A0):
      A0 -- Go
    check:
      compare(selfLoop, internal).equal
      compare(selfLoop, internal, strict = true).trace == @["Go"]
    same(selfLoop, internal, true)

  test "compare gives the shortest way to the states that differ":
    # `A2` and `B2` differ on finality. `Go, Ping` leads there, and so does
    # `Reset`, which comes later in the order of the triggers.
    let a = M1.build(initial = A0, final = {A2}):
      A0 -- Go --> A1
      A0 -- Reset --> A2
      A1 -- Ping --> A2
    let b = M2.build(initial = B0):
      B0 -- Go --> B1
      B0 -- Reset --> B2
      B1 -- Ping --> B2
    let found = compare(a, b)
    check:
      found.trace == @["Reset"]
      found.message == "after Reset, A2 and B2 differ on finality"

  test "a view with missing procs keeps the names in compare and in equivalent":
    func quiet(name: string): string =
      if name == "Second": "" else: name

    let a = M1.build(initial = A0, final = {A1}):
      A0 -- Go / {First, Second} --> A1
    let b = M2.build(initial = B0, final = {B1}):
      B0 -- Go / {First} --> B1
    check:
      not compare(a, b).equal
      not compare(a, b, view = FsmNameView()).equal
      compare(a, b, view = FsmNameView(effect: quiet)).equal
      compare(a, b, view = sameNames()) == compare(a, b)
      not equivalent(a, b)
      not equivalent(a, b, view = FsmNameView())
      equivalent(a, b, view = FsmNameView(effect: quiet))
      equivalent(toModel(a), toModel(b), view = FsmNameView(effect: quiet))
      not equivalent(a, b, view = sameNames())
    expect AssertionDefect:
      discard compare(FsmModel(), toModel(b))
    const atCompileTime = compare(
      M1.init(initial = A0, final = {A0}), M1.init(initial = A0, final = {A1})
    )
    check:
      not atCompileTime.equal
      atCompileTime.trace.len == 0
