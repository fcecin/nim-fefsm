## Tests for behavioral equivalence (`equivalent`), `FsmNameView`, `withoutParts`,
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

    check equivalent(m1, m2).isNone()
    check equivalent(m1, m2, strict = true).isNone()

  test "default mode treats effects as set, strict mode catches effect order and multiplicity":
    # m1 runs First (exit) then Second (transition); m2 runs Second (exit) then First (transition).
    let m1 = M1.build(initial = A0, final = {A2}):
      A0.exit / {First}
      A0 -- Go / {Second} --> A2

    let m2 = M2.build(initial = B0, final = {B2}):
      B0.exit / {Second}
      B0 -- Go / {First} --> B2

    check equivalent(m1, m2, strict = false).isNone()
    let diff = equivalent(m1, m2, strict = true)
    check:
      diff.isSome()
      "[First, Second] vs [Second, First]" in diff.get()

  test "strict mode distinguishes internal transition from self-loop":
    let mInternal = M1.build(initial = A0, final = {A2}):
      A0 -- Ping / {First}
      A0 -- Go --> A2

    let mSelfLoop = M2.build(initial = B0, final = {B2}):
      B0 -- Ping / {First} --> B0
      B0 -- Go --> B2

    check equivalent(mInternal, mSelfLoop, strict = false).isNone()
    let diff = equivalent(mInternal, mSelfLoop, strict = true)
    check:
      diff.isSome()
      "internal in only one machine" in diff.get()

  test "strict mode distinguishes local triggers from ambient triggers":
    let mLocal = M1.build(initial = A0, final = {A2}):
      A0 -- Go --> A2
      A0 -- Reset --> A0
      triggers A0, {Go, Reset}

    let mAmbient = M2.build(initial = B0, final = {B2}, ambient = {Reset}):
      B0 -- Go --> B2
      B0 -- Reset --> B0
      triggers B0, {Go}

    check equivalent(mLocal, mAmbient, strict = false).isNone()
    let diff = equivalent(mLocal, mAmbient, strict = true)
    check:
      diff.isSome()
      "local triggers differ" in diff.get()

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
    let res = equivalent(m1, m2, badView)
    check:
      res.isSome()
      "both map to `Same`" in res.get()

  test "equivalent respects guard constraints shared by both machines":
    let m1 = M1.build(initial = A0, final = {A2}):
      oneOf {Ready, Alt}
      A0 -- Go[Ready] / {First} --> A2
      A0 -- Go[Alt] / {Second} --> A2

    let m2 = M2.build(initial = B0, final = {B2}):
      oneOf {Ready, Alt}
      B0 -- Go[Alt] / {Second} --> B2
      B0 -- Go[Ready] / {First} --> B2

    check equivalent(m1, m2, strict = true).isNone()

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

    check equivalent(m1, m2, strict = true).isNone()

    # Without the constraint on m1, `{Ready, Alt}` IS valid in m1, so they MUST differ!
    let m1Unconstrained = M1.build(initial = A0, final = {A2}):
      A0 -- Go[Ready] / {First} --> A2
      A0 -- Go / {Second} --> A2

    check equivalent(m1Unconstrained, m2, strict = true).isSome()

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
    check equivalent(m1, m2, strict = true).isNone()

  test "withoutParts hides effects of specified parts while stripping prefixes":
    let view = withoutParts(["a"])
    check:
      view.trigger("a.Go") == "Go"
      view.trigger("b.Go") == "Go"
      view.effect("a.Fx") == ""
      view.effect("b.Fx") == "Fx"
      view.guard("b.Ok") == "Ok"

  test "equivalent detects guard-view collision across constraint groups even when one guard is unmentioned on the trigger":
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
    let res = equivalent(m1, m2, collapsingView)
    check:
      res.isSome()
      "both map to `Ready`" in res.get()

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
    check equivalent(toModel(prod), toModel(prod), withoutParts()).isNone()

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
    check equivalent(toModel(prod1), toModel(prod2), withoutParts()).isSome()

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
    check equivalent(toModel(prod), toModel(prod), withoutParts()).isNone()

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
    check equivalent(toModel(prod1), toModel(prod2), withoutParts()).isNone()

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
      equivalent(m1, m2, strict = true).isNone()
      equivalent(m1, m3Unconstrained, strict = true).isSome()
      equivalent(m2, m3Unconstrained, strict = true).isSome()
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
    check equivalent(toModel(prod1), toModel(prod2), withoutParts()).isSome()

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
    let res = equivalent(mA, mB, badView)
    check:
      res.isSome()
      "both map to `PReady`" in res.get()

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
      equivalent(a, b).isNone()
      equivalent(b, c).isSome()
      equivalent(a, c).isSome()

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
    check equivalent(contra1, contra2).isSome()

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
      equivalent(toModel(prod1), toModel(prod2)).isNone()
      equivalent(toModel(prod1), toModel(prod2), withoutParts()).isNone()
      equivalent(toModel(prod2), toModel(mono), withoutParts()).isNone()

    # 4. Single uncomposed machines with dotted trigger names are not misclassified as composed products.
    var dm1 = toModel(a)
    var dm2 = toModel(b)
    dm1.triggers[ord(Go)] = "net.Go"
    dm2.triggers[ord(Go)] = "net.Go"
    check equivalent(dm1, dm2).isNone()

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
      equivalent(toModel(pB), toModel(mB), withoutParts()).isNone()
      equivalent(toModel(pC), toModel(mC), withoutParts()).isNone()
      equivalent(toModel(pB), toModel(mC), withoutParts()).isSome()
      equivalent(toModel(pC), toModel(mB), withoutParts()).isSome()
      equivalent(toModel(pB), toModel(pC), withoutParts()).isSome()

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
      equivalent(toModel(withWire), toModel(noWire)).isNone()
      equivalent(toModel(noWire), toModel(withWire)).isNone()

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
    check equivalent(toModel(prodConst), toModel(prodPlain)).isSome()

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
    let diffUnconst1 = equivalent(toModel(prodNoGuardB), toModel(prodUnconstB), withoutParts())
    let diffUnconst2 = equivalent(toModel(prodUnconstB), toModel(prodNoGuardB), withoutParts())
    check:
      equivalent(toModel(prodNoGuardB), toModel(prodConstB), withoutParts()).isSome()
      equivalent(toModel(prodConstB), toModel(prodNoGuardB), withoutParts()).isSome()
      diffUnconst1.isSome()
      "fires in only one machine" in diffUnconst1.get()
      diffUnconst2.isSome()
      "fires in only one machine" in diffUnconst2.get()
