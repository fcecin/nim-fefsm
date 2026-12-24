## Tests for behavioral equivalence (`compare`, `equivalent`), `FsmNameView`, `withoutParts`,
## and `strict = true` mode (ordered effects, internal vs self-loop, local vs ambient).

import std/[strutils, unittest]
import fefsm, fefsm/fsm_composition, fefsm/fsm_erasure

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

  test "withoutParts hides effects of specified parts, strips prefixes, and supports explicit renames":
    let view = withoutParts(["a"], rename = {"b.Ok": "WorkerOk", "b.Go": "WorkerGo"})
    check:
      view.trigger("a.Go") == "Go"
      view.trigger("b.Go") == "WorkerGo"
      view.effect("a.Fx") == ""
      view.effect("b.Fx") == "Fx"
      view.guard("b.Ok") == "WorkerOk"
      view.guard("a.Ok") == "Ok"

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

  test "withoutParts rejects colliding used guards and accepts explicit rename":
    # Part a declares `oneOf {Other1, Other2}`; part b also uses Other1/Other2!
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
    # Plain withoutParts() refuses colliding used guards `a.Other1` and `b.Other1` as invalid.
    let collided = compare(toModel(prod1), toModel(prod2), withoutParts())
    check:
      not collided.equal and collided.invalid
      "both map to `Other1`" in collided.message
    # Explicit rename makes the guard map injective, so the real firing difference is reported cleanly.
    let view = withoutParts(rename = {"b.Other1": "BOther1", "b.Other2": "BOther2"})
    let diff = compare(toModel(prod1), toModel(prod2), view)
    check:
      not diff.equal and not diff.invalid
      equivalent(toModel(prod1), toModel(prod1), view)

  test "withoutParts with explicit rename compares constrained parts sharing guard names":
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
    check compare(toModel(prod), toModel(prod), withoutParts()).invalid
    let view = withoutParts(rename = {"b.Other1": "BOther1", "b.Other2": "BOther2"})
    check equivalent(toModel(prod), toModel(prod), view)

  test "equivalent handles unguarded vs guarded equivalent parts with explicit rename":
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
    let view = withoutParts(rename = {"b.Other1": "BOther1", "b.Other2": "BOther2"})
    check equivalent(toModel(prod1), toModel(prod2), view)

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

  test "equivalent enforces injective guard views and catches mixed clashes":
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
    check compare(toModel(prod1), toModel(prod2), withoutParts()).invalid
    let view = withoutParts(rename = {"b.Other1": "BOther1"})
    let diff = compare(toModel(prod1), toModel(prod2), view)
    check not diff.equal and not diff.invalid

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
      not res.equal and res.invalid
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
    # Guard constraint difference alone makes the machines differ (valid comparison).
    let onlyConstraint = compare(b, c)
    check:
      not onlyConstraint.equal and not onlyConstraint.invalid
      onlyConstraint.trace.len == 0
      onlyConstraint.message ==
        "at start, guard constraints differ: first machine forbids {Ready, Alt} simultaneously, but second machine allows it"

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

    # 5. Dotted name in a single machine needs an identity rename under withoutParts().
    var singleDotted = toModel(M1.build(initial = A0, final = {A2}) do:
      A0 -- Go / {First} --> A2
      triggers A0, Go)
    singleDotted.triggers[ord(Go)] = "net.Go"
    let singleProd = toModel(compose(FsmCircuit(names: @["p"], parts: @[singleDotted])))
    check:
      compare(singleProd, singleDotted, withoutParts()).message ==
        "at start, accepted triggers differ: {net.Go} vs {Go}"
      equivalent(singleProd, singleDotted, withoutParts(rename = {"net.Go": "net.Go"}))

    # 6. withoutParts refuses a shared used guard even when no part declares any constraint.
    let leftNoC = PM.build(initial = P0, final = {P1}):
      P0 -- PGo[PReady] --> P1
      P0 -- PGo[!PReady] --> P0
      triggers P0, PGo
    let rightNoC = PM.build(initial = P0, final = {P1}):
      P0 -- PStep[PReady] --> P1
      P0 -- PStep[!PReady] --> P0
      triggers P0, PStep
    let prodNoC = toModel(
      compose(FsmCircuit(names: @["a", "b"], parts: @[toModel(leftNoC), toModel(rightNoC)]))
    )
    let refusedNoC = compare(prodNoC, prodNoC, withoutParts())
    check:
      refusedNoC.invalid and not refusedNoC.equal
      "both map to `PReady`" in refusedNoC.message
      not equivalent(prodNoC, prodNoC, withoutParts())
      equivalent(prodNoC, prodNoC, withoutParts(rename = {"b.PReady": "BReady"}))

  test "same-step distinct effects mapping to one name are refused as invalid (L3A-02 / D10)":
    # Part `b` emits `PFx` in one circuit and omits it in the other; under
    # `withoutParts()` both `a.PFx` and `b.PFx` map to `PFx` in the same step.
    let ask = PM.build(initial = P0, final = {P1}):
      P0 -- PGo / {PFx} --> P1
      triggers P0, PGo
    let loud = PM.build(initial = P0, final = {P1}):
      P0 -- PStep / {PFx} --> P1
      triggers P0, PStep
    let quiet = PM.build(initial = P0, final = {P1}):
      P0 -- PStep --> P1
      triggers P0, PStep
    proc circuit(worker: PM): FsmModel =
      toModel(
        compose(
          FsmCircuit(
            names: @["a", "b"],
            parts: @[toModel(ask), toModel(worker)],
            wires: @[FsmWire(fromPart: 0, effect: ord(PFx), toPart: 1, trigger: ord(PStep))],
          )
        )
      )
    let (before, after) = (circuit(loud), circuit(quiet))
    let collided = compare(before, after, withoutParts())
    let collidedStrict = compare(before, after, withoutParts(), strict = true)
    let renamed = compare(before, after, withoutParts(rename = {"b.PFx": "BFx"}))
    check:
      compare(before, after).message == "at start, a.PGo runs {a.PFx, b.PFx} vs {a.PFx}"
      collided.invalid and not collided.equal
      collided.trace == @["PGo"]
      "effects a.PFx and b.PFx both map to `PFx`" in collided.message
      not equivalent(before, after, withoutParts())
      collidedStrict.invalid and not collidedStrict.equal
      not renamed.invalid and not renamed.equal
      renamed.message == "at start, PGo runs {BFx, PFx} vs {PFx}"

    # Start-effect collision across parts is refused as invalid too.
    let startA = PM.build(initial = P0 / {PFx}, final = {P1}):
      P0 -- PGo --> P1
      triggers P0, PGo
    let startB = PM.build(initial = P0 / {PFx}, final = {P1}):
      P0 -- PStep --> P1
      triggers P0, PStep
    let startProd = toModel(
      compose(FsmCircuit(names: @["a", "b"], parts: @[toModel(startA), toModel(startB)]))
    )
    let startCollided = compare(startProd, startProd, withoutParts())
    check:
      startCollided.invalid and not startCollided.equal
      "effects a.PFx and b.PFx both map to `PFx`" in startCollided.message

    # Same effect ID fired twice in one step (transition + entry) is NOT a view collision.
    let repeatSelf = PM.build(initial = P0, final = {P1}):
      P0 -- PGo / {PFx} --> P1
      P1.entry / {PFx}
      triggers P0, PGo
    check:
      equivalent(repeatSelf, repeatSelf, withoutParts())
      equivalent(repeatSelf, repeatSelf, withoutParts(), strict = true)

    # Distinct parts sharing an effect name on DIFFERENT steps remain valid.
    let step1 = PM.build(initial = P0, final = {P1}):
      P0 -- PGo / {PFx} --> P1
      triggers P0, PGo
    let step2 = PM.build(initial = P0, final = {P1}):
      P0 -- PStep / {PFx} --> P1
      triggers P0, PStep
    let seqProd = toModel(
      compose(FsmCircuit(names: @["a", "b"], parts: @[toModel(step1), toModel(step2)]))
    )
    check equivalent(seqProd, seqProd, withoutParts())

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
    let view = withoutParts(rename = {"b.Other1": "BOther1"})
    let diffUnconst1 = compare(toModel(prodNoGuardB), toModel(prodUnconstB), view)
    let diffUnconst2 = compare(toModel(prodUnconstB), toModel(prodNoGuardB), view)
    check:
      compare(toModel(prodNoGuardB), toModel(prodConstB), withoutParts()).invalid
      not equivalent(toModel(prodNoGuardB), toModel(prodConstB), view)
      not equivalent(toModel(prodConstB), toModel(prodNoGuardB), view)
      not diffUnconst1.equal and not diffUnconst1.invalid
      "fires in only one machine" in diffUnconst1.message
      not diffUnconst2.equal and not diffUnconst2.invalid
      "fires in only one machine" in diffUnconst2.message

  test "unrelated parts with disjoint or renamed guards preserve equivalence verdicts":
    proc product(names: seq[string], parts: seq[FsmModel]): FsmModel =
      let made = compose(FsmCircuit(names: names, parts: parts))
      doAssert made.findings.len == 0, $made.findings
      toModel(made)

    const constraintDiffers =
      "at start, guard constraints differ: first machine forbids {Hot, Cold} simultaneously, but second machine allows it"

    check equivalent(
      product(@["left", "right"], @[toModel(eqLeftBoth), toModel(eqRightPoke)]),
      product(@["left", "right"], @[toModel(eqLeftStart), toModel(eqRightBoth)]),
      withoutParts(),
    )
    # Disjoint unrelated parts pass plain withoutParts(); shared names need explicit rename.
    let disjointNames = @["left", "right", "u1", "u2"]
    let firstDisjoint = product(
      disjointNames, @[toModel(eqLeftBoth), toModel(eqRightPoke), toModel(eqWetOne), toModel(eqWetWarm)]
    )
    let secondDisjoint = product(
      disjointNames, @[toModel(eqLeftStart), toModel(eqRightBoth), toModel(eqWetOne), toModel(eqWetWarm)]
    )
    check:
      equivalent(firstDisjoint, secondDisjoint, withoutParts())
      equivalent(secondDisjoint, firstDisjoint, withoutParts())

    let sharedFirst = product(
      disjointNames, @[toModel(eqLeftBoth), toModel(eqRightPoke), toModel(eqDampOne), toModel(eqDampTwo)]
    )
    let sharedSecond = product(
      disjointNames, @[toModel(eqLeftStart), toModel(eqRightBoth), toModel(eqDampOne), toModel(eqDampTwo)]
    )
    check compare(sharedFirst, sharedSecond, withoutParts()).invalid
    let renamedView = withoutParts(rename = {"u2.Dry": "Dry2", "u2.Wet": "Wet2"})
    check:
      equivalent(sharedFirst, sharedSecond, renamedView)
      equivalent(sharedSecond, sharedFirst, renamedView)

    let idleNames = @["core", "idle", "extra"]
    let idleFirst = product(idleNames, @[toModel(eqLeftStart), toModel(eqIdleExcl), toModel(eqWetWarm)])
    let idleSecond = product(idleNames, @[toModel(eqLeftStart), toModel(eqIdleFree), toModel(eqWetWarm)])
    check compare(idleFirst, idleSecond, withoutParts()).message == constraintDiffers

    let names = @["core", "u1", "u2"]
    let withBoth =
      product(names, @[toModel(eqLeftStart), toModel(eqDampOne), toModel(eqDampTwo)])
    let withOne =
      product(names, @[toModel(eqLeftStart), toModel(eqDampOneFree), toModel(eqDampTwo)])
    check compare(withBoth, withOne, withoutParts()).invalid
    let found = compare(withBoth, withOne, renamedView)
    check:
      not found.equal and not found.invalid
      "first machine forbids {Dry, Wet} simultaneously" in found.message
      equivalent(withBoth, withBoth, renamedView)

  test "the number of guard occurrences of a circuit does not change the equivalence verdict":
    let single = M1.build(initial = A0, final = {A2}):
      oneOf {Ready, Alt}
      A0 -- Go[Ready] / {First} --> A2
      A0 -- Go[Alt] / {Second} --> A2
      triggers A0, Go
    proc product(occurrences: int): FsmModel =
      let made = compose(
        FsmCircuit(names: @["p"], parts: @[toModel(single)], occurrences: occurrences)
      )
      doAssert made.findings.len == 0, $made.findings
      toModel(made)
    for occurrences in 1 .. 3:
      checkpoint("occurrences = " & $occurrences)
      check:
        compare(product(occurrences), toModel(single), withoutParts()).message == ""
        compare(toModel(single), product(occurrences), withoutParts()).message == ""
        compare(product(occurrences), product(1)).message == ""

  test "a later guard occurrence that only one machine knows is no difference (L10A-01)":
    let ask = PM.build(initial = P0, final = {P1}):
      P0 -- PGo / {PFx} --> P1
      P1.entry / {PFx}
      triggers P0, PGo
    let guarded = PM.build(initial = P0):
      oneOf {Other1, Other2}
      P0 -- PStep[Other1] --> P0
      P0 -- PStep[Other2] --> P0
      triggers P0, PStep
    let plain = PM.build(initial = P0):
      oneOf {Other1, Other2}
      P0 -- PStep --> P0
      triggers P0, PStep
    let mono = PM.build(initial = P0, final = {P1}):
      oneOf {Other1, Other2}
      P0 -- PGo / {PFx} --> P1
      triggers P0, PGo
    proc product(worker: PM, occurrences: int): FsmModel =
      let made = compose(
        FsmCircuit(
          names: @["a", "b"],
          parts: @[toModel(ask), toModel(worker)],
          wires: @[FsmWire(fromPart: 0, effect: ord(PFx), toPart: 1, trigger: ord(PStep))],
          occurrences: occurrences,
        )
      )
      doAssert made.verify().ok, $made.verify()
      toModel(made)

    let twice = product(guarded, 2)
    check:
      compare(twice, product(plain, 2)).message == ""
      compare(product(plain, 2), product(plain, 1)).message == ""
      compare(twice, product(plain, 1)).message == ""
      compare(product(plain, 1), twice).message == ""
      compare(twice, toModel(mono), withoutParts()).message == ""
      compare(toModel(mono), twice, withoutParts()).message == ""

    # A guard both machines know still counts when only one constrains it.
    var loose = twice
    loose.exclusives.setLen(1)
    loose.exhaustives.setLen(1)
    const oneSided = "is allowed by guard constraints in only one machine"
    check:
      oneSided in compare(twice, loose).message
      oneSided in compare(loose, twice).message

  test "a rename of a guard covers its later occurrences (L6A-02)":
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
    proc product(occurrences: int): FsmModel =
      toModel(
        compose(
          FsmCircuit(
            names: @["a", "b"],
            parts: @[toModel(partA), toModel(partB)],
            occurrences: occurrences,
          )
        )
      )
    let view = withoutParts(rename = {"b.Other1": "BOther1", "b.Other2": "BOther2"})
    for occurrences in 1 .. 3:
      checkpoint("occurrences = " & $occurrences)
      check:
        compare(product(occurrences), product(occurrences), view).message == ""
        compare(product(occurrences), product(1), view).message == ""
        compare(product(occurrences), product(1), withoutParts()).invalid
    let own = withoutParts(rename = {"b.Ok": "First", "b.Ok#2": "Second"})
    check:
      view.guard("b.Other1#2") == "BOther1#2"
      view.guard("a.Other1#2") == "Other1#2"
      own.guard("b.Ok") == "First"
      own.guard("b.Ok#2") == "Second"
      own.guard("b.Ok#3") == "First#3"

  test "a rename of a guard leaves another guard with `#` in its own name alone (L25A-02)":
    let view = withoutParts(rename = {"p.C": "LangC"})
    check:
      view.guard("p.C") == "LangC"
      view.guard("p.C#2") == "LangC#2"
      view.guard("p.C#2#3") == "LangC#2#3"
      view.guard("p.C#2@2") == "LangC#2@2"
      view.guard("p.C#") == "C#"
      view.guard("p.C#lane") == "C#lane"
      view.guard("p.C#0") == "C#0"
      view.guard("p.C#1") == "C#1"
      view.guard("p.C#02") == "C#02"
      view.guard("p.C#2@1") == "C#2@1"

    var part = toModel(M1.build(initial = A0, final = {A2}) do:
      A0 -- Go[Ready] / {First} --> A2
      A0 -- Go[Alt] / {Second} --> A2
      A0 -- Go --> A2
      triggers A0, Go)
    part.guards = @["C", "C#"]
    var single = part
    single.guards = @["LangC", "C#"]
    let product = toModel(compose(FsmCircuit(names: @["p"], parts: @[part])))
    check:
      compare(product, single, view).message == ""
      compare(single, product, view).message == ""

  test "a difference between states comes before a longer difference in a transition step":
    # `Go, Ping` differs in effects (2 steps), while `Reset` differs on finality (1 step).
    let a = M1.build(initial = A0, final = {A2}):
      A0 -- Go --> A1
      A0 -- Reset --> A2
      A1 -- Ping / {First} --> A1
    let b = M2.build(initial = B0):
      B0 -- Go --> B1
      B0 -- Reset --> B2
      B1 -- Ping --> B1
    let found = compare(a, b)
    check:
      found.trace == @["Reset"]
      found.message == "after Reset, A2 and B2 differ on finality"

  test "Hopcroft-Karp union-find compares large coprime rings in linear pairs":
    proc ringModel(n: int, extraEffectAt = -1): FsmModel =
      result.states = newSeq[string](n)
      result.triggers = @["Tick"]
      result.effects = @["Ping"]
      result.initial = 0
      result.transitions = newSeq[seq[FsmModelTransition]](n)
      result.entries = newSeq[seq[int]](n)
      result.exits = newSeq[seq[int]](n)
      result.stateTriggers = newSeq[FsmBits](n)
      result.ambient = newSeq[FsmBits](n)
      for i in 0 ..< n:
        result.states[i] = "S" & $i
        result.stateTriggers[i] = toBits([0])
        result.declared.incl(i)
        var fx: seq[int]
        if i == extraEffectAt:
          fx.add(0)
        result.transitions[i] = @[
          FsmModelTransition(triggers: toBits([0]), target: (i + 1) mod n, effects: fx)
        ]

    # 255 * 256 = 65,280 product pairs, reduced to <= 510 merges by union-find.
    let r255 = ringModel(255)
    let r256 = ringModel(256)
    check equivalent(r255, r256)
    let diff = compare(r255, ringModel(256, extraEffectAt = 5))
    check:
      not diff.equal and not diff.invalid
      diff.trace.len == 6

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
      not equivalent(a, b)
      not equivalent(a, b, view = FsmNameView())
      equivalent(a, b, view = FsmNameView(effect: quiet))
      equivalent(toModel(a), toModel(b), view = FsmNameView(effect: quiet))
    expect AssertionDefect:
      discard compare(FsmModel(), toModel(b))
    const atCompileTime = compare(
      M1.init(initial = A0, final = {A0}), M1.init(initial = A0, final = {A1})
    )
    check:
      not atCompileTime.equal
      atCompileTime.trace.len == 0

  test "withoutParts rename matches empty guard name without touching `#2` (L34A2-01)":
    let view = withoutParts(rename = {"": "Blank"})
    check:
      view.guard("") == "Blank"
      view.guard("#2") == "#2"
    let a = FsmModel(
      states: @["S0", "S1"],
      triggers: @["Go"],
      guards: @[""],
      initial: 0,
      final: toBits([1]),
      transitions: @[
        @[FsmModelTransition(triggers: toBits([0]), guards: @[0], target: 1)],
        @[],
      ],
      entries: @[@[], @[]],
      exits: @[@[], @[]],
      stateTriggers: @[toBits([0]), FsmBits()],
      ambient: @[FsmBits(), FsmBits()],
    )
    var b = a
    b.guards = @["Blank"]
    check:
      compare(a, b, view).equal
      equivalent(a, b, view)
