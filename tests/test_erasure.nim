## Tests for `FsmModel`, `FsmBits`, `toModel`, region effects, and guard
## constraints in `fefsm/fsm_erasure`.

import std/[hashes, sets, unittest]
import fefsm

type
  S = enum
    Idle
    A
    B
    Done

  T = enum
    Go
    Hop
    End

  G = enum
    G1
    G2

  E = enum
    Init
    RegIn
    RegOut
    AIn
    AOut
    Fx

notation(S, T, G, E)

type M = FsmMachine[S, T, G, E]

suite "Erasure and FsmModel":
  test "FsmBits supports set operations across word boundaries":
    var a, b: FsmBits
    a.incl(0)
    a.incl(64)
    a.incl(130)
    b.incl(64)
    b.incl(99)
    check:
      0 in a
      64 in a
      130 in a
      -1 notin a
      a.card == 3
      (a + b).members == @[0, 64, 99, 130]
      (a - b).members == @[0, 130]
      (a * b).members == @[64]
      toBits([64]) <= a
      not (b <= a)
      (a - a).isEmpty
      (a - a).card == 0
      (a - a) == FsmBits()
      (a - b) == toBits([0, 130])
      (a * b) == toBits([64])
      not (a == b)
      FsmBits() <= a
      a <= (a + b)

  test "toModel preserves regions, negated guards, constraints, and computes exact effect order":
    let m = M.build(initial = Idle / {Init}, final = {Done}):
      region r = {A, B}
      r.entry / {RegIn}
      r.exit / {RegOut}
      A.entry / {AIn}
      A.exit / {AOut}
      exclusive {G1, G2}
      Idle -- Go[G1, !G2] / {Fx} --> A
      A -- Hop / {Fx} --> B
      B -- End / {Fx} --> Done

    let model = toModel(m)
    check:
      model.states == @["Idle", "A", "B", "Done"]
      model.triggers == @["Go", "Hop", "End"]
      model.guards == @["G1", "G2"]
      model.effects == @["Init", "RegIn", "RegOut", "AIn", "AOut", "Fx"]
      model.regions.len == 1
      model.exclusives.len == 1
      model.startEffectsOf() == @[ord(Init)]
      # Idle -> A: transition Fx, region entry RegIn, state entry AIn
      model.stepEffects(ord(Idle), model.transitions[ord(Idle)][0]) ==
        @[ord(Fx), ord(RegIn), ord(AIn)]
      # A -> B (inside region): state exit AOut, transition Fx (NO RegOut/RegIn)
      model.stepEffects(ord(A), model.transitions[ord(A)][0]) == @[ord(AOut), ord(Fx)]
      # B -> Done (leaves region): region exit RegOut, transition Fx
      model.stepEffects(ord(B), model.transitions[ord(B)][0]) == @[ord(RegOut), ord(Fx)]
      model.isSatisfiable(toBits([ord(G1)]), toBits([ord(G2)]))
      not model.isSatisfiable(toBits([ord(G1), ord(G2)]), FsmBits())
      model.isValidFacts(toBits([ord(G1), ord(G2)]), toBits([ord(G1)]))
      not model.isValidFacts(toBits([ord(G1), ord(G2)]), toBits([ord(G1), ord(G2)]))

  test "effectIndex and triggerIndex map enum values to ordinals":
    check:
      M.effectIndex(Fx) == ord(Fx)
      M.triggerIndex(Hop) == ord(Hop)

  test "FsmBits hash agrees with == after subtraction and intersection across word boundaries":
    let a = toBits([1, 70]) - toBits([70])
    let b = toBits([1])
    let c = toBits([1, 130]) * toBits([1])
    var tab = initHashSet[FsmBits]()
    tab.incl(a)
    check:
      a == b
      b == c
      hash(a) == hash(b)
      hash(b) == hash(c)
      b in tab
      c in tab

  test "FsmBits.excl clears bits across word boundaries and keeps hash canonical":
    var b = toBits([0, 3, 64, 130])
    b.excl(130)
    b.excl(64)
    b.excl(999) # out-of-range no-op
    b.excl(-5)  # negative no-op
    let expected = toBits([0, 3])
    check:
      b == expected
      hash(b) == hash(expected)
      64 notin b
      130 notin b
      0 in b
      3 in b
    b.excl(0)
    b.excl(3)
    check:
      b.isEmpty
      b == FsmBits()
      hash(b) == hash(FsmBits())

  test "validateModel rejects out-of-range declared, ambientDeclared, partsStepped, and missing guardPart":
    # Regression: validateModel previously did not range-check `declared`, `ambientDeclared`,
    # or per-transition `partsStepped`, and did not enforce that models carrying `triggerPart`
    # provenance alongside guards also supply `guardPart`, allowing malformed manual FsmModels
    # to crash downstream in verify/equivalent/compose.
    let m = M.build(initial = Idle, final = {Done}):
      Idle -- Go[G1] --> Done
      Idle -- Go[!G1] --> Done
      triggers Idle, Go
    let base = toModel(m)

    var badDeclared = base
    badDeclared.declared.incl(99)
    expect AssertionDefect:
      validateModel(badDeclared)

    var badAmbDecl = base
    badAmbDecl.ambientDeclared.incl(99)
    expect AssertionDefect:
      validateModel(badAmbDecl)

    var badPartsStepped = base
    badPartsStepped.transitions[0][0].partsStepped = toBits([70_000])
    expect AssertionDefect:
      validateModel(badPartsStepped)

    var badGuardPart = base
    badGuardPart.triggerPart = @[0, 0, 0]
    badGuardPart.guardPart = @[]
    expect AssertionDefect:
      validateModel(badGuardPart)
