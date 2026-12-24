## Tests for `FsmModel`, `FsmBits`, `toModel`, group effects, and guard
## constraints in `fefsm/fsm_erasure`.

import std/[hashes, sets, unittest]
import fefsm, fefsm/fsm_erasure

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

  test "toModel preserves groups, negated guards, constraints, and computes exact effect order":
    let m = M.build(initial = Idle / {Init}, final = {Done}):
      group r = {A, B}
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
      model.groups.len == 1
      model.exclusives.len == 1
      model.startEffectsOf() == @[ord(Init)]
      # Idle -> A: transition Fx, group entry RegIn, state entry AIn
      model.stepEffects(ord(Idle), model.transitions[ord(Idle)][0]) ==
        @[ord(Fx), ord(RegIn), ord(AIn)]
      # A -> B (inside group): state exit AOut, transition Fx (NO RegOut/RegIn)
      model.stepEffects(ord(A), model.transitions[ord(A)][0]) == @[ord(AOut), ord(Fx)]
      # B -> Done (leaves group): group exit RegOut, transition Fx
      model.stepEffects(ord(B), model.transitions[ord(B)][0]) == @[ord(RegOut), ord(Fx)]
      model.isSatisfiable(toBits([ord(G1)]), toBits([ord(G2)]))
      not model.isSatisfiable(toBits([ord(G1), ord(G2)]), FsmBits())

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

  test "validateModel rejects out-of-range declared, ambientDeclared, and laterGuards":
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

    var badLaterGuards = base
    badLaterGuards.laterGuards.incl(99)
    expect AssertionDefect:
      validateModel(badLaterGuards)

  test "checkModel lists each error, and validateModel raises the first one":
    proc raised(m: FsmModel): string =
      try:
        validateModel(m)
      except AssertionDefect as problem:
        result = problem.msg

    let good = toModel(M.build(initial = Idle, final = {Done}) do:
      group busy = {A, B}
      Idle -- Go[G1] / {Fx} --> A
      A -- End --> Done)
    check:
      checkModel(good).len == 0
      raised(good) == ""
      checkModel(FsmModel()) == @["FsmModel has no states"]

    var bad = good
    bad.initial = -1
    bad.final.incl(9)
    bad.declared.incl(10)
    bad.ambientDeclared.incl(11)
    bad.startEffects = @[20]
    bad.groups[0].states.incl(12)
    bad.groups[0].entries = @[21]
    bad.groups[0].exits = @[22]
    bad.exclusives = @[toBits([0, 30])]
    bad.exhaustives = @[toBits([31])]
    bad.implications = @[(0, 32)]
    bad.laterGuards.incl(35)
    bad.stateTriggers[0].incl(40)
    bad.ambient[0].incl(41)
    bad.entries[0] = @[23]
    bad.exits[0] = @[24]
    bad.transitions[0][0].target = 13
    bad.transitions[0][0].internal = true
    bad.transitions[0][0].triggers.incl(42)
    bad.transitions[0][0].guards = @[33]
    bad.transitions[0][0].negated = @[34]
    bad.transitions[0][0].effects = @[25]
    let errors = checkModel(bad)
    check:
      errors == @[
        "FsmModel initial state -1 is out of range (0 ..< 4)",
        "FsmModel final state 9 is out of range (0 ..< 4)",
        "FsmModel declared state 10 is out of range (0 ..< 4)",
        "FsmModel ambientDeclared state 11 is out of range (0 ..< 4)",
        "FsmModel start effect 20 is out of range",
        "FsmModel group state 12 is out of range (0 ..< 4)",
        "FsmModel group entry effect 21 is out of range",
        "FsmModel group exit effect 22 is out of range",
        "FsmModel exclusive guard 30 is out of range",
        "FsmModel exhaustive guard 31 is out of range",
        "FsmModel implication guard is out of range",
        "FsmModel laterGuards entry 35 is out of range",
        "FsmModel state trigger 40 is out of range",
        "FsmModel ambient trigger 41 is out of range",
        "FsmModel entry effect 23 is out of range",
        "FsmModel exit effect 24 is out of range",
        "FsmModel transition target 13 is out of range (0 ..< 4)",
        "FsmModel internal transition in state 0 must target 0, got 13",
        "FsmModel trigger 42 is out of range",
        "FsmModel guard 33 is out of range",
        "FsmModel negated guard 34 is out of range",
        "FsmModel effect 25 is out of range",
      ]
      raised(bad) == errors[0]

    # Tables of different lengths: the rows that each table has are checked.
    var short = good
    short.entries.setLen(1)
    short.exits[0] = @[99]
    check checkModel(short) == @[
      "FsmModel per-state tables must have length 4",
      "FsmModel exit effect 99 is out of range",
    ]
    short.ambient.setLen(0)
    check checkModel(short) == @["FsmModel per-state tables must have length 4"]
    var long = good
    long.entries.setLen(6)
    check checkModel(long) == @["FsmModel per-state tables must have length 4"]

  test "an importer of fsm_erasure can name each SatOutcome of tryIsSatisfiable (C02-03)":
    let model = FsmModel(guards: @["A", "B"], exclusives: @[toBits([0, 1])])
    check:
      model.tryIsSatisfiable(toBits([0]), FsmBits()) == satPossible
      model.tryIsSatisfiable(toBits([0, 1]), FsmBits()) == satImpossible
      satTooLarge is SatOutcome

  test "toModel accepts enums with a value named `low` not at ordinal 0 (L12B-01)":
    type
      Charge {.pure.} = enum
        full, low, empty
      Act {.pure.} = enum
        drain, low
      Fact {.pure.} = enum
        worn, low
      Sound {.pure.} = enum
        beep, low
      Battery = FsmMachine[Charge, Act, Fact, Sound]
    let battery = Battery.init(initial = Charge.full, final = {Charge.empty})
    check compiles(toModel(battery))
    when compiles(toModel(battery)):
      let model = toModel(battery)
      check:
        model.states == @["full", "low", "empty"]
        model.triggers == @["drain", "low"]
        model.guards == @["worn", "low"]
        model.effects == @["beep", "low"]

  test "allValidFactsCovered with empty earlier handles contradictory models (L33A1-04)":
    let emptyEarlier: seq[tuple[guards, negated: FsmBits]] = @[]
    var unsat = FsmModel(
      states: @["A"],
      triggers: @["Go"],
      guards: @["G1"],
      initial: 0,
      exclusives: @[],
      exhaustives: @[toBits([0])],
      implications: @[],
      transitions: @[@[]],
      entries: @[@[]],
      exits: @[@[]],
      stateTriggers: @[toBits([0])],
      ambient: @[FsmBits()],
    )
    # Satisfiable (`G1 = true`): empty earlier covers nothing.
    check:
      unsat.tryAllValidFactsCovered(emptyEarlier) == gcFalse
      not unsat.allValidFactsCovered(emptyEarlier)
    # Contradictory (`G1` must hold, `G1` implies `G2`, `{G1, G2}` exclusive): 0 valid assignments.
    unsat.guards = @["G1", "G2"]
    unsat.exclusives = @[toBits([0, 1])]
    unsat.implications = @[(0, 1)]
    check:
      unsat.tryAllValidFactsCovered(emptyEarlier) == gcTrue
      unsat.allValidFactsCovered(emptyEarlier)

  test "tryIsTransitionSatisfiable skips unconstrained global re-solve (L34A1-01)":
    # PHP(9, 8) gated by `g0`: trivial under `g0 = true`, exponential from empty.
    var guards: seq[string]
    for idx in 0 .. 76:
      guards.add("G" & $idx)
    var exclusives: seq[FsmBits] = @[toBits([0, 73]), toBits([74, 75])]
    var exhaustives: seq[FsmBits] = @[toBits([0, 73])]
    for i in 0 .. 8:
      var clause = toBits([73])
      for j in 0 .. 7:
        clause.incl(1 + i * 8 + j)
      exhaustives.add(clause)
    for j in 0 .. 7:
      var clause = FsmBits()
      for i in 0 .. 8:
        clause.incl(1 + i * 8 + j)
      exclusives.add(clause)
    let m = FsmModel(
      states: @["S0"],
      triggers: @["T0"],
      guards: guards,
      initial: 0,
      exclusives: exclusives,
      exhaustives: exhaustives,
      implications: @[],
      transitions: @[@[]],
      entries: @[@[]],
      exits: @[@[]],
      stateTriggers: @[toBits([0])],
      ambient: @[FsmBits()],
    )
    let tr = FsmModelTransition(triggers: toBits([0]), guards: @[73], target: 0)
    let earlier = @[(guards: toBits([76]), negated: FsmBits())]
    check:
      m.tryIsTransitionSatisfiable(tr, earlier) == gcTrue
      m.isTransitionSatisfiable(tr, earlier)
    # Also with an unrelated exhaustive clause outside `rc`.
    var m2 = m
    m2.exhaustives.add(toBits([74, 75]))
    check:
      m2.tryIsTransitionSatisfiable(tr, earlier) == gcTrue
      m2.isTransitionSatisfiable(tr, earlier)
