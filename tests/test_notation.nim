## Tests for UML arrow notation, `build`, `buildVerified`, `addText`, groups,
## negated guards, and guard constraints.

import std/[strutils, unittest]
import fefsm

type
  S = enum
    Idle
    Wait
    Run
    Done

  T = enum
    Go
    Retry
    Cancel
    Ok

  G = enum
    Ready
    Fast
    VIP

  E = enum
    Setup
    Log
    Open
    Close

notation(S, T, G, E)

type M = FsmMachine[S, T, G, E]

type
  BareS = enum Off, Low, High, Gone
  BareT = enum Start, Stop
  Bare = FsmMachine[BareS, BareT, FsmNoGuard, FsmNoEffect]

notation(BareS, BareT, FsmNoGuard, FsmNoEffect)

suite "UML notation and build":
  test "arrows support single/set sources, single/set triggers, guards, negation, and effects":
    let m = M.build(initial = Idle / {Setup}, final = {Done}, ambient = {Cancel}):
      Idle -- Go[Ready, !Fast] / {Log} --> Run
      Idle -- Go[!Ready] --> Wait
      Idle -- Go[Ready, Fast] / {Log} --> Done
      {Wait, Run} -- Retry / {Log} --> Run
      {Idle, Wait, Run} -- Cancel --> Done
      Run -- Ok --> Done
      Wait -- Ok --> Done
      triggers Idle, {Go}

    check:
      m.startEffects == {Setup}
      m.transitions(Idle)[0].guards == {Ready}
      m.transitions(Idle)[0].negated == {Fast}
      m.transitions(Idle)[1].negated == {Ready}
      m.verify().len == 0

  test "build supports control flow (if, case, for, while, block, try)":
    func make(withWait: bool): M =
      M.build(initial = Idle, final = {Done}):
        if withWait:
          Idle -- Go --> Wait
          Wait -- Ok --> Done
        else:
          Idle -- Go --> Done
        for s in [Idle]:
          s -- Cancel --> Done
        try:
          if withWait:
            Wait -- Cancel --> Done
        except CatchableError:
          discard

    check:
      make(true).verify().len == 0
      make(false).verify().len == 0
      make(true).transitions(Wait).len == 2
      make(false).transitions(Wait).len == 0

  test "groups and guard constraints work in build and round-trip through addText":
    const m = M.build(initial = Idle / {Setup}, final = {Done}):
      group active = {Wait, Run}
      oneOf {Ready, Fast}
      implies VIP, Ready
      Idle -- Go[Ready] --> Wait
      Idle -- Go[Fast] --> Run
      active -- Cancel --> Done
      Wait -- Ok --> Run
      Run -- Ok --> Done
      active.entry / {Open}
      active.exit / {Close}
      Run.entry / {Log}

    check m.verify().len == 0
    const printed = $m
    var parsed = M.init(initial = Run)
    parsed.addText(printed)
    check:
      $parsed == printed
      parsed.groups == m.groups
      parsed.exclusives == m.exclusives
      parsed.exhaustives == m.exhaustives
      parsed.implications == m.implications
      parsed.initial == m.initial
      parsed.startEffects == m.startEffects
      parsed.final == m.final
      parsed.verify().len == 0

  test "verified(M.build(...)) compiles constant machines and rejects defects":
    const m = verified(M.build(initial = Idle, final = {Done}) do:
      Idle -- Go --> Done)
    check m.transitions(Idle).len == 1

  test "build and addText work without notation and reject chained /":
    type
      NS = enum NIdle, NDone
      NT = enum NGo
      NG = enum NOk
      NE = enum NLog, NBeep
      NM = FsmMachine[NS, NT, NG, NE]
    let m = NM.build(initial = NIdle / NLog, final = {NDone}):
      NIdle -- NGo[NOk] / {NLog, NBeep} --> NDone
      NIdle -- NGo[!NOk] --> NDone
    check m.verify().len == 0
    var copy = NM.init(initial = NIdle)
    const txt = $(NM.build(initial = NIdle, final = {NDone}) do:
      NIdle -- NGo / {NLog, NBeep} --> NDone)
    copy.addText(txt)
    check copy.transitions(NIdle)[0].effects == {NLog, NBeep}
    check not compiles(
      NM.build(initial = NIdle, final = {NDone}) do:
        NIdle -- NGo / NLog / NBeep --> NDone
    )

  test "addText parses triggers and ambient declarations":
    var m = M.init(initial = Idle, final = {Done})
    m.addText(
      """
      Idle -- Go --> Run
      Idle -- Cancel --> Done
      Run -- Ok --> Done
      Run -- Cancel --> Done
      triggers Idle, {Go}
      triggers Run, Ok
      ambient {Idle, Run}, Cancel
      """
    )
    check:
      m.isDeclared(Idle)
      m.isDeclared(Run)
      m.triggers(Idle) == {Go}
      m.triggers(Run) == {Ok}
      m.ambientOf(Idle) == {Cancel}
      m.ambientOf(Run) == {Cancel}
      m.verify().len == 0

  test "build supports single-guard exhaustive, qualified triggers, empty effect set, positional headers, and branch-scoped groups":
    let flag = false
    let m = M.build(Idle, {Done}, {Cancel}, {Setup}):
      exhaustive Ready
      triggers Idle, T.Go
      triggers Wait, {Ok}
      triggers Run, {Ok}
      if flag:
        group machine = {Wait}
        machine.entry / {Open}
      else:
        group machine = {Run}
        machine.entry / {Log}
      let mode = 1
      case mode
      of 1:
        Idle -- Go / {} --> Run
      else:
        Idle -- Go --> Wait
      Wait -- Ok --> Run
      Run -- Ok --> Done
      {Idle, Wait, Run} -- Cancel --> Done
    check:
      m.startEffects == {Setup}
      m.exhaustives == @[{Ready}]
      m.groups.len == 1
      m.groups[0].name == "machine"
      m.groups[0].states == {Run}
      m.groups[0].entries == {Log}
      m.transitions(Idle)[0].effects == {}

  test "addText binds group names for subsequent arrows in the same block":
    var m = M.init(initial = Idle, final = {Done})
    m.addText(
      """
      group active = {Wait, Run}
      Idle -- Go --> Wait
      Wait -- Ok --> Run
      Run -- Ok --> Done
      active -- Cancel --> Done
      active.entry / {Open}
      """
    )
    check:
      m.groups.len == 1
      m.groups[0].entries == {Open}
      m.transitions(Wait).len == 2
      m.transitions(Run).len == 2
      m.verify().len == 0

  test "build supports positional startEffects header, when-scoped groups, and non-shadowing addText":
    let mPos = M.build(Idle / {Setup}, {Done}):
      Idle -- Go --> Done
      triggers Idle, Go
    check:
      mPos.startEffects == {Setup}
      mPos.final == {Done}
      mPos.verify().len == 0

    let mWhen = M.build(initial = Idle, final = {Done}):
      when true:
        group r = {Wait}
      r.entry / {Log}
      Idle -- Go --> Wait
      Wait -- Ok --> Done
    check:
      mWhen.groups.len == 1
      mWhen.groups[0].name == "r"
      mWhen.groups[0].entries == {Log}
      mWhen.entryEffects(Wait) == {}

    var evals = 0
    proc makeSet(): set[S] =
      inc evals
      {Wait}
    var mText = M.init(initial = Idle, final = {Done})
    mText.addText(
      """
      group m = makeSet()
      m.entry / {Open}
      Idle -- Go --> Wait
      Wait -- Ok --> Done
      """
    )
    check:
      evals == 1
      mText.groups.len == 1
      mText.groups[0].name == "m"
      mText.groups[0].entries == {Open}

  test "groupEntry and groupExit attach group boundary effects outside build, and an empty name raises":
    var mCall = M.build(initial = Idle, final = {Done}):
      group active = {Wait, Run}
      Idle -- Go --> Wait
      Wait -- Ok --> Run
      Run -- Ok --> Done
    mCall.add(groupEntry[S]("active") / {Open})
    mCall.add(groupExit[S]("active") / Close)
    check:
      mCall.groups.len == 1
      mCall.groups[0].entries == {Open}
      mCall.groups[0].exits == {Close}
      mCall.entryEffects(Wait) == {}
      mCall.exitEffects(Run) == {}

    expect AssertionDefect:
      discard groupEntry[S]("")
    expect AssertionDefect:
      discard groupExit[S]("")

    # Group sharing a trigger/effect name in addText does not hijack trigger/effect/target positions.
    var mReuse = M.init(initial = Idle, final = {Done})
    mReuse.addText(
      """
      group Go = {Wait}
      Idle -- Go / {Log} --> Wait
      Wait -- Ok --> Done
      """
    )
    check:
      mReuse.groups.len == 1
      mReuse.transitions(Idle).len == 1
      mReuse.transitions(Idle)[0].triggers == {Go}

  test "group sharing a trigger or guard name does not hijack directives, and shadowed local stops group entry/exit redirect":
    # Group named Go or Ready must NOT hijack `triggers`, `ambient`, or `exclusive`!
    let mDirectives = M.build(initial = Idle, final = {Done}):
      group Go = {Wait}
      group Ready = {Run}
      exclusive {Ready, Fast}
      Idle -- Go[Ready] --> Wait
      Idle -- Go[Fast] --> Run
      Idle -- Go --> Done
      Wait -- Ok --> Done
      Run -- Ok --> Done
      triggers Idle, {Go}
      ambient Wait, {Cancel}
      Wait -- Cancel --> Done
      triggers Wait, Ok
      triggers Run, Ok
    check:
      mDirectives.groups.len == 2
      mDirectives.exclusives == @[{Ready, Fast}]
      mDirectives.triggers(Idle) == {Go}
      mDirectives.ambientOf(Wait) == {Cancel}
      mDirectives.verify().len == 0

    # Same in addText!
    var mTextDir = M.init(initial = Idle, final = {Done})
    mTextDir.addText(
      """
      group Go = {Wait}
      group Ready = {Run}
      exclusive {Ready, Fast}
      Idle -- Go[Ready] --> Wait
      Idle -- Go[Fast] --> Run
      Idle -- Go --> Done
      Wait -- Ok --> Done
      Run -- Ok --> Done
      triggers Idle, {Go}
      triggers Wait, Ok
      triggers Run, Ok
      """
    )
    check:
      mTextDir.groups.len == 2
      mTextDir.exclusives == @[{Ready, Fast}]
      mTextDir.triggers(Idle) == {Go}
      mTextDir.verify().len == 0

    # Inner `let active = Wait`, `for active in [Run]`, and `when true: let active = Idle`
    # shadowing `group active` all attach state entry, NOT group entry!
    let mShadow = M.build(initial = Idle, final = {Done}):
      group active = {Wait, Run}
      active.entry / {Open}
      block:
        let active = Wait
        active.entry / {Log}
      for active in [Run]:
        active.entry / {Setup}
      block:
        when true:
          let active = Idle
        active.entry / {Close}
      block:
        const (active, other) = (Done, Run)
        discard other
        active.exit / {Close}
      Idle -- Go --> Wait
      Wait -- Ok --> Run
      Run -- Ok --> Done
    check:
      mShadow.groups.len == 1
      mShadow.groups[0].entries == {Open}
      mShadow.entryEffects(Wait) == {Log}
      mShadow.entryEffects(Run) == {Setup}
      mShadow.entryEffects(Idle) == {Close}
      mShadow.exitEffects(Done) == {Close}

  test "a local of an `if` condition hides a group of its name (L14B-01)":
    let m = M.build(initial = Idle, final = {Done}):
      group active = {Wait, Run}
      if (let active = Wait; active != Idle):
        active.entry / {Log}
      Idle -- Go --> Wait
      Wait -- Ok --> Run
      Run -- Ok --> Done
    check:
      m.groups[0].entries == {}
      m.entryEffects(Wait) == {Log}

  test "a local of a condition below `.` hides a group of its name (L15B-01)":
    let m = M.build(initial = Idle, final = {Done}):
      group active = {Wait, Run}
      if (let active = Wait; active).ord > 0:
        active.entry / {Log}
      Idle -- Go --> Wait
      Wait -- Ok --> Run
      Run -- Ok --> Done
    check:
      m.groups[0].entries == {}
      m.entryEffects(Wait) == {Log}

  test "a local of a `for` header hides a group of its name (L26B-01)":
    let m = M.build(initial = Idle, final = {Done}):
      group active = {Wait, Run}
      for mark in (let active = Wait; [Log]):
        active.entry / mark
      Idle -- Go --> Wait
      Wait -- Ok --> Run
      Run -- Ok --> Done
    check:
      m.groups[0].entries == {}
      m.entryEffects(Wait) == {Log}

  test "a local of a `(;)` statement hides a group of its name (L27B-01)":
    let m = M.build(initial = Idle, final = {Done}):
      group active = {Wait, Run}
      block:
        let mark = (let active = Wait; Log)
        active.entry / mark
      Idle -- Go --> Wait
      Wait -- Ok --> Run
      Run -- Ok --> Done
    check:
      m.groups[0].entries == {}
      m.entryEffects(Wait) == {Log}

  test "direct UML bracket operator [] supports positive, negated, mixed, and set-trigger guards outside build":
    # The `[]` of `notation` must handle `!G`, mixed `[G1, !G2]`, pure positive
    # `[G1, G2]`, and `{T}[...]` directly.
    var m = M.init(initial = Idle, final = {Done})
    m.add(Idle -- Go[!Ready] --> Wait)
    m.add(Idle -- Go[Ready, !Fast] --> Run)
    m.add(Idle -- Go[Ready, Fast] / {Open} --> Done)
    m.add({Wait, Run} -- {Ok, Cancel}[!Ready] --> Done)
    m.add({Wait, Run} -- {Ok, Cancel}[Ready] --> Done)
    check:
      m.transitions(Idle).len == 3
      m.transitions(Idle)[0].guards == {}
      m.transitions(Idle)[0].negated == {Ready}
      m.transitions(Idle)[1].guards == {Ready}
      m.transitions(Idle)[1].negated == {Fast}
      m.transitions(Idle)[2].guards == {Ready, Fast}
      m.transitions(Idle)[2].negated == {}
      m.transitions(Idle)[2].effects == {Open}
      m.transitions(Wait)[0].triggers == {Ok, Cancel}
      m.transitions(Wait)[0].negated == {Ready}
      m.verify().len == 0

# --- The whole text of a machine ------------------------------------------------

func rich(): M =
  ## A machine with each kind of line that `$` gives.
  result = M.build(
    initial = Idle / {Setup, Log}, final = {Done}, ambient = {Cancel}
  ):
    group outer = {Wait, Run}
    group inner = {Run}
    oneOf {Ready, Fast}
    exclusive {Ready, VIP}
    exhaustive {Fast, VIP}
    implies VIP, Fast
    outer.entry / {Open}
    outer.exit / {Close}
    inner.exit / {Log}
    Idle -- Go[Ready, !VIP] / {Log} --> Wait
    Idle -- {Go, Retry}[Fast] --> Run
    Idle -- Go
    Wait -- Retry / {Log, Open}
    Wait -- Ok --> Run
    Run -- {Ok, Retry} --> Done
    {Wait, Run} -- Cancel / {Close} --> Done
    Idle.exit / {Log}
    Run.entry / {Setup, Open}
    triggers Idle, {Go, Retry}
    triggers Wait, {}
    ambient Idle, {}
    ambient Run, {Cancel, Go}
    ambient Done, {Cancel}

func random(seed: int): M =
  ## A machine with random parts, valid or not. Each value of `seed` gives the
  ## same machine when the module compiles and when it runs.
  var state = uint64(seed) * 0x9E3779B97F4A7C15'u64 + 1
  proc roll(count: int): int =
    state = state xor (state shl 13)
    state = state xor (state shr 7)
    state = state xor (state shl 17)
    int(state mod uint64(count))
  proc some[V: enum](chance: int): set[V] =
    for value in V:
      if roll(100) < chance:
        result.incl(value)
  template pick(V: typedesc): untyped = V(roll(ord(V.high) + 1))

  result = M.init(pick(S), some[S](25), some[T](20), some[E](25))
  if roll(2) == 0:
    result.addGroup("outer", {Wait, Run, pick(S)}, some[E](30), some[E](30))
    if roll(2) == 0:
      result.addGroup("inner", {Run}, some[E](30), some[E](30))
  for _ in 0 ..< roll(3):
    let guards = some[G](60)
    if guards.card >= 2:
      case roll(3)
      of 0: result.addExclusive(guards)
      of 1: result.addExhaustive(guards)
      else: result.addOneOf(guards)
  if roll(3) == 0:
    result.addImplies(VIP, Ready)
  for _ in 0 ..< roll(9):
    let source = pick(S)
    let internal = roll(4) == 0
    result.add(
      FsmTransition[S, T, G, E](
        source: source,
        triggers: some[T](35),
        guards: some[G](20),
        negated: some[G](20),
        target: if internal: source else: pick(S),
        effects: some[E](30),
        internal: internal,
      )
    )
  for value in S:
    if roll(4) == 0:
      result.setTriggers(value, some[T](40))
    if roll(4) == 0:
      result.setAmbient(value, some[T](30))
    if roll(4) == 0:
      result.add(value.entry / some[E](40))
    if roll(4) == 0:
      result.add(value.exit / some[E](40))

proc checkRoundTrip[seed: static int]() =
  const
    made = random(seed)
    text = $made
  # Each part of the start value differs from what the text can leave out.
  var copy = M.init(initial = S.high)
  copy.addText(text)
  checkpoint("random machine " & $seed & ":\n" & text)
  check:
    $copy == text
    diff(made, copy).len == 0
    copy.initial == made.initial and copy.startEffects == made.startEffects
    copy.final == made.final and copy.ambient == made.ambient
    copy.groups == made.groups and copy.implications == made.implications
    made.isContradictoryOrEquivalent(copy)

func isContradictory(m: M): bool =
  not m.isValidFacts({}, {})

func isContradictoryOrEquivalent(a, b: M): bool =
  ## No machine with contradictory guard constraints is equivalent to another.
  if a.isContradictory:
    b.isContradictory
  else:
    equivalent(a, b, strict = true)

proc checkRoundTrips[first, last: static int]() =
  checkRoundTrip[first]()
  when first < last:
    checkRoundTrips[first + 1, last]()

suite "Round trip through text":
  test "addText reads each line that `$` gives":
    const text = $rich()
    var copy = M.init(initial = Done, startEffects = {Close})
    copy.addText(text)
    check:
      "initial Idle / {Setup, Log}" in text
      "final {Done}" in text
      "\nambient {Cancel}\n" in text
      "ambient Idle, {}" in text
      "triggers Wait, {}" in text
      "group outer.entry / {Open}" in text
      $copy == text
      diff(rich(), copy).len == 0
      equivalent(rich(), copy, strict = true)
      copy.verify() == rich().verify() or copy.verify().len == rich().verify().len

  test "40 random machines survive the round trip":
    checkRoundTrips[1, 40]()

  test "a declaring line sets its field, and `initial` alone drops the start effects":
    var m = M.init(
      initial = Run, final = {Wait}, ambient = {Go}, startEffects = {Setup, Log}
    )
    m.addText(
      """
      # The header of a machine as text.
      initial Idle
      final Done
      ambient Cancel
      """
    )
    check:
      m.initial == Idle and m.startEffects == {}
      m.final == {Done}
      m.ambient == {Cancel}
    m.addText("initial Wait / {Setup, Log}")
    m.addText("final {Run, Done}")
    m.addText("ambient {Cancel, Go}")
    check:
      m.initial == Wait and m.startEffects == {Setup, Log}
      m.final == {Run, Done}
      m.ambient == {Cancel, Go}

  test "addText takes the effects of a group with and without the word `group`":
    var m = M.init(initial = Idle, final = {Done})
    m.addText(
      """
      group active = {Wait, Run}
      active.entry / {Open}
      group active.exit / {Close, Log}
      final active + {Done}
      """
    )
    # A group of an earlier text is known by its name.
    m.addText("group active.entry / {Setup}")
    check:
      m.groups[0].entries == {Open, Setup}
      m.groups[0].exits == {Close, Log}
      m.final == {Wait, Run, Done}
    expect AssertionDefect:
      m.addText("group absent.entry / {Open}")

  test "a machine with no guards and no effects survives the round trip":
    const bare = Bare.build(initial = Off, final = {Gone}):
      group active = {Low, High}
      Off -- Start --> Low
      active -- Stop --> Gone
      triggers Off, Start
    const text = $bare
    var copy = Bare.init(initial = Gone)
    copy.addText(text)
    check $copy == text and copy.verify().len == 1

  test "build does not wrap set[T] object field matching an enum value name (L33B1-03)":
    type
      LowerS = enum idle, busy
      LowerT = enum start, stop
      LowerM = FsmMachine[LowerS, LowerT, FsmNoGuard, FsmNoEffect]
    let cfg = (start: {LowerT.start, LowerT.stop})
    let m = LowerM.build(initial = idle, final = {busy}):
      triggers idle, cfg.start
      idle -- start --> busy
      idle -- stop --> busy
    check:
      m.verify().len == 0
      m.triggers(idle) == {LowerT.start, LowerT.stop}

  test "build resolves module-qualified generic FsmMachine aliases and empty/paren sets (L34B1-04, L34B1-05)":
    type
      QualS = enum qA, qB
      QualT = enum qGo
      SimpleAlias[A, B] = fefsm.FsmMachine[A, B, fefsm.FsmNoGuard, fefsm.FsmNoEffect]
      QualMachine = SimpleAlias[QualS, QualT]

    let qm = QualMachine.build(initial = qA, final = {qB}):
      qA -- qGo --> qB
    check qm.verify().len == 0

    let em = M.build(initial = Idle, final = {Done}):
      Idle -- Go / ({}) --> Done
      {}.entry / {Open}
      ({}).exit / {Close}
      entry({}) / {Open}
      exit({}) / {Close}
    check em.verify().len == 0

  test "build handles parenthesized single-arg directives, non-mark region calls, and qualified generic params (L35B1-08, L35B1-09, L35B1-11)":
    type
      ParS {.pure.} = enum pIdle, pDone
      ParT {.pure.} = enum pGo
      ParG {.pure.} = enum pReady
      ParM = FsmMachine[ParS, ParT, ParG, FsmNoEffect]
      RegionCfg = object
        name: string
    proc region(x: string) =
      discard

    let cfg = RegionCfg(name: "eu")
    let pm = ParM.build(initial = pIdle, final = {pDone}):
      region(cfg.name)
      exhaustive (pReady)
      triggers pIdle, (pGo)
      ambient pIdle, (pGo)
      pIdle -- pGo[pReady] --> pDone
    check:
      pm.verify().len == 0
      ParT.pGo in pm.triggers(ParS.pIdle)
      ParT.pGo in pm.ambientOf(ParS.pIdle)

    var txtM = ParM.init(initial = pIdle)
    txtM.addText(
      """
      final (pDone)
      exhaustive (pReady)
      triggers pIdle, (pGo)
      ambient pIdle, (pGo)
      pIdle -- pGo[pReady] --> pDone
      """
    )
    check txtM.verify().len == 0

    # Generic alias whose type parameter shares the name of an outer type (`S`).
    type
      SameNameAlias[S] = FsmMachine[test_notation.S, S, FsmNoGuard, FsmNoEffect]
      BoundSameName = SameNameAlias[ParT]
    let sm = BoundSameName.build(initial = Idle, final = {Done}):
      Idle -- pGo --> Done
    check sm.verify().len == 0
