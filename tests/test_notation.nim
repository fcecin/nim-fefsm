## Tests for UML arrow notation, `build`, `verified`, `addText`, regions,
## negated guards, and guard constraints.

import std/unittest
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

suite "UML notation and build":
  test "arrows support single/set sources, single/set triggers, guards, negation, and effects":
    let m = M.build(initial = Idle / {Setup}, final = {Done}, ambient = {Cancel}):
      Idle -- Go[Ready, !Fast] / {Log} --> Run
      Idle -- Go[not Ready] --> Wait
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

  test "regions and guard constraints work in build and round-trip through addText":
    const m = M.build(initial = Idle / {Setup}, final = {Done}):
      region active = {Wait, Run}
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
    var parsed = M.init(initial = Idle, final = {Done})
    parsed.addText(printed)
    check:
      $parsed == printed
      parsed.regions == m.regions
      parsed.exclusives == m.exclusives
      parsed.exhaustives == m.exhaustives
      parsed.implications == m.implications
      parsed.startEffects == m.startEffects
      parsed.verify().len == 0

  test "verified compiles constant machines and rejects defects":
    const m = M.verified(initial = Idle, final = {Done}):
      Idle -- Go --> Done
    check m.transitions(Idle).len == 1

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

  test "build supports single-guard exhaustive, qualified triggers, empty effect set, positional headers, and branch-scoped regions":
    let flag = false
    let m = M.build(Idle, {Done}, {Cancel}, {Setup}):
      exhaustive Ready
      triggers Idle, T.Go
      triggers Wait, {Ok}
      triggers Run, {Ok}
      if flag:
        region machine = {Wait}
        machine.entry / {Open}
      else:
        region machine = {Run}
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
      m.regions.len == 1
      m.regions[0].name == "machine"
      m.regions[0].states == {Run}
      m.regions[0].entries == {Log}
      m.transitions(Idle)[0].effects == {}

  test "addText binds region names for subsequent arrows in the same block":
    var m = M.init(initial = Idle, final = {Done})
    m.addText(
      """
      region active = {Wait, Run}
      Idle -- Go --> Wait
      Wait -- Ok --> Run
      Run -- Ok --> Done
      active -- Cancel --> Done
      active.entry / {Open}
      """
    )
    check:
      m.regions.len == 1
      m.regions[0].entries == {Open}
      m.transitions(Wait).len == 2
      m.transitions(Run).len == 2
      m.verify().len == 0

  test "build supports positional startEffects header, when-scoped regions, and non-shadowing addText":
    let mPos = M.build(Idle / {Setup}, {Done}):
      Idle -- Go --> Done
      triggers Idle, Go
    check:
      mPos.startEffects == {Setup}
      mPos.final == {Done}
      mPos.verify().len == 0

    let mWhen = M.build(initial = Idle, final = {Done}):
      when true:
        region r = {Wait}
      r.entry / {Log}
      Idle -- Go --> Wait
      Wait -- Ok --> Done
    check:
      mWhen.regions.len == 1
      mWhen.regions[0].name == "r"
      mWhen.regions[0].entries == {Log}
      mWhen.entryEffects(Wait) == {}

    var evals = 0
    proc makeSet(): set[S] =
      inc evals
      {Wait}
    var mText = M.init(initial = Idle, final = {Done})
    mText.addText(
      """
      region m = makeSet()
      m.entry / {Open}
      Idle -- Go --> Wait
      Wait -- Ok --> Done
      """
    )
    check:
      evals == 1
      mText.regions.len == 1
      mText.regions[0].name == "m"
      mText.regions[0].entries == {Open}

  test "entry(r)/exit(r) call syntax attaches region boundary effects and empty regionEntry/Exit raises":
    let mCall = M.build(initial = Idle, final = {Done}):
      region active = {Wait, Run}
      entry(active) / {Open}
      exit(active) / {Close}
      Idle -- Go --> Wait
      Wait -- Ok --> Run
      Run -- Ok --> Done
    check:
      mCall.regions.len == 1
      mCall.regions[0].entries == {Open}
      mCall.regions[0].exits == {Close}
      mCall.entryEffects(Wait) == {}
      mCall.exitEffects(Run) == {}

    expect AssertionDefect:
      discard regionEntry[S]("")
    expect AssertionDefect:
      discard regionExit[S]("")

    # Region sharing a trigger/effect name in addText does not hijack trigger/effect/target positions.
    var mReuse = M.init(initial = Idle, final = {Done})
    mReuse.addText(
      """
      region Go = {Wait}
      Idle -- Go / {Log} --> Wait
      Wait -- Ok --> Done
      """
    )
    check:
      mReuse.regions.len == 1
      mReuse.transitions(Idle).len == 1
      mReuse.transitions(Idle)[0].triggers == {Go}

  test "region sharing a trigger or guard name does not hijack directives, and shadowed local stops region entry/exit redirect":
    # Region named Go or Ready must NOT hijack `triggers`, `ambient`, or `exclusive`!
    let mDirectives = M.build(initial = Idle, final = {Done}):
      region Go = {Wait}
      region Ready = {Run}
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
      mDirectives.regions.len == 2
      mDirectives.exclusives == @[{Ready, Fast}]
      mDirectives.triggers(Idle) == {Go}
      mDirectives.ambientOf(Wait) == {Cancel}
      mDirectives.verify().len == 0

    # Same in addText!
    var mTextDir = M.init(initial = Idle, final = {Done})
    mTextDir.addText(
      """
      region Go = {Wait}
      region Ready = {Run}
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
      mTextDir.regions.len == 2
      mTextDir.exclusives == @[{Ready, Fast}]
      mTextDir.triggers(Idle) == {Go}
      mTextDir.verify().len == 0

    # Inner `let active = Wait`, `for active in [Run]`, and `when true: let active = Idle`
    # shadowing `region active` all attach state entry, NOT region entry!
    let mShadow = M.build(initial = Idle, final = {Done}):
      region active = {Wait, Run}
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
      mShadow.regions.len == 1
      mShadow.regions[0].entries == {Open}
      mShadow.entryEffects(Wait) == {Log}
      mShadow.entryEffects(Run) == {Setup}
      mShadow.entryEffects(Idle) == {Close}
      mShadow.exitEffects(Done) == {Close}

  test "direct UML bracket operator [] supports positive, negated, mixed, and set-trigger guards outside build":
    # Regression: moving internal `fefsmGuardTerm` into fefsm/private previously broke
    # direct `[]` calls outside `machine`/`build`/`addText` because `varargs[T, conv]`
    # resolves `conv` in the caller's scope. The hygienic macro `[]` must handle `!G`,
    # `not G`, mixed `[G1, !G2]`, pure positive `[G1, G2]`, and `{T}[...]` directly.
    var m = M.init(initial = Idle, final = {Done})
    m.add(Idle -- Go[!Ready] --> Wait)
    m.add(Idle -- Go[Ready, !Fast] --> Run)
    m.add(Idle -- Go[Ready, Fast] / {Open} --> Done)
    m.add({Wait, Run} -- {Ok, Cancel}[not Ready] --> Done)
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
