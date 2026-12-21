## Tests for rendering (`$`, `lines`, `diff`, `toMermaid`, `toDot`) and
## `FsmCoverage` with its LCOV export.

import std/[importutils, sequtils, strutils, unittest]
import fefsm, fefsm/fsm_erasure

type
  S = enum
    Idle
    Wait
    Retry
    Done

  T = enum
    Start
    Tick
    Fail
    Ok

  G = enum
    CanRetry
    VIP

  E = enum
    Setup
    Open
    Close
    Log

notation(S, T, G, E)

type M = FsmMachine[S, T, G, E]

type
  WS = enum Note, State, Done
  WT = enum Go
  CS = enum work, g_work, Done
  CovCtx = ref object
    state: S

proc holds(c: CovCtx, g: G): bool = false
proc runEffect(c: CovCtx, e: E) = discard

notation(WS, WT, FsmNoGuard, FsmNoEffect)
notation(CS, WT, FsmNoGuard, FsmNoEffect)

type
  ResS = enum `end`, direction, fork, join, choice, default, href, root, stateDiagram
  ResT = enum Step

notation(ResS, ResT, FsmNoGuard, FsmNoEffect)

const thisFile = currentSourcePath()

suite "Rendering and FsmCoverage":
  test "print, diff, Mermaid, and DOT include groups, negated guards, constraints, and start effects":
    let m1 = M.build(initial = Idle / {Setup}, final = {Done}, ambient = {Start}):
      group active = {Wait, Retry}
      active.entry / {Open}
      active.exit / {Close}
      implies VIP, CanRetry
      {Idle, Wait, Retry} -- Start --> Wait
      Wait -- Ok / {Log} --> Done
      Wait -- Fail[CanRetry] --> Retry
      Wait -- Fail[!CanRetry] --> Done
      Retry -- Tick --> Wait
      triggers Idle, Start

    let text = $m1
    check:
      "group active = {Wait, Retry}" in text
      "implies VIP, CanRetry" in text
      "initial Idle / {Setup}" in text
      "Wait -- Fail[!CanRetry] --> Done" in text
      "active.entry / {Open}" in text
      "active.exit / {Close}" in text

    let mmd = m1.toMermaid(showAmbient = false)
    check:
      "state \"active<br>entry / Open<br>exit / Close\" as active {" in mmd
      "[*] --> Idle : / Setup" in mmd
      "Wait --> Done : Fail [!CanRetry]" in mmd
      "Retry --> Wait : Start" notin mmd # ambient hidden

    let dot = m1.toDot(name = "demo", showAmbient = false)
    check:
      "subgraph \"cluster_active\" {" in dot
      "label=\"active\\nentry / Open\\nexit / Close\"" in dot
      "\"__initial\" -> \"Idle\" [label=\"/ Setup\"]" in dot

    let m2 = M.build(initial = Idle, final = {Done}):
      Idle -- Start --> Done
    let d = diff(m2, m1)
    check:
      "- Idle -- Start --> Done" in d
      "+ group active = {Wait, Retry}" in d

  test "Mermaid escapes reserved keywords like Note or State":
    let m = FsmMachine[WS, WT, FsmNoGuard, FsmNoEffect].build(initial = Note, final = {Done}):
      Note -- Go --> State
      State -- Go --> Done
    let mmd = m.toMermaid()
    check:
      "as s_Note" in mmd
      "as s_State" in mmd

  test "Mermaid deduplicates group IDs colliding with state names":
    # No typed machine has such a group, but a model made by hand can.
    var m = toModel(FsmMachine[CS, WT, FsmNoGuard, FsmNoEffect].build(
      initial = CS.work, final = {CS.Done}
    ) do:
      group both = {CS.work, CS.g_work}
      CS.work -- Go --> CS.g_work
      CS.g_work -- Go --> CS.Done)
    m.groups[0].name = "work"
    let mmd = m.toMermaid()
    check:
      "state \"work\" as g_work_2 {" in mmd

  test "FsmCoverage records, merges, and reports missed transitions":
    let m = M.build(initial = Idle, final = {Done}):
      Idle -- {Start, Ok} --> Done
      Idle -- Fail --> Idle

    let c = CovCtx(state: Idle)

    var cov1 = FsmCoverage.init(m)
    cov1.record(m.step(c, c.state, Start))
    check cov1.missed(m).len == 2 # Ok on row 0, Fail on row 1

    c.state = Idle
    var cov2 = FsmCoverage[S, T].init(m)
    cov2.record(m.step(c, c.state, Fail))
    cov1.merge(cov2)
    check:
      cov1.missed(m).len == 1
      cov1.missed(m)[0].triggers == {Ok}
      "never fired on {Ok}" in $cov1.missed(m)
      m.totalTransitions() == 2
      cov1.missedCount(m) == 1
      cov1.hitCount(m) == 1
      cov1.summary(m) == "1/2"
      cov1.summary(m, "demo") == "demo=1/2"

  test "nested groups declared inner-before-outer render as nested containers in Mermaid and DOT":
    let m = M.build(initial = Idle, final = {Done}):
      group inner = {Wait}
      group outer = {Wait, Retry}
      inner.entry / {Log}
      outer.entry / {Open}
      outer.exit / {Close}
      Idle -- Start --> Wait
      Wait -- Fail --> Retry
      Retry -- Tick --> Wait
      Wait -- Ok --> Done

    let mmd = m.toMermaid()
    let outerMmd = mmd.find("state \"outer<br>entry / Open<br>exit / Close\" as outer {")
    let innerMmd = mmd.find("    state \"inner<br>entry / Log\" as inner {")
    check:
      outerMmd >= 0
      innerMmd > outerMmd

    let dot = m.toDot(name = "nested")
    let outerDot = dot.find("subgraph \"cluster_outer\" {")
    let innerDot = dot.find("    subgraph \"cluster_inner\" {")
    check:
      outerDot >= 0
      innerDot > outerDot

  test "toMermaid escapes quotes in state and group labels and rejects empty raw model groups":
    let m = M.build(initial = Idle, final = {Done}):
      group active = {Wait}
      Idle -- Start --> Wait
      Wait -- Ok --> Done
    var model = toModel(m)
    model.states[ord(Wait)] = "Wait \"quoted\""
    model.groups[0].name = "act \"r\""
    let mmd = model.toMermaid()
    check:
      "act #quot;r#quot;" in mmd
      "Wait #quot;quoted#quot;" in mmd

    # Raw FsmModel with two empty groups must not cycle in groupForest.
    model.groups.add(FsmModelGroup(name: "e1"))
    model.groups.add(FsmModelGroup(name: "e2"))
    let mmdSafe = model.toMermaid()
    let dotSafe = model.toDot()
    check:
      "stateDiagram-v2" in mmdSafe
      "digraph" in dotSafe

  test "FsmCoverage takes the steps of its machine only, ignores unhandled ones, and keeps rank and origin":
    let m1 = M.build(initial = Idle, final = {Done}):
      Idle -- {Start, Ok} --> Done
      Idle -- Fail --> Idle
    let m2 = M.build(initial = Idle, final = {Done}):
      Idle -- Fail --> Idle
      Idle -- {Start, Ok} --> Done

    let c = CovCtx(state: Idle)
    # An unhandled step counts for nothing.
    var cov = initCoverage(m1)
    cov.record(m1.step(c, c.state, Tick)) # unhandled
    cov.record(m1.step(c, c.state, Fail)) # rank 1
    let misses = cov.missed(m1)
    check:
      misses.len == 1
      misses[0].rank == 0
      misses[0].triggers == {Start, Ok}
      misses[0].origin.line == m1.origin(Idle, 0).line
      "test_render.nim(" in $misses[0]

    # A table rejects another machine on merge and missed.
    let covA = FsmCoverage[S, T].init(m1)
    var covB = FsmCoverage[S, T].init(m2)
    expect AssertionDefect:
      covB.merge(covA)
    expect AssertionDefect:
      discard covA.missed(m2)
    # The rows tell two machines apart also when their fingerprints are equal.
    block:
      let shorter = M.build(initial = Idle, final = {Done}):
        Idle -- Start --> Done
      var collided = initCoverage(shorter)
      privateAccess(typeof(collided))
      collided.shape = covA.shape
      expect AssertionDefect:
        collided.merge(covA)

    # A table rejects record() from a different machine: a rank that its machine
    # does not have, and the same rank with another effect.
    let m3 = M.build(initial = Idle, final = {Done}):
      Idle -- Start --> Idle
      Idle -- Ok --> Idle
      Idle -- Fail --> Done
    let c3 = CovCtx(state: Idle)
    var sized = initCoverage(m1)
    expect AssertionDefect:
      sized.record(m3.step(c3, c3.state, Fail)) # rank 2, and m1 has 2 rows

    let m1Fx = M.build(initial = Idle, final = {Done}):
      Idle -- {Start, Ok} / {Log} --> Done
      Idle -- Fail --> Idle
    let cFx = CovCtx(state: Idle)
    let firedFx = m1Fx.step(cFx, cFx.state, Start)
    expect AssertionDefect:
      sized.record(firedFx)
    expect AssertionDefect:
      discard sized.missed(m1Fx)

  test "toMermaid escapes expanded Mermaid reserved words (end, direction, fork, join, choice, default, href, root, stateDiagram)":
    let m = FsmMachine[ResS, ResT, FsmNoGuard, FsmNoEffect].build(initial = direction, final = {`end`}):
      group scale = {fork}
      direction -- Step --> fork
      fork -- Step --> join
      join -- Step --> choice
      choice -- Step --> default
      default -- Step --> href
      href -- Step --> root
      root -- Step --> stateDiagram
      stateDiagram -- Step --> `end`
    let mmd = m.toMermaid()
    check:
      "s_end" in mmd
      "s_direction" in mmd
      "s_fork" in mmd
      "s_join" in mmd
      "s_choice" in mmd
      "s_default" in mmd
      "s_href" in mmd
      "s_root" in mmd
      "s_stateDiagram" in mmd
      "g_scale" in mmd

  test "toMermaid escapes quotes, colons, and semicolons in start effects and edge labels":
    let m = M.build(initial = Idle / {Open}, final = {Done}):
      Idle -- Start[CanRetry] / {Log} --> Done
    var model = toModel(m)
    model.effects[ord(Open)] = "Open \"boot\":1;2"
    model.triggers[ord(Start)] = "Start \"go\":a;b"
    model.guards[ord(CanRetry)] = "Retry \"ok\":x;y"
    model.effects[ord(Log)] = "Log \"fx\":p;q"
    let mmd = model.toMermaid()
    check:
      "Open #quot;boot#quot;#58;1#59;2" in mmd
      "Start #quot;go#quot;#58;a#59;b" in mmd
      "Retry #quot;ok#quot;#58;x#59;y" in mmd
      "Log #quot;fx#quot;#58;p#59;q" in mmd

  test "every use of an FsmCoverage that no machine initialized raises":
    let m = M.build(initial = Idle, final = {Done}):
      Idle -- Start --> Done
      Idle -- Fail --> Idle
    let c = CovCtx(state: Idle)
    let fired = m.step(c, c.state, Fail)
    let ignored = m.step(c, c.state, Tick)
    check fired.handled and not ignored.handled
    var blank: FsmCoverage[S, T]
    var ready = initCoverage(m)

    template refuses(use: untyped) =
      var message = ""
      try:
        use
      except AssertionDefect as problem:
        message = problem.msg
      check "FsmCoverage is not initialized; make it with `initCoverage(machine)`" in message

    refuses(blank.record(fired))
    refuses(blank.record(ignored))
    refuses(blank.merge(ready))
    refuses(ready.merge(blank))
    refuses(blank.merge(FsmCoverage[S, T]()))
    refuses:
      discard blank.missed(m)
    refuses:
      discard blank.missedCount(m)
    refuses:
      discard blank.hitCount(m)
    refuses:
      discard blank.summary(m)
    refuses:
      discard blank.toLcov(m)
    check ready.missedCount(m) == 2

  test "bare single-effect `/` shorthand on transitions, guards, entry/exit, and initial":
    let m = M.build(initial = Idle / Open, final = {Done}):
      Idle.exit / Close
      Done.entry / Open
      Idle -- Start[!CanRetry] / Log --> Done
      Idle -- Fail / Log --> Idle
    check m.startEffects == {Open}
    check m.totalTransitions() == 2
    var cov = initCoverage(m)
    let ctx = CovCtx(state: Idle)
    cov.record(m.step(ctx, ctx.state, Start))
    check cov.hitCount(m) == 1
    check cov.summary(m, "bare") == "bare=1/2"

  test "toMermaid and toDot reject malformed FsmModel via validateModel":
    expect AssertionDefect:
      discard toMermaid(FsmModel())
    expect AssertionDefect:
      discard toDot(FsmModel())

  test "full lines add the initial and final states and the trigger contracts":
    let m = M.build(initial = Idle, final = {Done}, ambient = {Fail}):
      group active = {Wait, Retry}
      active.entry / {Open}
      oneOf {CanRetry, VIP}
      Idle -- Start --> Wait
      Wait -- {Ok, Fail} --> Done
      Retry.exit / {Log}
      triggers Idle, Start
      triggers Wait, {Ok, Fail}
      ambient Idle, {}
      ambient {Retry, Done}, {Tick}
    const short = @[
      "group active = {Wait, Retry}",
      "oneOf {CanRetry, VIP}",
      "Idle -- Start --> Wait",
      "Wait -- {Fail, Ok} --> Done",
      "group active.entry / {Open}",
      "Retry.exit / {Log}",
    ]
    check:
      m.lines(full = false) == short
      m.lines == m.lines(full = true)
      $m == m.lines.join("\n")
      m.lines == @[
        "group active = {Wait, Retry}",
        "oneOf {CanRetry, VIP}",
        "initial Idle",
        "final {Done}",
        "ambient {Fail}",
        "triggers Idle, {Start}",
        "triggers Wait, {Fail, Ok}",
        "ambient Idle, {}",
        "ambient Retry, {Tick}",
        "ambient Done, {Tick}",
        "Idle -- Start --> Wait",
        "Wait -- {Fail, Ok} --> Done",
        "group active.entry / {Open}",
        "Retry.exit / {Log}",
      ]
      # A model has the contract of each state, and marks what nobody declared.
      toModel(m).lines(full = false) == short
      toModel(m).lines == @[
        "group active = {Wait, Retry}",
        "oneOf {CanRetry, VIP}",
        "initial Idle",
        "final {Done}",
        "triggers Idle, {Start}",
        "triggers Wait, {Fail, Ok}",
        "ambient Idle, {}",
        "ambient Wait, {Fail} # inferred",
        "ambient Retry, {Tick}",
        "ambient Done, {Tick}",
        "Idle -- Start --> Wait",
        "Wait -- {Fail, Ok} --> Done",
        "group active.entry / {Open}",
        "Retry.exit / {Log}",
      ]
    # A start effect is on the `initial` line in both modes.
    let started = M.init(initial = Wait, startEffects = {Setup})
    check:
      started.lines(full = false) == @["initial Wait / {Setup}"]
      started.lines == @["initial Wait / {Setup}"]
      M.init(initial = Wait).lines(full = false).len == 0
      M.init(initial = Wait).lines == @["initial Wait"]

  test "the lines tell the effects of a group from the ones of a state":
    var onGroup, onState = M.init(initial = Idle)
    for m in [addr onGroup, addr onState]:
      m[].add(Idle -- Start --> Wait)
      m[].addGroup("waiting", {Wait, Retry})
    onGroup.add(groupEntry[S]("waiting") / {Open})
    onGroup.add(groupExit[S]("waiting") / {Close})
    onState.add(Wait.entry / {Open})
    onState.add(Wait.exit / {Close})
    const changes = @[
      "- group waiting.entry / {Open}", "- group waiting.exit / {Close}",
      "+ Wait.entry / {Open}", "+ Wait.exit / {Close}",
    ]
    check:
      diff(onGroup, onState) == changes
      diff(onGroup, onState, full = false) == changes
      diff(toModel(onGroup), toModel(onState)) == changes

  test "a full diff is empty only for machines with the same structure":
    func base(): M =
      M.build(initial = Idle, final = {Done}):
        group active = {Wait, Retry}
        active.entry / {Open}
        active.exit / {Close}
        exclusive {CanRetry, VIP}
        implies VIP, CanRetry
        Idle -- Start --> Wait
        Wait -- Tick --> Wait
        Wait -- Ok --> Done
        Retry -- Tick[VIP] --> Wait
        Idle.entry / {Setup}
        Idle.exit / {Log}

    func arrow(
        source, target: S, triggers: set[T], internal = false
    ): FsmTransition[S, T, G, E] =
      FsmTransition[S, T, G, E](
        source: source, triggers: triggers, target: target, internal: internal
      )

    # Each entry changes one thing. `hidden` tells what a diff with
    # `full = false` does not show.
    var variants: seq[tuple[what: string, m: M, hidden: bool]]
    template variant(name: string, isHidden: bool, change: untyped) =
      block:
        var m {.inject.} = base()
        change
        variants.add((name, m, isHidden))

    variant("initial", true):
      m.initial = Wait
    variant("start effects", false):
      m.startEffects = {Log}
    variant("final", true):
      m.final = {Done, Retry}
    variant("no final", true):
      m.final = {}
    variant("ambient", true):
      m.ambient = {Fail}
    variant("local triggers", true):
      m.setTriggers(Idle, {Start})
    variant("empty local triggers", true):
      m.setTriggers(Done, {})
    variant("ambient of a state", true):
      m.setAmbient(Wait, {Fail})
    variant("empty ambient of a state", true):
      m.setAmbient(Wait, {})
    variant("ambient of a final state", true):
      m.setAmbient(Done, {Fail})
    variant("group", false):
      m.addGroup("inner", {Retry})
    variant("group effect", false):
      m.add(groupEntry[S]("active") / {Log})
    variant("exhaustive", false):
      m.addExhaustive({CanRetry, VIP})
    variant("implies", false):
      m.addImplies(CanRetry, VIP)
    variant("transition", false):
      m.add(@[arrow(Wait, Idle, {Fail})])
    variant("empty transition", false):
      m.add(@[arrow(Wait, Idle, {})])
    variant("internal", false):
      m.add(@[arrow(Wait, Wait, {Fail}, internal = true)])
    variant("self loop", false):
      m.add(@[arrow(Wait, Wait, {Fail})])
    variant("entry", false):
      m.add(Wait.entry / {Log})
    variant("exit", false):
      m.add(Wait.exit / {Log})

    const none = newSeq[string]()
    check:
      diff(base(), base()) == none
      diff(base(), base(), full = false) == none
      diff(toModel(base()), toModel(base())) == none
    for i, (what, m, hidden) in variants:
      checkpoint(what)
      check:
        diff(base(), m).len > 0
        diff(base(), m) == diff(base(), m, full = true)
        diff(toModel(base()), toModel(m)).len > 0
        (diff(base(), m, full = false).len == 0) == hidden
        (diff(toModel(base()), toModel(m), full = false).len == 0) == hidden
      for j in 0 ..< i:
        checkpoint(what & " against " & variants[j].what)
        check:
          diff(variants[j].m, m).len > 0
          diff(toModel(variants[j].m), toModel(m)).len > 0
    check diff(base(), variants[0].m) == @["- initial Idle", "+ initial Wait"]

  test "a full diff of models sees fields that no typed machine sets alone":
    let base = toModel(M.build(initial = Idle) do:
      Idle -- Start --> Wait
      Wait -- Tick --> Idle)
    var declared, ambientDeclared, extraTrigger, expectsFinal = base
    declared.declared.incl(ord(Idle))
    ambientDeclared.ambientDeclared.incl(ord(Idle))
    extraTrigger.stateTriggers[ord(Idle)].incl(ord(Fail))
    expectsFinal.expectFinal = true
    for changed in [declared, ambientDeclared, extraTrigger, expectsFinal]:
      check:
        diff(base, changed, full = false).len == 0
        diff(base, changed).len > 0
    check diff(base, expectsFinal) == @["+ final {}"]
    expect AssertionDefect:
      discard lines(FsmModel())

  test "toLcov counts the triggers that fired on each line":
    var m = M.init(initial = Idle, final = {S.Done})
    template at(fileName: string, lineNumber: int, fullPath = ""): FsmCodeOrigin =
      FsmCodeOrigin(file: fileName, line: lineNumber, path: fullPath)

    m.addAt(Idle -- {Start, Tick} --> Wait, at("b.nim", 30, "/src/b.nim"))
    m.addAt({Idle, Wait} -- Ok --> S.Done, at("b.nim", 4, "/src/b.nim"))
    m.addAt(Wait -- {Start, Fail} --> Idle, at("a.nim", 12))
    m.addAt(Wait -- Tick --> Wait, at("b.nim", 100, "/src/b.nim"))
    # No place in a source file: these rows are left out.
    m.addAt(Retry -- Ok --> S.Done, at("", 7))
    m.addAt(Retry -- Tick --> S.Done, at("c.nim", 0))
    m.addAt(Retry -- Fail --> S.Done, FsmCodeOrigin())

    var cover = initCoverage(m)
    check cover.toLcov(m) == """
TN:
SF:/src/b.nim
DA:4,0
DA:30,0
DA:100,0
LF:3
LH:0
end_of_record
TN:
SF:a.nim
DA:12,0
LF:1
LH:0
end_of_record
"""
    proc fire(source: S, trigger: T) =
      var state = source
      cover.record(m.step(CovCtx(), state, trigger))

    # Two triggers of one row, the same trigger again, and two rows of one line.
    for (source, trigger) in {Idle: Start, Idle: Tick, Idle: Start, Idle: Ok, Wait: Ok, Wait: Fail}:
      fire(source, trigger)
    check cover.toLcov(m, testName = "wait_test") == """
TN:wait_test
SF:/src/b.nim
DA:4,2
DA:30,2
DA:100,0
LF:3
LH:2
end_of_record
TN:wait_test
SF:a.nim
DA:12,1
LF:1
LH:1
end_of_record
"""
    check:
      # A hit line can have a trigger that never fired.
      cover.missed(m).anyIt(it.origin.file == "a.nim" and it.triggers == {Start})
      cover.toLcov(m, "two\nlines").startsWith("TN:two lines\nSF:")
      initCoverage(M.init(initial = Idle)).toLcov(M.init(initial = Idle)) == ""
    # A table of another machine does not work.
    expect AssertionDefect:
      discard cover.toLcov(M.init(initial = Idle))

    # The origins of `build` give the full path of this file.
    let built = M.build(initial = Idle, final = {Done}):
      Idle -- Start --> Done
    # A release build has no full path, and then the name of the file is there.
    const source =
      when defined(fefsmFullPaths) or not (defined(release) or defined(danger)):
        thisFile
      else:
        "test_render.nim"
    check ("SF:" & source & "\n") in initCoverage(built).toLcov(built)
