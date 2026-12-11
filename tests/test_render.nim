## Tests for rendering (`$`, `diff`, `toMermaid`, `toDot`) and `FsmCoverage`.

import std/[strutils, unittest]
import fefsm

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
  CS = enum work, r_work, Done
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

suite "Rendering and FsmCoverage":
  test "print, diff, Mermaid, and DOT include regions, negated guards, constraints, and start effects":
    let m1 = M.build(initial = Idle / {Setup}, final = {Done}, ambient = {Start}):
      region active = {Wait, Retry}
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
      "region active = {Wait, Retry}" in text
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
      "+ region active = {Wait, Retry}" in d

  test "Mermaid escapes reserved keywords like Note or State":
    let m = FsmMachine[WS, WT, FsmNoGuard, FsmNoEffect].build(initial = Note, final = {Done}):
      Note -- Go --> State
      State -- Go --> Done
    let mmd = m.toMermaid()
    check:
      "as s_Note" in mmd
      "as s_State" in mmd

  test "Mermaid deduplicates region IDs colliding with state names":
    let m = FsmMachine[CS, WT, FsmNoGuard, FsmNoEffect].build(initial = CS.work, final = {CS.Done}):
      region work = {CS.work, CS.r_work}
      CS.work -- Go --> CS.r_work
      CS.r_work -- Go --> CS.Done
    let mmd = m.toMermaid()
    check:
      "state \"work\" as r_work_2 {" in mmd

  test "FsmCoverage records, merges, and reports missed transitions":
    let m = M.build(initial = Idle, final = {Done}):
      Idle -- {Start, Ok} --> Done
      Idle -- Fail --> Idle

    let c = CovCtx(state: Idle)

    var cov1 = FsmCoverage[S, T].init(m)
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

  test "nested regions declared inner-before-outer render as nested containers in Mermaid and DOT":
    let m = M.build(initial = Idle, final = {Done}):
      region inner = {Wait}
      region outer = {Wait, Retry}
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

  test "toMermaid escapes quotes in state and region labels and rejects empty raw model regions":
    let m = M.build(initial = Idle, final = {Done}):
      region active = {Wait}
      Idle -- Start --> Wait
      Wait -- Ok --> Done
    var model = toModel(m)
    model.states[ord(Wait)] = "Wait \"quoted\""
    model.regions[0].name = "act \"r\""
    let mmd = model.toMermaid()
    check:
      "act #quot;r#quot;" in mmd
      "Wait #quot;quoted#quot;" in mmd

    # Raw FsmModel with two empty regions must not cycle in regionForest.
    model.regions.add(FsmModelRegion(name: "e1"))
    model.regions.add(FsmModelRegion(name: "e2"))
    let mmdSafe = model.toMermaid()
    let dotSafe = model.toDot()
    check:
      "stateDiagram-v2" in mmdSafe
      "digraph" in dotSafe

  test "FsmCoverage validates shape, handles unhandled/default grow, and preserves rank and origin":
    let m1 = M.build(initial = Idle, final = {Done}):
      Idle -- {Start, Ok} --> Done
      Idle -- Fail --> Idle
    let m2 = M.build(initial = Idle, final = {Done}):
      Idle -- Fail --> Idle
      Idle -- {Start, Ok} --> Done

    let c = CovCtx(state: Idle)
    # Default-initialized table grows dynamically on record and merge, ignores unhandled.
    var rawCov: FsmCoverage[S, T]
    let unh = m1.step(c, c.state, Tick) # unhandled
    rawCov.record(unh)
    rawCov.record(m1.step(c, c.state, Fail)) # rank 1
    let misses = rawCov.missed(m1)
    check:
      misses.len == 1
      misses[0].rank == 0
      misses[0].triggers == {Start, Ok}
      misses[0].origin.line == m1.origin(Idle, 0).line
      "test_render.nim(" in $misses[0]

    # Initialized coverage rejects mismatched machine on merge and missed.
    let covA = FsmCoverage[S, T].init(m1)
    var covB = FsmCoverage[S, T].init(m2)
    expect AssertionDefect:
      covB.merge(covA)
    expect AssertionDefect:
      discard covA.missed(m2)

    # Merging an unshaped coverage table with out-of-range ranks into a shaped table is rejected (both directions).
    var bigCov: FsmCoverage[S, T]
    let m3 = M.build(initial = Idle, final = {Done}):
      Idle -- Start --> Idle
      Idle -- Ok --> Idle
      Idle -- Fail --> Done
    let c3 = CovCtx(state: Idle)
    bigCov.record(m3.step(c3, c3.state, Fail)) # rank 2, exceeds m1's 2 rows
    var shaped1 = FsmCoverage[S, T].init(m1)
    expect AssertionDefect:
      shaped1.merge(bigCov)
    var unshapedBig = bigCov
    expect AssertionDefect:
      unshapedBig.merge(shaped1)
    expect AssertionDefect:
      discard unshapedBig.missed(m1)

    # Shaped table rejects record() from a different machine (even with same rank) and detects effect-only diffs.
    let m1Fx = M.build(initial = Idle, final = {Done}):
      Idle -- {Start, Ok} / {Log} --> Done
      Idle -- Fail --> Idle
    let cFx = CovCtx(state: Idle)
    let firedFx = m1Fx.step(cFx, cFx.state, Start)
    expect AssertionDefect:
      shaped1.record(firedFx)
    expect AssertionDefect:
      discard shaped1.missed(m1Fx)

  test "toMermaid escapes expanded Mermaid reserved words (end, direction, fork, join, choice, default, href, root, stateDiagram)":
    let m = FsmMachine[ResS, ResT, FsmNoGuard, FsmNoEffect].build(initial = direction, final = {`end`}):
      region root = {fork}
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
      "r_root" in mmd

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

  test "unshaped FsmCoverage validates per-row hashes across record, merge, and missed":
    let mA = M.build(initial = Idle, final = {Done}):
      Idle -- Start / {Log} --> Done
      Idle -- Fail --> Idle
    let mB = M.build(initial = Idle, final = {Done}):
      Idle -- Start --> Done
      Idle -- Fail --> Idle
    let cA = CovCtx(state: Idle)
    let cB = CovCtx(state: Idle)
    var unshapedA: FsmCoverage[S, T]
    var unshapedB: FsmCoverage[S, T]
    let fA = mA.step(cA, cA.state, Start)
    let fB = mB.step(cB, cB.state, Start)
    unshapedA.record(fA)
    unshapedB.record(fB)

    # Recording a different machine's row at the same (state, rank) into unshaped fails!
    expect AssertionDefect:
      unshapedA.record(fB)
    # Merging two unshaped tables from different machines fails!
    expect AssertionDefect:
      unshapedA.merge(unshapedB)
    # Merging an unshaped table into a shaped table from a different machine fails (both directions)!
    var shapedB = FsmCoverage[S, T].init(mB)
    expect AssertionDefect:
      shapedB.merge(unshapedA)
    expect AssertionDefect:
      unshapedA.merge(shapedB)
    # Calling missed() on an unshaped table with a different machine fails!
    expect AssertionDefect:
      discard unshapedA.missed(mB)

    # Successful merge INTO an unshaped table from both unshaped and shaped tables!
    var dstUnshaped: FsmCoverage[S, T]
    let cA2 = CovCtx(state: Idle)
    var part1: FsmCoverage[S, T]
    part1.record(mA.step(cA2, cA2.state, Fail)) # rank 1
    dstUnshaped.merge(part1)
    check dstUnshaped.missed(mA).len == 1
    var shapedPart2 = initCoverage(mA)
    let cA3 = CovCtx(state: Idle)
    shapedPart2.record(mA.step(cA3, cA3.state, Start)) # rank 0
    dstUnshaped.merge(shapedPart2)
    check dstUnshaped.missed(mA).len == 0
    check dstUnshaped.summary(mA, "mA") == "mA=2/2"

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
