## Composition tests: `FsmCircuit`, `FsmWire`, `FsmProduct`, `FsmProductLayout`, `compose`,
## `traps`, `deadEnds`, start cascades, region wiring, negated guards, guard
## constraints, shadowed branch pruning, and all CompositionKinds.

import std/[sequtils, strutils, unittest]
import fefsm, fefsm/fsm_composition
import ./circuits

type
  CState = enum CIdle, CWait, CDone
  CTrig = enum CGo, CReply, CReset
  CFx = enum CAsk, CLog

  SState = enum SIdle, SBusy
  STrig = enum SReq, SDone
  SGuard = enum SOk, SAlt
  SFx = enum SAns, SRegIn, SRegOut

notation(CState, CTrig, FsmNoGuard, CFx)
notation(SState, STrig, SGuard, SFx)

type
  Client = FsmMachine[CState, CTrig, FsmNoGuard, CFx]
  Server = FsmMachine[SState, STrig, SGuard, SFx]

suite "Composition":
  test "basic client-server request/reply cascade produces clean product":
    let client = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo / {CAsk} --> CWait
      CWait -- CReply / {CLog} --> CDone

    let server = Server.build(initial = SIdle):
      SIdle -- SReq --> SBusy
      SBusy -- SDone / {SAns} --> SIdle

    var net = circuitOf(["c", "s"], [toModel(client), toModel(server)])
    net.wire(0, client, CAsk, 1, server, SReq)
    net.wire(1, server, SAns, 0, client, CReply)

    let p = compose(net)
    check:
      p.findings.len == 0
      p.traps().len == 0
      p.deadEnds().len == 0
      p.finals.len == 1
      "(CIdle, SIdle) -- c.CGo / {c.CAsk} --> (CWait, SBusy)" in $p
      "(CWait, SBusy) -- s.SDone / {c.CLog, s.SAns} --> (CDone, SIdle)" in $p

  test "negated guards and oneOf constraints avoid false Incompatible findings":
    let client = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo / {CAsk} --> CWait
      CWait -- CReply --> CDone

    # Server covers SReq completely with [SOk] and [!SOk] (no unguarded fallback).
    let serverNeg = Server.build(initial = SIdle):
      SIdle -- SReq[SOk] / {SAns} --> SIdle
      SIdle -- SReq[!SOk] / {SAns} --> SBusy
      SBusy -- SDone / {SAns} --> SIdle

    var net1 = circuitOf(["c", "s"], [toModel(client), toModel(serverNeg)])
    net1.wire(0, client, CAsk, 1, serverNeg, SReq)
    net1.wire(1, serverNeg, SAns, 0, client, CReply)
    let p1 = compose(net1)
    check:
      p1.findings.len == 0
      "s.SOk" in $p1
      "!s.SOk" in $p1

    # Server covers SReq completely via oneOf {SOk, SAlt}.
    let serverOneOf = Server.build(initial = SIdle):
      oneOf {SOk, SAlt}
      SIdle -- SReq[SOk] / {SAns} --> SIdle
      SIdle -- SReq[SAlt] / {SAns} --> SBusy
      SBusy -- SDone / {SAns} --> SIdle

    var net2 = circuitOf(["c", "s"], [toModel(client), toModel(serverOneOf)])
    net2.wire(0, client, CAsk, 1, serverOneOf, SReq)
    net2.wire(1, serverOneOf, SAns, 0, client, CReply)
    let p2 = compose(net2)
    check:
      p2.findings.len == 0
      p2.exclusives.len > 0
      p2.exhaustives.len > 0

  test "shadowed transition in unverified part is pruned cleanly without bogus findings":
    let client = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo / {CAsk} --> CWait
      CWait -- CReply --> CDone

    # Unverified server where row 1 is shadowed by row 0; row 1 emits no reply.
    let serverShadow = Server.build(initial = SIdle):
      SIdle -- SReq[SOk] / {SAns} --> SIdle
      SIdle -- SReq[SOk, SAlt] --> SBusy # shadowed dead branch!
      SIdle -- SReq / {SAns} --> SIdle

    var net = circuitOf(["c", "s"], [toModel(client), toModel(serverShadow)])
    net.wire(0, client, CAsk, 1, serverShadow, SReq)
    net.wire(1, serverShadow, SAns, 0, client, CReply)
    let p = compose(net)
    check:
      p.findings.len == 0
      # Dead state (CWait, SBusy) was never reached!
      "(CWait, SBusy)" notin p.stateNames

  test "region entry and exit effects trigger wires across parts":
    let client = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo / {CAsk} --> CWait
      CWait -- CReply --> CDone

    let server = Server.build(initial = SIdle):
      region working = {SBusy}
      working.entry / {SRegIn}
      SIdle -- SReq --> SBusy
      SBusy -- SDone --> SIdle

    var net = circuitOf(["c", "s"], [toModel(client), toModel(server)])
    net.wire(0, client, CAsk, 1, server, SReq)
    net.wire(1, server, SRegIn, 0, client, CReply)
    let p = compose(net)
    check:
      p.findings.len == 0
      "(CDone, SBusy)" in p.stateNames

  test "detects Livelock, Incompatible, TooManySteps, GuardedStart, traps, and deadEnds":
    # Livelock cycle
    let a = Client.build(initial = CIdle):
      CIdle -- CGo / {CAsk} --> CIdle
    let b = Server.build(initial = SIdle):
      SIdle -- SReq / {SAns} --> SIdle
    var live = circuitOf(["a", "b"], [toModel(a), toModel(b)])
    live.wire(0, a, CAsk, 1, b, SReq)
    live.wire(1, b, SAns, 0, a, CGo)
    live.open = true
    check FsmCompositionKind.Livelock in compose(live).findings.kinds

    # Incompatible wired trigger
    let sender = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo / {CAsk} --> CDone
    let silent = Server.build(initial = SIdle):
      SBusy -- SDone --> SIdle
    var incNet = circuitOf(["a", "b"], [toModel(sender), toModel(silent)])
    incNet.wire(0, sender, CAsk, 1, silent, SReq)
    check FsmCompositionKind.Incompatible in compose(incNet).findings.kinds

    # GuardedStart
    let startA = Client.build(initial = CIdle / {CAsk}, final = {CDone}):
      CIdle -- CGo --> CDone
    let guardedB = Server.build(initial = SIdle):
      SIdle -- SReq[SOk] --> SBusy
      SIdle -- SReq --> SIdle
    var gsNet = circuitOf(["a", "b"], [toModel(startA), toModel(guardedB)])
    gsNet.wire(0, startA, CAsk, 1, guardedB, SReq)
    check FsmCompositionKind.GuardedStart in compose(gsNet).findings.kinds

    # TooManySteps (occurrences = 1, part moves twice with guards in one cascade)
    let ping = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo / {CAsk} --> CWait
      CWait -- CReply / {CAsk} --> CDone
    let pong = Server.build(initial = SIdle):
      SIdle -- SReq[SOk] / {SAns} --> SBusy
      SIdle -- SReq / {SAns} --> SIdle
      SBusy -- SReq[SOk] --> SIdle
      SBusy -- SReq --> SBusy
    var tmsNet = circuitOf(["a", "b"], [toModel(ping), toModel(pong)], occurrences = 1)
    tmsNet.wire(0, ping, CAsk, 1, pong, SReq)
    tmsNet.wire(1, pong, SAns, 0, ping, CReply)
    check FsmCompositionKind.TooManySteps in compose(tmsNet).findings.kinds

    # Deadlock (trap and deadEnd): stuckC moves to CWait without emitting CAsk,
    # while quietS only responds to wired SReq.
    let stuckC = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo --> CWait
      CWait -- CReply --> CDone
    let quietS = Server.build(initial = SIdle):
      SIdle -- SReq / {SAns} --> SIdle
    var deadNet = circuitOf(["c", "s"], [toModel(stuckC), toModel(quietS)])
    deadNet.wire(0, stuckC, CAsk, 1, quietS, SReq)
    deadNet.wire(1, quietS, SAns, 0, stuckC, CReply)
    let dp = compose(deadNet)
    check:
      dp.traps().len > 0
      dp.deadEnds().len > 0

  test "start cascade advances parts before first external trigger":
    let startA = Client.build(initial = CIdle / {CAsk}, final = {CDone}):
      CIdle -- CGo --> CDone
    let startB = Server.build(initial = SIdle):
      SIdle -- SReq / {SAns} --> SBusy
      SBusy -- SDone --> SIdle
    var net = circuitOf(["a", "b"], [toModel(startA), toModel(startB)])
    net.wire(0, startA, CAsk, 1, startB, SReq)
    let p = compose(net)
    check:
      p.findings.len == 0
      p.stateNames[p.initial] == "(CIdle, SBusy)"
      p.startEffects.len == 2

  test "FsmProductLayout maps and splits trigger, guard, and effect ids":
    let l = layoutOf([3, 2], [2, 1], [4, 2], occurrences = 2)
    check:
      l.triggers == 5
      l.guards == 6
      l.effects == 6
      l.splitTrigger(l.triggerId(1, 1)) == (1, 1)
      l.splitGuard(l.guardId(0, 1, 2)) == (0, 1, 2)
      l.splitEffect(l.effectId(1, 0)) == (1, 0)

  test "unguarded step followed by one guarded step on the same part does not trigger TooManySteps":
    # Client triggers Server twice in one cascade: first SReq is unguarded,
    # second SReq (in SBusy) evaluates guard SOk. With occurrences = 1 this
    # evaluates guards only once and must succeed with zero findings!
    let ping = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo / {CAsk} --> CWait
      CWait -- CReply / {CAsk} --> CDone
    let pong = Server.build(initial = SIdle):
      SIdle -- SReq / {SAns} --> SBusy
      SBusy -- SReq[SOk] --> SIdle
      SBusy -- SReq --> SBusy
    var net = circuitOf(["a", "b"], [toModel(ping), toModel(pong)], occurrences = 1)
    net.wire(0, ping, CAsk, 1, pong, SReq)
    net.wire(1, pong, SAns, 0, ping, CReply)
    let p = compose(net)
    check:
      p.findings.len == 0
      "(CDone, SIdle)" in p.stateNames
      "(CDone, SBusy)" in p.stateNames

  test "unguarded row before shadowed guarded row does not consume a guard occurrence":
    let ping = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo / {CAsk} --> CWait
      CWait -- CReply / {CAsk} --> CDone
    let pong = Server.build(initial = SIdle):
      SIdle -- SReq / {SAns} --> SBusy # unguarded first row wins without evaluating guards
      SIdle -- SReq[SOk] --> SIdle     # shadowed guarded row
      SBusy -- SReq[SOk] --> SIdle     # 1st actual guard evaluation
      SBusy -- SReq --> SBusy
    var net = circuitOf(["a", "b"], [toModel(ping), toModel(pong)], occurrences = 1)
    net.wire(0, ping, CAsk, 1, pong, SReq)
    net.wire(1, pong, SAns, 0, ping, CReply)
    let p = compose(net)
    check:
      p.findings.len == 0
      "(CDone, SIdle)" in p.stateNames
      "(CDone, SBusy)" in p.stateNames

  test "contradictory [G, !G] row is skipped without false GuardedStart or TooManySteps":
    let startA = Client.build(initial = CIdle / {CAsk}, final = {CDone}):
      CIdle -- CGo --> CDone
    let serverB = Server.build(initial = SIdle):
      SIdle -- SReq[SOk, !SOk] --> SIdle
      SIdle -- SReq --> SBusy
      SBusy -- SReq --> SBusy
    var net = circuitOf(["a", "b"], [toModel(startA), toModel(serverB)], occurrences = 1)
    net.wire(0, startA, CAsk, 1, serverB, SReq)
    let p = compose(net)
    check:
      p.findings.len == 0
      p.stateNames[p.initial] == "(CIdle, SBusy)"

  test "constraint-impossible guarded row counts as a guard evaluation matching resolve":
    let ping = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo / {CAsk} --> CWait
      CWait -- CReply / {CAsk} --> CDone
    let pong = Server.build(initial = SIdle):
      exclusive {SOk, SAlt}
      SIdle -- SReq[SOk, SAlt] --> SIdle   # impossible under exclusive, still calls holds(SOk)!
      SIdle -- SReq / {SAns} --> SBusy
      SBusy -- SReq[SOk] --> SIdle         # 2nd guard evaluation in same cascade -> TooManySteps
      SBusy -- SReq --> SBusy
    var net = circuitOf(["a", "b"], [toModel(ping), toModel(pong)], occurrences = 1)
    net.wire(0, ping, CAsk, 1, pong, SReq)
    net.wire(1, pong, SAns, 0, ping, CReply)
    let p = compose(net)
    check FsmCompositionKind.TooManySteps in p.findings.mapIt(it.kind)

  test "shadowed guarded row after complete guard coverage does not trigger false TooManySteps":
    let ping = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo / {CAsk} --> CWait
      CWait -- CReply / {CAsk} --> CDone
    let pong = Server.build(initial = SIdle):
      SIdle -- SReq / {SAns} --> SBusy
      SBusy -- SReq[SOk] --> SIdle
      SBusy -- SReq[!SOk] --> SBusy
      SBusy -- SReq[SAlt] --> SIdle # unreachable after [SOk] + [!SOk]
    var net = circuitOf(["a", "b"], [toModel(ping), toModel(pong)], occurrences = 1)
    net.wire(0, ping, CAsk, 1, pong, SReq)
    net.wire(1, pong, SAns, 0, ping, CReply)
    let p = compose(net)
    check p.findings.len == 0

  test "part already in final state contributes no triggers and ignores wired triggers":
    let finishEarly = Client.build(initial = CDone, final = {CDone}):
      CDone -- CGo --> CIdle # invalid FinalExit transition in unverified part
    let server = Server.build(initial = SIdle, final = {SBusy}):
      SIdle -- SReq / {SAns} --> SBusy
    var net = circuitOf(["a", "b"], [toModel(finishEarly), toModel(server)])
    net.wire(1, server, SAns, 0, finishEarly, CGo)
    let p = compose(net)
    check:
      "(CIdle, SIdle)" notin p.stateNames
      "(CIdle, SBusy)" notin p.stateNames
      FsmCompositionKind.Incompatible in p.findings.mapIt(it.kind)

  test "duplicate or empty part names in FsmCircuit are rejected":
    let c = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo --> CDone
    expect AssertionDefect:
      discard compose(FsmCircuit(names: @["a", "a"], parts: @[toModel(c), toModel(c)]))
    expect AssertionDefect:
      discard compose(FsmCircuit(names: @[""], parts: @[toModel(c)]))

  test "cascade with excessive ignored wired triggers reports Livelock without call-depth crash":
    let looper = Client.build(initial = CIdle):
      CIdle -- CGo / {CAsk} --> CIdle
    let ignorer = Server.build(initial = SIdle):
      SIdle -- SReq --> SIdle
      triggers SIdle, {}
    var net = FsmCircuit(
      names: @["loop", "ig1", "ig2", "ig3", "ig4"],
      parts: @[toModel(looper), toModel(ignorer), toModel(ignorer), toModel(ignorer), toModel(ignorer)],
      open: true,
    )
    # Self-wire plus four ignored wires on every step -> depth grows 5x faster than counted steps.
    net.wires.add(FsmWire(fromPart: 0, effect: ord(CAsk), toPart: 0, trigger: ord(CGo)))
    for i in 1 .. 4:
      net.wires.add(FsmWire(fromPart: 0, effect: ord(CAsk), toPart: i, trigger: ord(SReq)))
    let p = compose(net)
    check:
      FsmCompositionKind.Livelock in p.findings.mapIt(it.kind)
      p.findings.anyIt(
        it.kind == FsmCompositionKind.Livelock and
          ("wired trigger deliveries" in $it or "form a cycle" in $it)
      )

  test "true growing-queue cascade hits bounded step limit without state repetition":
    # Every CGo emits CAsk which is wired to BOTH CGo and CReply on the same part,
    # so the FIFO queue grows by +1 every step and (partStates, queue) never repeats!
    let grower = Client.build(initial = CIdle):
      CIdle -- {CGo, CReply} / {CAsk} --> CIdle
    var net = FsmCircuit(
      names: @["grow"],
      parts: @[toModel(grower)],
      wires: @[
        FsmWire(fromPart: 0, effect: ord(CAsk), toPart: 0, trigger: ord(CGo)),
        FsmWire(fromPart: 0, effect: ord(CAsk), toPart: 0, trigger: ord(CReply)),
      ],
      open: true,
    )
    let p = compose(net)
    check:
      FsmCompositionKind.Livelock in p.findings.mapIt(it.kind)
      p.findings.anyIt(
        it.kind == FsmCompositionKind.Livelock and
          ("cascade exceeded " & $FsmMaxCascadeSteps & " steps") in $it
      )

  test "FsmCircuit rejects part names containing dots and duplicate wires":
    let c = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo / {CAsk} --> CDone
    let s = Server.build(initial = SIdle, final = {SBusy}):
      SIdle -- SReq --> SBusy
    expect AssertionDefect:
      discard compose(FsmCircuit(names: @["bad.name"], parts: @[toModel(c)]))
    expect AssertionDefect:
      let w = FsmWire(fromPart: 0, effect: ord(CAsk), toPart: 1, trigger: ord(SReq))
      discard compose(FsmCircuit(names: @["c", "s"], parts: @[toModel(c), toModel(s)], wires: @[w, w]))

  test "merged clears origin when merging rows with differing origins":
    var m = Client.init(initial = CIdle, final = {CDone})
    m.addAt(CIdle -- CGo --> CDone, FsmCodeOrigin(file: "a.nim", line: 10))
    m.addAt(CIdle -- CReply --> CDone, FsmCodeOrigin(file: "b.nim", line: 20))
    let p = compose(FsmCircuit(names: @["c"], parts: @[toModel(m)]))
    let model = toModel(p)
    check:
      model.transitions[model.initial].len == 1
      model.transitions[model.initial][0].origin.file == ""
      model.transitions[model.initial][0].origin.line == 0

  test "nested composition preserves expectFinal when inner closed product reaches zero final states":
    let innerPart = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo --> CIdle
      triggers CIdle, CGo
    let innerProd = compose(FsmCircuit(names: @["inner"], parts: @[toModel(innerPart)]))
    let innerModel = toModel(innerProd)
    check:
      innerProd.finals.len == 0
      innerModel.expectFinal

    let outerProd = compose(FsmCircuit(names: @["nested"], parts: @[innerModel]))
    let outerModel = toModel(outerProd)
    check:
      outerProd.finals.len == 0
      outerProd.traps().len == 1
      outerModel.expectFinal
      FsmFindingKind.Trap in verify(outerModel).mapIt(it.kind)

  test "ignored wired deliveries hit deliveryLimit cleanly without call-depth crash":
    # Growing self-queue + 16 ignored wires per step -> exceeds deliveryLimit before step limit!
    let grower = Client.build(initial = CIdle):
      CIdle -- {CGo, CReply} / {CAsk} --> CIdle
    let ignorer = Server.build(initial = SIdle):
      SIdle -- SReq --> SIdle
      triggers SIdle, {}
    var net = FsmCircuit(names: @["grow"], parts: @[toModel(grower)], open: true)
    net.wires.add(FsmWire(fromPart: 0, effect: ord(CAsk), toPart: 0, trigger: ord(CGo)))
    net.wires.add(FsmWire(fromPart: 0, effect: ord(CAsk), toPart: 0, trigger: ord(CReply)))
    for i in 1 .. 16:
      net.names.add("ig" & $i)
      net.parts.add(toModel(ignorer))
      net.wires.add(FsmWire(fromPart: 0, effect: ord(CAsk), toPart: i, trigger: ord(SReq)))
    let p = compose(net)
    check:
      FsmCompositionKind.Livelock in p.findings.mapIt(it.kind)
      p.findings.anyIt(
        it.kind == FsmCompositionKind.Livelock and "wired trigger deliveries" in $it
      )

  test "nested product-of-product keeps guard names unique across multiple occurrences":
    # Inner product with occurrences = 2 produces `s.SOk` and `s.SOk#2`.
    let gPart = Server.build(initial = SIdle, final = {SBusy}):
      SIdle -- SReq[SOk] / {SAns} --> SBusy
      SIdle -- SReq --> SIdle
      triggers SIdle, SReq
    let inner = compose(
      FsmCircuit(names: @["s"], parts: @[toModel(gPart)], occurrences: 2)
    )
    let outer = compose(
      FsmCircuit(names: @["n"], parts: @[toModel(inner)], occurrences: 2)
    )
    var uniqueNames: seq[string]
    for gn in outer.guardNames:
      check gn notin uniqueNames
      uniqueNames.add(gn)
    check uniqueNames.len == outer.guardNames.len

  test "deadEnds ignores ambient triggers and works on circuits without final parts while traps stays empty":
    # Circuit with NO final parts; state 1 accepts only ambient trigger `CReset`, no local triggers!
    let noFinal = Client.build(initial = CIdle, ambient = {CReset}):
      CIdle -- CGo --> CWait
      CIdle -- CReset --> CIdle
      CWait -- CReset --> CIdle
      triggers CIdle, CGo
      triggers CWait, {}
    let p = compose(FsmCircuit(names: @["c"], parts: @[toModel(noFinal)]))
    check:
      p.findings.len == 0
      p.finalParts.len == 0
      p.traps().len == 0
      p.deadEnds().len == 1
      p.stateNames[p.deadEnds()[0]] == "(CWait)"

  test "compose rejects occurrences exceeding FsmMaxCascadeSteps cleanly":
    let simple = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo --> CDone
      triggers CIdle, CGo
    expect AssertionDefect:
      discard compose(
        FsmCircuit(
          names: @["c"],
          parts: @[toModel(simple)],
          occurrences: FsmMaxCascadeSteps + 1,
        )
      )
    expect AssertionDefect:
      discard compose(
        FsmCircuit(names: @["c"], parts: @[toModel(simple)], occurrences: high(int))
      )

  test "nested compose preserves inner atomic part provenance across toModel":
    let partA = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo --> CDone
      triggers CIdle, CGo
    let partB = Server.build(initial = SIdle, final = {SBusy}):
      SIdle -- SReq[SOk] --> SBusy
      SIdle -- SReq[!SOk] --> SBusy
      triggers SIdle, SReq
    let flat = compose(FsmCircuit(names: @["a", "b"], parts: @[toModel(partA), toModel(partB)]))
    let nested = compose(FsmCircuit(names: @["outer"], parts: @[toModel(flat)]))
    let flatM = toModel(flat)
    let nestedM = toModel(nested)
    check:
      nestedM.triggerPart == flatM.triggerPart
      nestedM.guardPart == flatM.guardPart
      nestedM.transitions[0].len == flatM.transitions[0].len
      nestedM.transitions[0][0].partsStepped == flatM.transitions[0][0].partsStepped

  test "compose rejects parts with globally contradictory guard constraints":
    # Regression: compose previously only checked guard constraints during cascade step
    # expansion, so a part whose guard constraints were globally unsatisfiable could pass
    # unchecked when its guarded rows were not reached or silently prune all branches.
    let badPart = Server.build(initial = SIdle, final = {SBusy}):
      exhaustive {SOk}
      implies SOk, SAlt
      exclusive {SOk, SAlt}
      SIdle -- SReq --> SBusy
      triggers SIdle, SReq
    expect AssertionDefect:
      discard compose(FsmCircuit(names: @["bad"], parts: @[toModel(badPart)]))

  test "compose stops cleanly with TooManyStates finding when maxStates limit is reached":
    # Regression: compose previously explored the Cartesian product without any state-count
    # cap, risking OOM or hang on combinatorial circuits. Reaching `maxStates` (default
    # FsmMaxProductStates) must halt state growth with a TooManyStates finding, and
    # negative `maxStates` must fail fast with AssertionDefect.
    let counter = Client.build(initial = CIdle):
      CIdle -- CGo --> CWait
      CWait -- CGo --> CDone
      CDone -- CGo --> CIdle
      triggers CIdle, CGo
      triggers CWait, CGo
      triggers CDone, CGo
    # 3^2 = 9 reachable product states, capped at maxStates = 4.
    let net = FsmCircuit(
      names: @["a", "b"],
      parts: @[toModel(counter), toModel(counter)],
      maxStates: 4,
    )
    let p = compose(net)
    check:
      p.partStates.len == 4
      FsmCompositionKind.TooManyStates in p.findings.mapIt(it.kind)
      p.findings.anyIt(
        it.kind == FsmCompositionKind.TooManyStates and "exceeded 4 reachable states" in $it
      )
    # Negative maxStates is rejected cleanly.
    expect AssertionDefect:
      discard compose(
        FsmCircuit(names: @["a"], parts: @[toModel(counter)], maxStates: -1)
      )
