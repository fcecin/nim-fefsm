## Composition tests: `FsmCircuit`, `FsmWire`, `FsmProduct`, `FsmProductLayout`, `compose`,
## `traps`, `deadEnds`, start cascades, group wiring, negated guards, guard
## constraints, shadowed branch pruning, and all CompositionKinds.

import std/[sequtils, strutils, unittest]
import fefsm, fefsm/fsm_composition
import fefsm/private/layout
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
  test "a deep cascade does not copy its failed rows into each step (L29A-01)":
    const (gates, steps, guards) = (60, 440, 16)
    # One row for each pair of guards. It needs all guards but these two, so it can
    # fire when no earlier row did. The last row has no guard and sends `Out`.
    var gate = FsmModel(
      states: @["Idle"],
      triggers: @["In"],
      guards: (0 ..< guards).toSeq().mapIt("R" & $it),
      effects: @["Out"],
      initial: 0,
      transitions: @[newSeq[FsmModelTransition]()],
      entries: @[newSeq[int]()],
      exits: @[newSeq[int]()],
      stateTriggers: @[toBits([0])],
      ambient: @[FsmBits()],
      declared: toBits([0]),
    )
    for a in 0 ..< guards:
      for b in a + 1 ..< guards:
        gate.transitions[0].add(
          FsmModelTransition(
            triggers: toBits([0]),
            guards: (0 ..< guards).toSeq().filterIt(it != a and it != b),
            target: 0,
          )
        )
    gate.transitions[0].add(
      FsmModelTransition(triggers: toBits([0]), target: 0, effects: @[0])
    )

    var walk = FsmModel(
      states: (0 ..< steps).toSeq().mapIt("S" & $it),
      triggers: @["Next"],
      effects: @["Step"],
      initial: 0,
    )
    walk.transitions.setLen(steps)
    walk.entries.setLen(steps)
    walk.exits.setLen(steps)
    walk.stateTriggers.setLen(steps)
    walk.ambient.setLen(steps)
    for s in 0 ..< steps:
      walk.stateTriggers[s] = toBits([0])
      walk.declared.incl(s)
      walk.transitions[s].add(
        if s < steps - 1:
          FsmModelTransition(triggers: toBits([0]), target: s + 1, effects: @[0])
        else:
          FsmModelTransition(triggers: toBits([0]), target: s)
      )

    var net = initCircuit()
    for i in 0 ..< gates:
      net.addPart("g" & $i, gate)
      net.wires.add(FsmWire(fromPart: i, effect: 0, toPart: i + 1, trigger: 0))
    net.addPart("walk", walk)
    net.wires.add(FsmWire(fromPart: gates, effect: 0, toPart: gates, trigger: 0))
    check checkCircuit(net).len == 0

    let peak = getMaxMem()
    let p = compose(net)
    check:
      p.findings.len == 0
      p.partStates.len == 2
      getMaxMem() - peak < 100_000_000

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
      p.verify().ok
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

  test "group entry and exit effects trigger wires across parts":
    let client = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo / {CAsk} --> CWait
      CWait -- CReply --> CDone

    let server = Server.build(initial = SIdle):
      group working = {SBusy}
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
      FsmFindingKind.Trap in dp.verify().model.mapIt(it.kind)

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

  test "verify(product) catches DeadEnd ignoring ambient triggers on circuits without final parts":
    # Circuit with NO final parts; state 1 accepts only ambient trigger `CReset`, no local triggers!
    let noFinal = Client.build(initial = CIdle, ambient = {CReset}):
      CIdle -- CGo --> CWait
      CIdle -- CReset --> CIdle
      CWait -- CReset --> CIdle
      triggers CIdle, CGo
      triggers CWait, {}
    let p = compose(FsmCircuit(names: @["c"], parts: @[toModel(noFinal)]))
    let rep = p.verify()
    check:
      p.findings.len == 0
      p.finalParts.len == 0
      rep.model.mapIt(it.kind) == @[FsmFindingKind.DeadEnd]
      "(CWait)" in $rep.model[0]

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

  test "nested compose preserves laterGuards across toModel":
    let partA = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo --> CDone
      triggers CIdle, CGo
    let partB = Server.build(initial = SIdle, final = {SBusy}):
      SIdle -- SReq[SOk] --> SBusy
      SIdle -- SReq[!SOk] --> SBusy
      triggers SIdle, SReq
    let flat = compose(
      FsmCircuit(names: @["a", "b"], parts: @[toModel(partA), toModel(partB)], occurrences: 2)
    )
    let nested = compose(FsmCircuit(names: @["outer"], parts: @[toModel(flat)], occurrences: 1))
    let flatM = toModel(flat)
    let nestedM = toModel(nested)
    check:
      not flatM.laterGuards.isEmpty
      nestedM.laterGuards == flatM.laterGuards
      nestedM.transitions[0].len == flatM.transitions[0].len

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

  test "merging rows of one line keeps its origin when only the columns differ":
    var m = Client.init(initial = CIdle, final = {CDone})
    let place = FsmCodeOrigin(file: "a.nim", line: 10, path: "/src/a.nim", column: 3)
    m.addAt(CIdle -- CGo --> CDone, place)
    m.addAt(
      CIdle -- CReply --> CDone,
      FsmCodeOrigin(file: "a.nim", line: 10, path: "/src/a.nim", column: 40),
    )
    let model = toModel(compose(FsmCircuit(names: @["c"], parts: @[toModel(m)])))
    check:
      model.transitions[model.initial].len == 1
      model.transitions[model.initial][0].origin == place
      model.transitions[model.initial][0].origin.column == 3

  test "typed builders make the circuit that raw indices make":
    let client = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo / {CAsk} --> CWait
      CWait -- CReply --> CDone
    let server = Server.build(initial = SIdle):
      SIdle -- SReq / {SAns} --> SIdle

    var net = initCircuit()
    check:
      net == FsmCircuit(occurrences: 1, maxStates: FsmMaxProductStates)
      net.addPart("client", client) == 0
      net.addPart("server", toModel(server)) == 1
      net.partIndex("client") == 0
      net.partIndex("server") == 1
      net.partIndex("Server") == -1
      net.partIndex("") == -1
      net.wire("client", client, CAsk, "server", server, SReq) ==
        FsmWire(fromPart: 0, effect: ord(CAsk), toPart: 1, trigger: ord(SReq))
      net.wires.len == 0
    net.addWire("client", client, CAsk, "server", server, SReq)
    net.addWire("server", server, SAns, "client", client, CReply)

    let raw = FsmCircuit(
      names: @["client", "server"],
      parts: @[toModel(client), toModel(server)],
      wires: @[
        FsmWire(fromPart: 0, effect: ord(CAsk), toPart: 1, trigger: ord(SReq)),
        FsmWire(fromPart: 1, effect: ord(SAns), toPart: 0, trigger: ord(CReply)),
      ],
    )
    check:
      net.wires == raw.wires
      $compose(net) == $compose(raw)
      compose(net).verify().ok

    # The result of `addPart` can be left out, and a part can wire itself.
    var single = initCircuit(open = true, occurrences = 3, maxStates = 9)
    single.addPart("server", server)
    single.addWire("server", server, SAns, "server", server, SDone)
    check:
      single.open and single.occurrences == 3 and single.maxStates == 9
      single.wires == @[
        FsmWire(fromPart: 0, effect: ord(SAns), toPart: 0, trigger: ord(SDone))
      ]
    const atCompileTime = block:
      var built = initCircuit()
      built.addPart("server", Server.init(initial = SIdle))
      built.partIndex("server")
    check atCompileTime == 0

  test "a circuit draws its parts and wires without a product":
    let client = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo / {CAsk} --> CWait
      CWait -- CReply / {CLog} --> CDone
    let server = Server.build(initial = SIdle):
      SIdle -- SReq --> SBusy
      SBusy -- SDone / {SAns} --> SIdle
    var net = initCircuit()
    net.addPart("client", client)
    net.addPart("server", server)
    net.addWire("client", client, CAsk, "server", server, SReq)
    net.addWire("server", server, SAns, "client", client, CReply)
    check:
      net.toMermaid() == """
flowchart LR
  p0["client"]
  p1["server"]
  p0 -- "CAsk -> SReq" --> p1
  p1 -- "SAns -> CReply" --> p0"""
      net.toDot() == """
digraph "circuit" {
  rankdir=LR;
  node [shape=box, style=rounded];
  "client";
  "server";
  "client" -> "server" [label="CAsk -> SReq"];
  "server" -> "client" [label="SAns -> CReply"];
}"""
    const atCompileTime = block:
      var lone = initCircuit()
      lone.addPart("end", Server.init(initial = SIdle))
      lone.toMermaid()
    check atCompileTime == "flowchart LR\n  p0[\"end\"]"

  test "the diagrams of a circuit escape each name and refuse a wrong circuit":
    var part = toModel(Server.init(initial = SIdle))
    part.effects[0] = "a \"b\" <i>#1;&lt;"
    part.triggers[0] = "`c`\\d\ne"
    var net = circuitOf(["say \"hi\"", "<b>"], [part, part])
    net.wires.add(FsmWire(fromPart: 0, effect: 0, toPart: 1, trigger: 0))
    check:
      net.toMermaid() == """
flowchart LR
  p0["say #quot;hi#quot;"]
  p1["#lt;b>"]
  p0 -- "a #quot;b#quot; #lt;i>#35;1;#amp;lt; -> #96;c#96;\d<br>e" --> p1"""
      """
  "say \"hi\"" -> "<b>" [label="a \"b\" <i>#1;&lt; -> `c`\\d\ne"];
""" in net.toDot()
    net.wires.add(FsmWire(fromPart: 0, effect: 0, toPart: 2, trigger: 0))
    var refused = 0
    for draw in [
      proc() = discard net.toMermaid(),
      proc() = discard net.toDot(),
      proc() = discard initCircuit().toMermaid(),
    ]:
      try:
        draw()
      except AssertionDefect:
        inc refused
    check refused == 3

  test "a circuit diagram gives no text that Mermaid reads as a `direction` statement (L22A-01)":
    func readsDirection(text: string): bool =
      const word = "direction"
      let lower = text.toLowerAscii
      for at in 0 .. lower.len - word.len:
        if lower.continuesWith(word, at):
          let rest = lower[at + word.len .. ^1]
          let value = rest.strip(trailing = false)
          if value.len < rest.len:
            for way in ["lr", "rl", "tb", "bt", "td"]:
              if value.startsWith(way):
                return true
      false

    var light = toModel(Server.init(initial = SIdle))
    light.effects[0] = "set direction TB"
    light.triggers[0] = "direction TD"
    var net = circuitOf(["direction LR", "bidirectional"], [light, light])
    net.wires.add(FsmWire(fromPart: 0, effect: 0, toPart: 1, trigger: 0))
    let mmd = net.toMermaid()
    check:
      not readsDirection(mmd)
      "  p0[\"directio#110; LR\"]" in mmd
      "  p1[\"bidirectional\"]" in mmd
      "  p0 -- \"set directio#110; TB -> directio#110; TD\" --> p1" in mmd

  test "the effects of the product transitions count toward maxTransitions (L23A-01)":
    let clock = Client.build(initial = CIdle):
      CIdle -- CGo / {CAsk} --> CIdle
    let thermostat = Server.build(initial = SIdle):
      SIdle -- SReq[SOk] --> SBusy
      SIdle -- SReq[!SOk] --> SIdle
      SBusy -- SReq[SOk] --> SBusy
      SBusy -- SReq[!SOk] --> SIdle
    let choir = FsmModel(
      states: @["Idle"],
      triggers: @["Sing"],
      effects: (0 ..< 320).toSeq().mapIt("Note" & $it),
      initial: 0,
      transitions: @[
        @[FsmModelTransition(triggers: toBits([0]), target: 0, effects: (0 ..< 320).toSeq())]
      ],
      entries: @[newSeq[int]()],
      exits: @[newSeq[int]()],
      stateTriggers: @[toBits([0])],
      ambient: @[FsmBits()],
      declared: toBits([0]),
    )
    var net = initCircuit()
    net.addPart("clock", clock)
    net.addPart("choir", choir)
    net.wires.add(FsmWire(fromPart: 0, effect: ord(CAsk), toPart: 1, trigger: 0))
    for i in 1 .. 4:
      net.addPart("t" & $i, thermostat)
      net.addWire("clock", clock, CAsk, "t" & $i, thermostat, SReq)

    net.maxTransitions = 2_816
    check compose(net).findings.len == 0
    net.maxTransitions = 2_815
    check compose(net).findings.kinds == @[FsmCompositionKind.TooManyBranches]

  test "a typed wire refuses an unknown part and a machine of another part":
    let client = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo / {CAsk} --> CDone
    let server = Server.build(initial = SIdle):
      SIdle -- SReq --> SIdle
    var net = initCircuit()
    net.addPart("client", client)
    net.addPart("server", server)

    template problemOf(code: untyped): string =
      var message = ""
      try:
        code
      except AssertionDefect as problem:
        message = problem.msg
      message

    check:
      problemOf(net.addWire("clent", client, CAsk, "server", server, SReq)) ==
        "circuit has no part named `clent` (parts: client, server)"
      problemOf(net.addWire("client", client, CAsk, "sever", server, SReq)) ==
        "circuit has no part named `sever` (parts: client, server)"
      # The two names are swapped, so each machine is the one of the other part.
      problemOf(net.addWire("server", client, CAsk, "client", server, SReq)) ==
        "circuit part `server` has no effect `CAsk`; pass the machine that was added as `server`"
      problemOf(net.addWire("client", client, CAsk, "client", server, SReq)) ==
        "circuit part `client` has no trigger `SReq`; pass the machine that was added as `client`"
      net.wires.len == 0
      # The compiler refuses a value of another machine.
      not compiles(net.addWire("client", client, SAns, "server", server, SReq))
      not compiles(net.addWire("client", client, CAsk, "server", server, CGo))

  test "checkCircuit lists each error, and compose raises the first one":
    let server = toModel(Server.build(initial = SIdle) do:
      SIdle -- SReq --> SIdle)
    let good = FsmWire(fromPart: 0, effect: 0, toPart: 0, trigger: 0)
    var broken = server
    broken.initial = 7
    broken.implications = @[(0, 9)]
    var contradictory = server
    contradictory.exhaustives = @[toBits([0])]
    contradictory.exclusives = @[toBits([0, 1])]
    contradictory.implications = @[(0, 1)]

    proc raised(net: FsmCircuit): string =
      try:
        discard compose(net)
      except AssertionDefect as problem:
        result = problem.msg

    let valid = FsmCircuit(names: @["a"], parts: @[server], wires: @[good])
    check:
      checkCircuit(valid).len == 0
      raised(valid) == ""
      checkCircuit(FsmCircuit()) == @["circuit has no parts"]

    let bad = FsmCircuit(
      names: @["a", "a", "", "x.y", "e"],
      parts: @[server, broken, contradictory, server],
      occurrences: -1,
      maxStates: -2,
      wires: @[
        good,
        good,
        FsmWire(fromPart: 9, effect: 0, toPart: 0, trigger: 0),
        FsmWire(fromPart: 0, effect: 50, toPart: 1, trigger: 60),
        FsmWire(fromPart: 0, effect: 50, toPart: 1, trigger: 60),
      ],
    )
    let errors = checkCircuit(bad)
    check:
      errors == @[
        "circuit has 5 names but 4 parts",
        "FsmModel initial state 7 is out of range (0 ..< 2)",
        "FsmModel implication guard is out of range",
        "circuit part `` has contradictory guard constraints",
        "duplicate circuit part name `a`",
        "circuit part names must be non-empty",
        "circuit part name `x.y` must not contain `.`",
        "circuit occurrences must be >= 0",
        "circuit maxStates must be >= 0",
        "duplicate wire from a.SAns to a.SReq",
        "wire part index out of range (9 -> 0 for 4 parts)",
        "wire effect 50 out of range for part a",
        "wire trigger 60 out of range for part a",
        "wire effect 50 out of range for part a",
        "wire trigger 60 out of range for part a",
      ]
      raised(bad) == errors[0]

    # Too few names: the errors on the parts without a name still come out.
    check checkCircuit(
      FsmCircuit(
        parts: @[server, contradictory],
        occurrences: FsmMaxCascadeSteps + 1,
        wires: @[FsmWire(fromPart: 1, effect: -1, toPart: 0, trigger: 0)],
      )
    ) == @[
      "circuit has 0 names but 2 parts",
      "circuit part `#1` has contradictory guard constraints",
      "circuit occurrences (513) exceeds FsmMaxCascadeSteps (512)",
      "wire effect -1 out of range for part #1",
    ]

  test "checkCircuit reports a constraint search that is too large and does not raise":
    # Pigeonhole constraints: 9 pigeons in 8 holes have no solution, and the
    # solver finds that only after more than `FsmMaxSatNodes` nodes.
    const (pigeons, holes) = (9, 8)
    var part = toModel(Server.init(initial = SIdle))
    part.guards.setLen(0)
    for pigeon in 0 ..< pigeons:
      var anyHole: FsmBits
      for hole in 0 ..< holes:
        part.guards.add("P" & $pigeon & "H" & $hole)
        anyHole.incl(pigeon * holes + hole)
      part.exhaustives.add(anyHole)
    for hole in 0 ..< holes:
      var onePigeon: FsmBits
      for pigeon in 0 ..< pigeons:
        onePigeon.incl(pigeon * holes + hole)
      part.exclusives.add(onePigeon)
    let net = FsmCircuit(names: @["p"], parts: @[part])
    let errors = checkCircuit(net)
    check errors == @[
      "guard constraint solver exceeded FsmMaxSatNodes (65536) search nodes; simplify exhaustive guard constraints"
    ]
    var message = ""
    try:
      discard compose(net)
    except AssertionDefect as problem:
      message = problem.msg
    check message == errors[0]

  test "a circuit can be built and checked in a func":
    func pair(client: Client, server: Server): FsmCircuit =
      result = initCircuit()
      result.addPart("c", client)
      result.addPart("s", server)
      result.addWire("c", client, CAsk, "s", server, SReq)

    func problems(product: FsmProduct): int =
      let report = product.verify()
      report.composition.len + report.model.len

    let client = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo / {CAsk} --> CDone
    let server = Server.build(initial = SIdle):
      SIdle -- SReq --> SIdle
    let net = pair(client, server)
    check net.wires.len == 1 and compose(net).problems == 0

  test "finding texts of one compose share the FsmMaxReportHops budget (L4A-01)":
    const N = 2_000
    var ring = FsmModel(
      states: (0 ..< N).toSeq().mapIt("S" & $it), triggers: @["Next", "Poke"], initial: 0
    )
    ring.transitions.setLen(N)
    ring.entries.setLen(N)
    ring.exits.setLen(N)
    ring.stateTriggers.setLen(N)
    ring.ambient.setLen(N)
    var trig0: FsmBits
    trig0.incl(0)
    for s in 0 ..< N:
      ring.stateTriggers[s] = trig0
      ring.declared.incl(s)
      ring.transitions[s].add(
        FsmModelTransition(triggers: trig0, target: (s + 1) mod N)
      )
    let src = Client.build(initial = CIdle):
      CIdle -- CGo / {CAsk} --> CIdle
    let p = compose(
      FsmCircuit(
        names: @["ring", "src"],
        parts: @[ring, toModel(src)],
        wires: @[FsmWire(fromPart: 1, effect: ord(CAsk), toPart: 0, trigger: 1)],
      )
    )
    var steps, omitted = 0
    for finding in p.findings:
      let path = finding.text.split(". Path: ")[^1]
      steps += path.count(" --> ")
      if path == "omitted; report hop budget reached":
        inc omitted
    check:
      p.findings.len == N
      p.findings.allIt(it.kind == FsmCompositionKind.Incompatible)
      p.findings[1].text.endsWith(". Path: (S0, CIdle) -- ring.Next --> (S1, CIdle)")
      steps <= FsmMaxReportHops
      omitted > 0

  test "compose stops with TooManyBranches when the product exceeds maxTransitions (L5A-01)":
    let clock = Client.build(initial = CIdle):
      CIdle -- CGo / {CAsk} --> CIdle
    let thermostat = Server.build(initial = SIdle):
      SIdle -- SReq[SOk] --> SBusy
      SIdle -- SReq[!SOk] --> SIdle
      SBusy -- SReq[SOk] --> SBusy
      SBusy -- SReq[!SOk] --> SIdle
    var net = initCircuit()
    net.addPart("clock", clock)
    for i in 1 .. 4:
      net.addPart("t" & $i, thermostat)
      net.addWire("clock", clock, CAsk, "t" & $i, thermostat, SReq)

    let whole = compose(net)
    var rows = 0
    for list in toModel(whole).transitions:
      rows += list.len
    check:
      whole.verify().ok
      whole.partStates.len == 16
      rows == 256

    net.maxTransitions = 256
    check compose(net).findings.len == 0
    net.maxTransitions = 255
    let cut = compose(net)
    check:
      cut.findings.mapIt(it.kind) == @[FsmCompositionKind.TooManyBranches]
      "exceeded 255 transitions" in $cut.findings[0]
      not cut.verify().ok
    net.maxTransitions = -1
    expect AssertionDefect:
      discard compose(net)

  test "a public import cannot forge FsmVerifiedCircuit via module symbol `circuit` (L6A-01)":
    check:
      not compiles(makeVerifiedCircuit(initCircuit()))
      not compiles(circuit.makeVerifiedCircuit(initCircuit()))
      not isVerified(FsmVerifiedCircuit())
      compiles(circuitOf(FsmVerifiedCircuit()))
      declared(checkCircuit) and declared(validateCircuit) and declared(partIndex)
      declared(FsmMaxProductStates) and declared(FsmMaxProductTransitions)

  test "compose counts branches that give no transition toward maxTransitions (L7A-01)":
    let clock = Client.build(initial = CIdle):
      CIdle -- CGo / {CAsk} --> CIdle
    let thermostat = Server.build(initial = SIdle):
      SIdle -- SReq[SOk] --> SBusy
      SIdle -- SReq[!SOk] --> SIdle
      SBusy -- SReq[SOk] --> SBusy
      SBusy -- SReq[!SOk] --> SIdle
    let switched = Server.build(initial = SIdle):
      SIdle -- SReq[SOk] --> SBusy
      SIdle -- SReq[!SOk] --> SIdle
      SBusy -- SReq[SOk] --> SBusy
      SBusy -- SReq[!SOk] --> SIdle
      SIdle -- SDone --> SBusy
      SBusy -- SDone --> SIdle
    let looper = Server.build(initial = SIdle):
      SIdle -- SReq / {SAns} --> SIdle

    var looped = initCircuit()
    looped.addPart("clock", clock)
    for i in 1 .. 4:
      looped.addPart("t" & $i, switched)
      looped.addWire("clock", clock, CAsk, "t" & $i, switched, SReq)
    looped.addPart("loop", looper)
    looped.addWire("clock", clock, CAsk, "loop", looper, SReq)
    looped.addWire("loop", looper, SAns, "loop", looper, SReq)

    looped.maxTransitions = 320
    let whole = compose(looped)
    check:
      whole.reached.len == 16
      whole.findings.len == 16
      whole.findings.allIt(it.kind == FsmCompositionKind.Livelock)

    looped.maxTransitions = 100
    let cut = compose(looped)
    check:
      cut.reached.len == 6
      cut.findings[^1].kind == FsmCompositionKind.TooManyBranches
      "exceeded 100 transitions" in $cut.findings[^1]

    var capped = initCircuit(maxStates = 2)
    capped.addPart("clock", clock)
    for i in 1 .. 4:
      capped.addPart("t" & $i, thermostat)
      capped.addWire("clock", clock, CAsk, "t" & $i, thermostat, SReq)
    capped.maxTransitions = 16
    check compose(capped).findings.mapIt(it.kind) == @[
      FsmCompositionKind.TooManyStates, FsmCompositionKind.TooManyBranches
    ]

  test "verify(product) reports TooManyGuards instead of raising on 18-guard cascade":
    # Each part has 9 guards on its trigger, which `verify` takes. One cascade
    # of the two evaluates 18.
    type
      WideState = enum WideIdle
      WideTrigger = enum WideGo
      WideGuard = enum W1, W2, W3, W4, W5, W6, W7, W8, W9
      WideEffect = enum WideNext
      Wide = FsmMachine[WideState, WideTrigger, WideGuard, WideEffect]
    var wide = Wide.init(initial = WideIdle)
    for guard in WideGuard:
      wide.add(FsmTransition[WideState, WideTrigger, WideGuard, WideEffect](
        source: WideIdle, triggers: {WideGo}, guards: {guard}, target: WideIdle,
        effects: {WideNext}, internal: true))
    wide.add(FsmTransition[WideState, WideTrigger, WideGuard, WideEffect](
      source: WideIdle, triggers: {WideGo}, target: WideIdle, effects: {WideNext},
      internal: true))
    check wide.verify().len == 0
    var net = initCircuit()
    net.addPart("a", wide)
    net.addPart("b", wide)
    net.addWire("a", wide, WideNext, "b", wide, WideGo)
    let product = compose(net)
    let rep = product.verify()
    check:
      product.findings.len == 0
      not rep.ok
      rep.model.mapIt(it.kind) == @[FsmFindingKind.TooManyGuards]
      "exceeds 16 distinct guards on trigger a.WideGo" in $rep.model[0]

  test "compose reports TooManyGuards on a 17-guard part instead of raising (A02-05)":
    type
      ManyState = enum ManyIdle
      ManyTrigger = enum ManyGo
      ManyGuard = enum
        N0, N1, N2, N3, N4, N5, N6, N7, N8, N9, N10, N11, N12, N13, N14, N15, N16
      Many = FsmMachine[ManyState, ManyTrigger, ManyGuard, FsmNoEffect]
    var many = Many.init(initial = ManyIdle)
    for guard in ManyGuard:
      many.add(FsmTransition[ManyState, ManyTrigger, ManyGuard, FsmNoEffect](
        source: ManyIdle, triggers: {ManyGo}, guards: {guard}, target: ManyIdle))
    many.add(FsmTransition[ManyState, ManyTrigger, ManyGuard, FsmNoEffect](
      source: ManyIdle, triggers: {ManyGo}, target: ManyIdle))
    var net = initCircuit()
    net.addPart("many", many)
    check checkCircuit(net).len == 0
    let p = compose(net)
    check FsmCompositionKind.TooManyGuards in p.findings.mapIt(it.kind)
    check not p.verify().ok

  test "compose caps guard-branch explosion at 65,536 outcomes with TooManyBranches (P03-06)":
    let bcast = Client.build(initial = CIdle):
      CIdle -- CGo / {CAsk} --> CIdle
    let worker = Server.build(initial = SIdle):
      SIdle -- SReq[SOk] / {SAns} --> SIdle
      SIdle -- SReq[!SOk] --> SIdle

    # 10 workers = 1,024 branches -> clean
    var small = initCircuit()
    small.addPart("b", bcast)
    for i in 1 .. 10:
      small.addPart("w" & $i, worker)
      small.addWire("b", bcast, CAsk, "w" & $i, worker, SReq)
    let pSmall = compose(small)
    check pSmall.findings.len == 0

    # 17 workers = 131,072 branches on at most 1 product state -> TooManyBranches!
    var big = initCircuit()
    big.addPart("b", bcast)
    for i in 1 .. 17:
      big.addPart("w" & $i, worker)
      big.addWire("b", bcast, CAsk, "w" & $i, worker, SReq)
    let pBig = compose(big)
    check:
      FsmCompositionKind.TooManyBranches in pBig.findings.mapIt(it.kind)
      not pBig.verify().ok

  test "compose reports TooManyGuards when no row follows the 17th guard (R01-01)":
    type
      LastState = enum LastIdle
      LastTrigger = enum LastGo
      LastGuard = enum
        L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14, L15, L16
      Last = FsmMachine[LastState, LastTrigger, LastGuard, FsmNoEffect]
      LastArrow = FsmTransition[LastState, LastTrigger, LastGuard, FsmNoEffect]

    var rows = Last.init(initial = LastIdle)
    for guard in LastGuard:
      rows.add(LastArrow(source: LastIdle, triggers: {LastGo}, guards: {guard}, target: LastIdle))

    var one = Last.init(initial = LastIdle)
    one.add(LastArrow(source: LastIdle, triggers: {LastGo}, guards: {L0 .. L16}, target: LastIdle))

    for part in [rows, one]:
      var net = initCircuit()
      net.addPart("p", part)
      check checkCircuit(net).len == 0
      let p = compose(net)
      check FsmCompositionKind.TooManyGuards in p.findings.mapIt(it.kind)
      check not p.verify().ok

  test "compose caps branches ending in findings, not only outcomes (R01-02)":
    let bcast = Client.build(initial = CIdle):
      CIdle -- CGo / {CAsk} --> CIdle
    let worker = Server.build(initial = SIdle):
      SIdle -- SReq[SOk] --> SIdle
      SIdle -- SReq[!SOk] --> SIdle
    let looper = Server.build(initial = SIdle):
      SIdle -- SReq / {SAns} --> SIdle

    var net = initCircuit()
    net.addPart("b", bcast)
    for i in 1 .. 17:
      net.addPart("w" & $i, worker)
      net.addWire("b", bcast, CAsk, "w" & $i, worker, SReq)
    net.addPart("loop", looper)
    net.addWire("b", bcast, CAsk, "loop", looper, SReq)
    net.addWire("loop", looper, SAns, "loop", looper, SReq)

    let p = compose(net)
    check:
      FsmCompositionKind.TooManyBranches in p.findings.mapIt(it.kind)
      FsmCompositionKind.Livelock in p.findings.mapIt(it.kind)
      p.findings.len <= 65_538

  test "compose caps the Incompatible findings of one cascade (L8A-01)":
    let bcast = Client.build(initial = CIdle):
      CIdle -- CGo / {CAsk} --> CIdle
    let worker = Server.build(initial = SIdle):
      SIdle -- SReq[SOk] --> SIdle
      SIdle -- SReq[!SOk] --> SIdle
    let quiet = Server.build(initial = SIdle):
      SIdle -- SDone --> SIdle

    proc fanOut(workers, quiets: int): FsmCircuit =
      result = initCircuit()
      result.addPart("b", bcast)
      for i in 1 .. workers:
        result.addPart("w" & $i, worker)
        result.addWire("b", bcast, CAsk, "w" & $i, worker, SReq)
      for i in 1 .. quiets:
        result.addPart("q" & $i, quiet)
        result.addWire("b", bcast, CAsk, "q" & $i, quiet, SReq)

    var small = fanOut(4, 10)
    let whole = compose(small)
    check:
      whole.findings.len == 160
      whole.findings.allIt(it.kind == FsmCompositionKind.Incompatible)

    small.maxTransitions = 100
    check FsmCompositionKind.TooManyBranches in compose(small).findings.mapIt(it.kind)

    let big = compose(fanOut(12, 20))
    check:
      FsmCompositionKind.TooManyBranches in big.findings.mapIt(it.kind)
      big.findings.len <= 65_538
      # The same 12 guards with no ignored deliveries stay well under the bound (L11A-02).
      compose(fanOut(12, 0)).findings.len == 0

  test "the cascade steps in finding texts share the FsmMaxReportHops budget (L12A-01)":
    const N = 480
    var walk = FsmModel(
      states: (0 .. N).toSeq().mapIt("S" & $it),
      triggers: @["Go", "Next"],
      effects: @["Step", "Fan"],
      initial: 0,
    )
    walk.transitions.setLen(N + 1)
    walk.entries.setLen(N + 1)
    walk.exits.setLen(N + 1)
    walk.stateTriggers.setLen(N + 1)
    walk.ambient.setLen(N + 1)
    for s in 0 ..< N:
      let trigger = toBits([(if s == 0: 0 else: 1)])
      walk.stateTriggers[s] = trigger
      walk.declared.incl(s)
      walk.transitions[s].add(
        FsmModelTransition(
          triggers: trigger, target: s + 1, effects: @[(if s == N - 1: 1 else: 0)]
        )
      )
    let worker = Server.build(initial = SIdle):
      SIdle -- SReq[SOk] --> SIdle
      SIdle -- SReq[!SOk] --> SIdle
    let quiet = Server.build(initial = SIdle):
      SIdle -- SDone --> SIdle

    var net = initCircuit()
    net.addPart("walk", walk)
    net.wires.add(FsmWire(fromPart: 0, effect: 0, toPart: 0, trigger: 1))
    for i in 1 .. 12:
      net.addPart("w" & $i, worker)
      net.wires.add(FsmWire(fromPart: 0, effect: 1, toPart: i, trigger: ord(SReq)))
    net.addPart("quiet", quiet)
    net.wires.add(FsmWire(fromPart: 0, effect: 1, toPart: 13, trigger: ord(SReq)))

    let p = compose(net)
    var steps, omitted = 0
    for finding in p.findings:
      let trail = finding.text.split(" Steps: ")[^1].split(". Path: ")[0]
      if trail == "omitted; report hop budget reached":
        inc omitted
      else:
        steps += trail.count("; ") + 1
    check:
      p.findings.len == 4_096
      p.findings.allIt(it.kind == FsmCompositionKind.Incompatible)
      "walk: S0 -- Go --> S1; walk: S1 -- Next --> S2" in p.findings[0].text
      steps <= FsmMaxReportHops
      omitted > 0

  test "the guard facts of one cascade count toward TooManyBranches (L13A-01)":
    const (steps, checks) = (300, 8)
    var walk = FsmModel(
      states: (0 .. steps).toSeq().mapIt("S" & $it),
      triggers: @["Go", "Next"],
      guards: (0 ..< checks).toSeq().mapIt("R" & $it),
      effects: @["Step", "Fan"],
      initial: 0,
    )
    walk.transitions.setLen(steps + 1)
    walk.entries.setLen(steps + 1)
    walk.exits.setLen(steps + 1)
    walk.stateTriggers.setLen(steps + 1)
    walk.ambient.setLen(steps + 1)
    for s in 0 ..< steps:
      let trigger = toBits([(if s == 0: 0 else: 1)])
      walk.stateTriggers[s] = trigger
      walk.declared.incl(s)
      for guard in 0 ..< checks:
        walk.transitions[s].add(
          FsmModelTransition(triggers: trigger, guards: @[guard], target: 0)
        )
      walk.transitions[s].add(
        FsmModelTransition(
          triggers: trigger, target: s + 1, effects: @[(if s == steps - 1: 1 else: 0)]
        )
      )
    let worker = Server.build(initial = SIdle):
      SIdle -- SReq[SOk] --> SIdle
      SIdle -- SReq[!SOk] --> SIdle
    let quiet = Server.build(initial = SIdle):
      SIdle -- SDone --> SIdle

    var net = initCircuit(occurrences = steps)
    net.addPart("walk", walk)
    net.wires.add(FsmWire(fromPart: 0, effect: 0, toPart: 0, trigger: 1))
    for i in 1 .. 10:
      net.addPart("w" & $i, worker)
      net.wires.add(FsmWire(fromPart: 0, effect: 1, toPart: i, trigger: ord(SReq)))
    net.addPart("quiet", quiet)
    net.wires.add(FsmWire(fromPart: 0, effect: 1, toPart: 11, trigger: ord(SReq)))
    check checkCircuit(net).len == 0

    let p = compose(net)
    var facts = 0
    for finding in p.findings:
      facts += finding.guards.len + finding.negated.len
      for fail in finding.fails:
        facts += fail.guards.len + fail.negated.len
    check:
      FsmCompositionKind.TooManyBranches in p.findings.mapIt(it.kind)
      p.findings.anyIt("exceeded 2097152 guard facts" in it.text)
      facts < 2_100_000

  test "a path with long labels takes more of the hop budget (L13A-01)":
    const (gates, chainLen) = (16, 300)
    let gate = FsmModel(
      states: @["Idle"],
      triggers: @["In"],
      guards: (0 ..< 16).toSeq().mapIt("R" & $it),
      effects: @["Out"],
      initial: 0,
      transitions: @[
        @[
          FsmModelTransition(
            triggers: toBits([0]), negated: (0 ..< 16).toSeq(), target: 0, effects: @[0]
          ),
          FsmModelTransition(triggers: toBits([0]), target: 0),
        ]
      ],
      entries: @[newSeq[int]()],
      exits: @[newSeq[int]()],
      stateTriggers: @[toBits([0])],
      ambient: @[FsmBits()],
      declared: toBits([0]),
    )
    var chain = FsmModel(
      states: (0 ..< chainLen).toSeq().mapIt("S" & $it),
      triggers: @["Next", "Poke"],
      initial: 0,
    )
    chain.transitions.setLen(chainLen)
    chain.entries.setLen(chainLen)
    chain.exits.setLen(chainLen)
    chain.stateTriggers.setLen(chainLen)
    chain.ambient.setLen(chainLen)
    for s in 0 ..< chainLen - 1:
      chain.stateTriggers[s] = toBits([0])
      chain.declared.incl(s)
      chain.transitions[s].add(FsmModelTransition(triggers: toBits([0]), target: s + 1))

    var net = initCircuit()
    for i in 1 .. gates:
      net.addPart("g" & $i, gate)
      net.wires.add(FsmWire(fromPart: i - 1, effect: 0, toPart: i, trigger: 0))
    net.addPart("chain", chain)
    net.wires.add(FsmWire(fromPart: gates - 1, effect: 0, toPart: gates, trigger: 1))

    let p = compose(net)
    check:
      p.findings.len == chainLen
      p.findings.allIt(it.kind == FsmCompositionKind.Incompatible)
      p.findings[1].text.endsWith(" --> (" & "Idle, ".repeat(gates) & "S1)")
      p.findings.anyIt(it.text.endsWith(". Path: omitted; report hop budget reached"))

  test "a path with long state names takes more of the hop budget (L14A-01)":
    const (chainLen, idlers) = (700, 32)
    var ring = FsmModel(
      states: (0 ..< chainLen).toSeq().mapIt("S" & $it),
      triggers: @["Next", "Poke"],
      initial: 0,
    )
    ring.transitions.setLen(chainLen)
    ring.entries.setLen(chainLen)
    ring.exits.setLen(chainLen)
    ring.stateTriggers.setLen(chainLen)
    ring.ambient.setLen(chainLen)
    for s in 0 ..< chainLen:
      ring.stateTriggers[s] = toBits([0])
      ring.declared.incl(s)
      ring.transitions[s].add(
        FsmModelTransition(triggers: toBits([0]), target: (s + 1) mod chainLen)
      )
    let src = Client.build(initial = CIdle):
      CIdle -- CGo / {CAsk} --> CIdle
    let idle = FsmModel(
      states: @["Listening"],
      triggers: @["Ping"],
      initial: 0,
      transitions: @[newSeq[FsmModelTransition]()],
      entries: @[newSeq[int]()],
      exits: @[newSeq[int]()],
      stateTriggers: @[FsmBits()],
      ambient: @[FsmBits()],
    )

    var net = initCircuit()
    net.addPart("ring", ring)
    net.addPart("src", src)
    net.wires.add(FsmWire(fromPart: 1, effect: ord(CAsk), toPart: 0, trigger: 1))
    for i in 1 .. idlers:
      net.addPart("idle" & $i, idle)

    let p = compose(net)
    check:
      p.findings.len == chainLen
      p.findings.allIt(it.kind == FsmCompositionKind.Incompatible)
      p.findings[1].text.endsWith(
        " -- ring.Next --> (S1, CIdle" & ", Listening".repeat(idlers) & ")"
      )
      p.findings[^1].text.endsWith(". Path: omitted; report hop budget reached")

  test "verify(product) reports what verify of the product model cannot see":
    let client = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo / {CAsk} --> CDone
    let server = Server.build(initial = SIdle):
      SIdle -- SDone --> SIdle
    var net = initCircuit()
    net.addPart("c", client)
    net.addPart("s", server)
    let quiet = compose(net).verify()
    check:
      quiet.ok
      $quiet == ""

    # Nothing in the server takes `SReq`. The model of the product is clean.
    net.addWire("c", client, CAsk, "s", server, SReq)
    let product = compose(net)
    let report = product.verify()
    check:
      verify(toModel(product)).len == 0
      not report.ok
      report.composition.kinds == @[FsmCompositionKind.Incompatible]
      report.model.len == 0
      ($report).splitLines() == @[
        product.findings[0].text,
        "note: model analysis ran on a product with composition findings, so a halted cascade is not in the model.",
      ]

    # A product with both kinds of findings: the composition comes first.
    let stuck = Client.build(initial = CIdle, final = {CDone}):
      CIdle -- CGo / {CAsk} --> CWait
      CWait -- CGo --> CWait
    var both = initCircuit()
    both.addPart("c", stuck)
    both.addPart("s", server)
    both.addWire("c", stuck, CAsk, "s", server, SReq)
    let bothReport = compose(both).verify()
    let lines = ($bothReport).splitLines()
    check:
      not bothReport.ok
      bothReport.model.anyIt(it.kind == FsmFindingKind.Trap)
      lines.len == bothReport.composition.len + 1 + bothReport.model.len
      lines[0].startsWith("incompatible: ")
      lines[bothReport.composition.len].startsWith("note: ")
      lines[^1] == bothReport.model[^1].text

    # With findings on the model only, there is no note.
    var alone = initCircuit()
    alone.addPart("c", stuck)
    let aloneReport = compose(alone).verify()
    check:
      not aloneReport.ok
      aloneReport.composition.len == 0
      $aloneReport == $aloneReport.model

  test "the failed rows and guard/header names that findings keep count toward maxTransitions (L25A-01)":
    const turns = 8

    proc router(guards: seq[string]): FsmModel =
      ## One row for each guard, and then a row with no guard that sends `Out`.
      result = FsmModel(
        states: @["Idle"],
        triggers: @["In"],
        guards: guards,
        effects: @["Out"],
        initial: 0,
        transitions: @[newSeq[FsmModelTransition]()],
        entries: @[newSeq[int]()],
        exits: @[newSeq[int]()],
        stateTriggers: @[toBits([0])],
        ambient: @[FsmBits()],
        declared: toBits([0]),
      )
      for g in 0 ..< guards.len:
        result.transitions[0].add(
          FsmModelTransition(triggers: toBits([0]), guards: @[g], target: 0)
        )
      result.transitions[0].add(
        FsmModelTransition(triggers: toBits([0]), target: 0, effects: @[0])
      )

    let worker = Server.build(initial = SIdle):
      SIdle -- SReq[SOk] --> SIdle
      SIdle -- SReq[!SOk] --> SIdle
    # No state of the ring takes `Poke`.
    var ring = FsmModel(
      states: (0 ..< turns).toSeq().mapIt("S" & $it), triggers: @["Tick", "Poke"], initial: 0
    )
    ring.transitions.setLen(turns)
    ring.entries.setLen(turns)
    ring.exits.setLen(turns)
    ring.stateTriggers.setLen(turns)
    ring.ambient.setLen(turns)
    for s in 0 ..< turns:
      ring.stateTriggers[s] = toBits([0])
      ring.declared.incl(s)
      ring.transitions[s].add(
        FsmModelTransition(triggers: toBits([0]), target: (s + 1) mod turns)
      )

    proc netOf(guards: seq[string], maxTransitions: int): FsmCircuit =
      result = initCircuit()
      for i in 0 .. 3:
        result.addPart("r" & $i, router(guards))
      for i in 1 .. 6:
        result.addPart("w" & $i, worker)
      result.addPart("ring", ring)
      for i in 0 .. 2:
        result.wires.add(FsmWire(fromPart: i, effect: 0, toPart: i + 1, trigger: 0))
      for part in 4 .. 10:
        let trigger = if part == 10: 1 else: ord(SReq)
        result.wires.add(FsmWire(fromPart: 3, effect: 0, toPart: part, trigger: trigger))
      result.maxTransitions = maxTransitions

    let short = (0 ..< 16).toSeq().mapIt("R" & $it)
    let long = short.mapIt(it & "x".repeat(640))
    let whole = compose(netOf(short, 12_000))
    check:
      whole.findings.len == turns * 64
      whole.findings.allIt(it.kind == FsmCompositionKind.Incompatible)
      compose(netOf(short, 2_000)).findings[^1].kind == FsmCompositionKind.TooManyBranches
      compose(netOf(long, 12_000)).findings[^1].kind == FsmCompositionKind.TooManyBranches

  test "a conflict in one part is not searched again for each choice in another part (L32A-01)":
    type
      RoomState = enum RoomIdle
      RoomTrigger = enum RoomTick
      RoomGuard = enum HeatLow, HeatHigh, HeatOff, FanSlow, FanFast, FanOff
      Room = FsmMachine[RoomState, RoomTrigger, RoomGuard, FsmNoEffect]
      RoomArrow = FsmTransition[RoomState, RoomTrigger, RoomGuard, FsmNoEffect]

    # The heater and the fan never run together, so one of them is always off.
    var room = Room.init(initial = RoomIdle)
    room.addOneOf({HeatLow, HeatHigh, HeatOff})
    room.addOneOf({FanSlow, FanFast, FanOff})
    for heat in [HeatLow, HeatHigh]:
      for fan in [FanSlow, FanFast]:
        room.addExclusive({heat, fan})
    for guard in [HeatOff, FanOff]:
      room.add(
        RoomArrow(source: RoomIdle, triggers: {RoomTick}, guards: {guard}, target: RoomIdle)
      )
    check room.verify().len == 0

    # One event for eight rooms gives 16 guards on one trigger, which `verify` takes.
    let clock = Client.build(initial = CIdle):
      CIdle -- CGo / {CAsk} --> CIdle
    var net = initCircuit()
    net.addPart("clock", clock)
    for i in 1 .. 8:
      net.addPart("room" & $i, room)
      net.addWire("clock", clock, CAsk, "room" & $i, room, RoomTick)
    let report = compose(net).verify()
    check:
      report.ok
      $report == ""

    # The clauses of `lamp` come before the ones of `room`, one time per occurrence.
    let lamp = Server.build(initial = SIdle):
      oneOf {SOk, SAlt}
      SIdle -- SReq[SOk] --> SIdle
      SIdle -- SReq[SAlt] --> SIdle
    proc product(occurrences: int): FsmModel =
      var pair = initCircuit(occurrences = occurrences)
      pair.addPart("lamp", lamp)
      pair.addPart("room", room)
      let made = compose(pair)
      doAssert made.verify().ok, $made.verify()
      toModel(made)
    for occurrences in [1, 15, 40]:
      checkpoint("occurrences = " & $occurrences)
      let model = product(occurrences)
      check:
        compare(model, model).message == ""
        compare(model, product(1)).message == ""

  test "merged self-loop transitions still count pre-merge work toward maxTransitions (L33A3-02)":
    var m = FsmModel(
      states: @["S0", "S1"],
      triggers: (0 ..< 20).toSeq().mapIt("T" & $it),
      initial: 0,
      transitions: newSeq[seq[FsmModelTransition]](2),
      entries: @[@[], @[]],
      exits: @[@[], @[]],
      stateTriggers: @[toBits((0 ..< 20).toSeq()), toBits((0 ..< 20).toSeq())],
      ambient: @[FsmBits(), FsmBits()],
      declared: toBits([0, 1]),
    )
    # 19 self-loops + 1 move to S1 (and 20 self-loops on S1): merged collapses to 2 rows on S0
    # and 1 row on S1 (3 merged rows total), but pre-merge transitions = 40.
    for t in 0 ..< 19:
      m.transitions[0].add(FsmModelTransition(triggers: toBits([t]), target: 0))
    m.transitions[0].add(FsmModelTransition(triggers: toBits([19]), target: 1))
    for t in 0 ..< 20:
      m.transitions[1].add(FsmModelTransition(triggers: toBits([t]), target: 1))
    var net = initCircuit()
    net.addPart("m", m)
    net.maxTransitions = 25
    let product = compose(net)
    check:
      product.findings.len == 1
      product.findings[0].kind == FsmCompositionKind.TooManyBranches

  test "initial product state name length is charged against FsmMaxReportHops (L33A3-03)":
    # Initial state name of 64 KB => weight 1024 per finding; 1100 distinct
    # findings exceed FsmMaxReportHops (1,048,576) and omit later paths.
    let huge = "A".repeat(65_536)
    const Count = 1100
    let sender = FsmModel(
      states: @[huge],
      triggers: (0 ..< Count).toSeq().mapIt("T" & $it),
      effects: (0 ..< Count).toSeq().mapIt("E" & $it),
      initial: 0,
      transitions: @[
        (0 ..< Count).toSeq().mapIt(
          FsmModelTransition(triggers: toBits([it]), target: 0, effects: @[it])
        )
      ],
      entries: @[@[]],
      exits: @[@[]],
      stateTriggers: @[toBits((0 ..< Count).toSeq())],
      ambient: @[FsmBits()],
      declared: toBits([0]),
    )
    let sink = FsmModel(
      states: @["S"],
      triggers: (0 ..< Count).toSeq().mapIt("R" & $it),
      initial: 0,
      transitions: @[@[]],
      entries: @[@[]],
      exits: @[@[]],
      stateTriggers: @[FsmBits()],
      ambient: @[FsmBits()],
      declared: toBits([0]),
    )
    var net = initCircuit()
    net.addPart("a", sender)
    net.addPart("b", sink)
    for i in 0 ..< Count:
      net.wires.add(FsmWire(fromPart: 0, effect: i, toPart: 1, trigger: i))
    let product = compose(net)
    check:
      product.findings.len == Count
      "Path: (" & huge in product.findings[0].text
      "Path: omitted; report hop budget reached" in product.findings[^1].text

  test "circuit toMermaid escapes CR and CRLF in part and wire names (L33A3-06)":
    let p = FsmModel(
      states: @["S"],
      triggers: @["In\r\nEv"],
      effects: @["Out\rFx"],
      initial: 0,
      transitions: @[@[FsmModelTransition(triggers: toBits([0]), target: 0, effects: @[0])]],
      entries: @[@[]],
      exits: @[@[]],
      stateTriggers: @[toBits([0])],
      ambient: @[FsmBits()],
      declared: toBits([0]),
    )
    var net = initCircuit()
    net.addPart("part\r\n1", p)
    net.wires.add(FsmWire(fromPart: 0, effect: 0, toPart: 0, trigger: 0))
    let mer = net.toMermaid()
    check:
      '\r' notin mer
      "part<br>1" in mer
      "Out<br>Fx -> In<br>Ev" in mer
