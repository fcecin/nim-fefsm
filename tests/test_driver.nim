## Chronos driver tests: lifecycle (`start`, `stop`, `resume`, `restore`,
## `stopAt`, `waitFinal`), state timers, region-scoped timers, `FsmHandoffMode`
## (Sequential vs Concurrent), `onInvalidEvent` contract safety, `onAbort`,
## `onDrop`, `onStep`, shared `FsmScheduler` cascades & livelock limits.

import std/[random, unittest]
import fefsm, fefsm/fsm_driver

machine flow:
  initial Idle / {Boot}
  final Done
  ambient Reset
  effects Boot, RegIn, RegOut, S1In, S1Out, Note

  region work = {PhaseA, PhaseB}
  work.entry / {RegIn}
  work.exit / {RegOut}
  PhaseA.entry / {S1In}
  PhaseA.exit / {S1Out}

  {Idle, PhaseA, PhaseB} -- Reset --> Idle
  Idle -- Go --> PhaseA
  PhaseA -- Next / {Note} --> PhaseB
  PhaseA -- Timeout --> Done
  PhaseB -- Back --> PhaseA
  PhaseB -- Timeout --> Done
  PhaseB -- Finish --> Done

  triggers Idle, Go
  triggers PhaseA, {Next, Timeout}
  triggers PhaseB, {Back, Timeout, Finish}

type FlowCtx = ref object
  log: seq[string]
  activeActivities: int
  maxConcurrent: int
  cleanupTicks: int
  cleanupGate: Future[void].Raising([CancelledError])
  cancelStarted: Future[void].Raising([CancelledError])
  actAStarted: Future[void].Raising([CancelledError])
  onActAStart: proc(step: int) {.gcsafe, raises: [].}
  actBStarted: Future[void].Raising([CancelledError])
  phaseBGate: Future[void].Raising([CancelledError])
  phaseAStepCount: int
  returnInvalid: bool
  externalGate: Future[void].Raising([CancelledError])
  invalidSeen: seq[(FlowState, FlowTrigger)]
  abortedStates: seq[FlowState]
  drops: seq[FlowTrigger]

proc runPhaseA(c: FlowCtx): Future[FlowTrigger] {.async: (raises: [CancelledError]).} =
  inc c.phaseAStepCount
  inc c.activeActivities
  if c.activeActivities > c.maxConcurrent:
    c.maxConcurrent = c.activeActivities
  c.log.add("actA:start")
  if not c.actAStarted.isNil and not c.actAStarted.finished():
    c.actAStarted.complete()
  if not c.onActAStart.isNil:
    c.onActAStart(c.phaseAStepCount)
  if c.returnInvalid:
    dec c.activeActivities
    return Reset # ambient trigger — NOT in triggers(PhaseA)!
  try:
    if not c.externalGate.isNil:
      await c.externalGate
      return Next
    await Future[void].Raising([CancelledError]).init("phaseA")
    return Next
  except CancelledError as e:
    c.log.add("actA:cancel-begin")
    if not c.cancelStarted.isNil and not c.cancelStarted.finished():
      c.cancelStarted.complete()
    if not c.cleanupGate.isNil:
      await noCancel c.cleanupGate
    for _ in 0 ..< c.cleanupTicks:
      await noCancel sleepAsync(ZeroDuration)
    c.log.add("actA:cancel-end")
    raise e
  finally:
    dec c.activeActivities

proc runPhaseB(c: FlowCtx): Future[FlowTrigger] {.async: (raises: [CancelledError]).} =
  inc c.activeActivities
  if c.activeActivities > c.maxConcurrent:
    c.maxConcurrent = c.activeActivities
  c.log.add("actB:start")
  if not c.actBStarted.isNil and not c.actBStarted.finished():
    c.actBStarted.complete()
  try:
    if not c.phaseBGate.isNil:
      await c.phaseBGate
    elif c.cleanupTicks > 0:
      await sleepAsync(ZeroDuration)
    return Finish
  finally:
    dec c.activeActivities

drive flow(c: FlowCtx):
  effect Boot = c.log.add("boot")
  effect RegIn = c.log.add("regIn")
  effect RegOut = c.log.add("regOut")
  effect S1In = c.log.add("s1In")
  effect S1Out = c.log.add("s1Out")
  effect Note = c.log.add("note")

  activity PhaseA = c.runPhaseA()
  activity PhaseB = c.runPhaseB()

  onStop = c.log.add("stop")
  onResume = c.log.add("resume")

# Minimal livelock test machine
machine echoLoop:
  initial A
  effects Ping
  A -- Tick / {Ping} --> A
  triggers A, Tick

type LoopCtx = ref object
  d: FsmDriver[EchoLoopState, EchoLoopTrigger, FsmNoGuard, EchoLoopEffect, LoopCtx, EchoLoopTrigger]

proc runEffect(c: LoopCtx, e: EchoLoopEffect) {.gcsafe, raises: [].} =
  case e
  of Ping:
    c.d.post(Tick)

# Context with ONLY 3-arg runEffect (missing 2-arg lifecycle runEffect)
type ThreeArgOnly = ref object
proc runEffect(c: ThreeArgOnly, e: FlowEffect, ev: FlowTrigger) {.gcsafe, raises: [].} =
  discard

# Staged startup regression: d1's start effect wires to d2; `sched.cascade:`
# with `d1.start(Go); d2.start()` must start BOTH drivers and drain the start
# wire BEFORE `Go` advances d1 (matching `fefsm/fsm_composition` circuit startup).
machine bootA:
  initial Idle / {Signal}
  final Done
  effects Signal, RanLaunch
  Idle -- Launch / {RanLaunch} --> Done
  triggers Idle, Launch

machine bootB:
  initial Off
  final Ready
  effects GotSignal
  Off -- Wake / {GotSignal} --> Ready
  triggers Off, Wake

type
  BootLog = ref object
    entries: seq[string]
    wakeB: proc() {.gcsafe, raises: [].}

proc runEffect(c: BootLog, e: BootAEffect) {.gcsafe, raises: [].} =
  case e
  of Signal:
    c.entries.add("A:signal")
    c.wakeB()
  of RanLaunch:
    c.entries.add("A:launch")

proc runEffect(c: BootLog, e: BootBEffect) {.gcsafe, raises: [].} =
  case e
  of GotSignal:
    c.entries.add("B:wake")

machine instant:
  initial Done / {Boot}
  final Done
  effects Boot
  ambient Ping

type InstCtx = ref object
  booted: bool

proc runEffect(c: InstCtx, e: InstantEffect) {.gcsafe, raises: [].} =
  c.booted = true

suite "Chronos FsmDriver":
  test "Sequential handoff waits for cancelled activity teardown before starting next activity":
    let actAStarted = Future[void].Raising([CancelledError]).init("seq.actA")
    let cancelStarted = Future[void].Raising([CancelledError]).init("seq.cancel")
    let cleanupGate = Future[void].Raising([CancelledError]).init("seq.cleanup")
    let c = FlowCtx(
      actAStarted: actAStarted,
      cancelStarted: cancelStarted,
      cleanupGate: cleanupGate,
    )
    let d = newFlow(c, handoff = FsmHandoffMode.Sequential)
    d.start(Go)
    waitFor actAStarted.wait(2.seconds)
    # Force transition PhaseA --> PhaseB while PhaseA is held in cancel cleanup.
    d.post(Next)
    check d.state == PhaseB # State transition itself is synchronous!
    waitFor cancelStarted.wait(2.seconds)
    waitFor sleepAsync(ZeroDuration)
    check:
      c.activeActivities == 1
      "actB:start" notin c.log
    cleanupGate.complete()
    waitFor d.waitFinal().wait(2.seconds)
    check:
      d.state == Done
      c.maxConcurrent == 1 # Never overlapped!
      c.log.find("actA:cancel-end") < c.log.find("actB:start")

  test "Concurrent handoff starts next activity immediately while previous cleans up":
    let actAStarted = Future[void].Raising([CancelledError]).init("conc.actA")
    let cancelStarted = Future[void].Raising([CancelledError]).init("conc.cancel")
    let cleanupGate = Future[void].Raising([CancelledError]).init("conc.cleanup")
    let actBStarted = Future[void].Raising([CancelledError]).init("conc.actB")
    let phaseBGate = Future[void].Raising([CancelledError]).init("conc.phaseB")
    let c = FlowCtx(
      actAStarted: actAStarted,
      cancelStarted: cancelStarted,
      cleanupGate: cleanupGate,
      actBStarted: actBStarted,
      phaseBGate: phaseBGate,
    )
    let d = newFlow(c, handoff = FsmHandoffMode.Concurrent)
    d.start(Go)
    waitFor actAStarted.wait(2.seconds)
    d.post(Next)
    waitFor cancelStarted.wait(2.seconds)
    waitFor actBStarted.wait(2.seconds)
    check:
      c.activeActivities == 2 # Overlapped while PhaseA is held in cleanup!
      c.maxConcurrent == 2
    phaseBGate.complete()
    waitFor d.waitFinal().wait(2.seconds)
    let stopFut = d.stop() # stop() STILL waits for all cancelled activities to finish!
    waitFor sleepAsync(ZeroDuration)
    check not stopFut.finished()
    cleanupGate.complete()
    check waitFor stopFut.withTimeout(2.seconds)
    check:
      d.state == Done
      c.maxConcurrent == 2
      c.activeActivities == 0
      "actA:cancel-end" in c.log

  test "invalid activity event triggers onInvalidEvent and halts activity instead of spinning":
    proc run() =
      let invalidHit = Future[void].Raising([CancelledError]).init("invalid")
      let c = FlowCtx(returnInvalid: true)
      let d = newFlow(c)
      d.onInvalidEvent = proc(s: FlowState, ev: FlowTrigger) {.gcsafe, raises: [].} =
        c.invalidSeen.add((s, ev))
        if not invalidHit.finished():
          invalidHit.complete()
      d.start(Go)
      waitFor invalidHit.wait(2.seconds)
      for _ in 0 ..< 5:
        waitFor sleepAsync(ZeroDuration)
      check:
        d.state == PhaseA
        c.phaseAStepCount == 1 # Ran ONCE and halted — zero CPU spin!
        d.invalidEvents == 1
        c.invalidSeen == @[(PhaseA, Reset)]
      # External events still work normally!
      d.post(Timeout)
      check d.state == Done
    run()

  test "region-scoped afterRegion timer survives intra-region transitions and cancels on exit":
    let c = FlowCtx()
    let d = newFlow(c)
    d.activity = nil # drive transitions manually
    var regionOpens = 0
    d.atRegion(
      "work",
      proc(): Moment {.gcsafe, raises: [].} =
        inc regionOpens
        Moment.high,
      Timeout,
    )
    d.afterRegion("work", ZeroDuration, Timeout)
    d.start(Go)
    check:
      d.state == PhaseA
      regionOpens == 1
    # Bounce PhaseA -> PhaseB -> PhaseA; region visit & timer must NOT reset!
    d.post(Next)
    check:
      d.state == PhaseB
      regionOpens == 1
    d.post(Back)
    check:
      d.state == PhaseA
      regionOpens == 1
    # Original region timer fires Timeout -> Done!
    waitFor d.waitFinal().wait(2.seconds)
    check:
      d.state == Done
      regionOpens == 1
      c.log == @["boot", "regIn", "s1In", "s1Out", "note", "s1In", "s1Out", "regOut"]

  test "start, stop, resume, restore, and stopAt obey exact entry/exit semantics":
    let c = FlowCtx()
    let d = newFlow(c)
    d.activity = nil
    let stopFut = d.stopAt(PhaseA)
    d.start(Go)
    waitFor stopFut.wait(2.seconds)
    check:
      not d.isRunning
      d.state == PhaseA
      c.log == @["boot", "regIn", "s1In", "stop"]

    # Resume runs onResume with NO entry effects.
    c.log.setLen(0)
    d.start()
    check:
      d.isRunning
      c.log == @["resume"]

    # Restore starts in saved state as a resume (no boot, no entry effects).
    let c2 = FlowCtx()
    let d2 = newFlow(c2).restore(PhaseB)
    d2.activity = nil
    d2.start()
    check:
      d2.state == PhaseB
      c2.log == @["resume"]
    waitFor d2.stop()

  test "external cancellation of an activity increments aborted and calls onAbort":
    proc run() =
      let gate = Future[void].Raising([CancelledError]).init("gate")
      let actAStarted = Future[void].Raising([CancelledError]).init("abort.actA")
      let abortedFut = Future[void].Raising([CancelledError]).init("abort.hit")
      let c = FlowCtx(externalGate: gate, actAStarted: actAStarted)
      let d = newFlow(c)
      d.onAbort = proc(s: FlowState) {.gcsafe, raises: [].} =
        c.abortedStates.add(s)
        if not abortedFut.finished():
          abortedFut.complete()
      d.start(Go)
      waitFor actAStarted.wait(2.seconds)
      gate.cancelSoon()
      waitFor abortedFut.wait(2.seconds)
      check:
        d.aborted == 1
        c.abortedStates == @[PhaseA]
        c.phaseAStepCount == 1 # Halted for the visit, did not restart!
      waitFor d.stop()
    run()

  test "dropped events are counted and delivered to onDrop":
    proc run() =
      let c = FlowCtx()
      let d = newFlow(c)
      d.activity = nil
      d.onDrop = proc(ev: FlowTrigger) {.gcsafe, raises: [].} =
        c.drops.add(ev)
      # Before start -> dropped
      d.post(Go)
      d.start(Go)
      d.post(Timeout) # reaches Done
      d.post(Reset) # in final state -> dropped
      check:
        d.dropped == 2
        c.drops == @[Go, Reset]
    run()

  test "scheduler cascade limit stops livelocks":
    let sched = FsmScheduler.new(limit = 32)
    let c = LoopCtx()
    let d = newFsmDriver(echoLoop, c, EchoLoopTrigger, sched)
    c.d = d
    d.start()
    expect AssertionDefect:
      d.post(Tick)

  test "newFsmDriver eagerly rejects missing 2-arg runEffect when machine has lifecycle effects":
    expect AssertionDefect:
      discard newFsmDriver(flow, ThreeArgOnly(), FlowTrigger)

  test "scheduler.cascade runs all starts and start-effect cascades before start(event) and post":
    proc run() =
      let sched = FsmScheduler.new()
      let log = BootLog()
      let da = newFsmDriver(bootA, log, BootATrigger, sched)
      let db = newFsmDriver(bootB, log, BootBTrigger, sched)
      log.wakeB = proc() {.gcsafe, raises: [].} =
        db.post(Wake)

      sched.cascade:
        da.start(BootATrigger.Launch)
        db.start()

      check:
        da.state == BootAState.Done
        db.state == BootBState.Ready
        db.dropped == 0
        # Start effect Signal wired to db (after db started!) BEFORE A's Launch ran!
        log.entries == @["A:signal", "B:wake", "A:launch"]
    run()

  test "final states stop driver cleanly without spurious onStop or onResume":
    proc run() =
      let actAStarted = Future[void].Raising([CancelledError]).init("fin.actA")
      let cancelStarted = Future[void].Raising([CancelledError]).init("fin.cancel")
      let cleanupGate = Future[void].Raising([CancelledError]).init("fin.cleanup")
      let c = FlowCtx(
        actAStarted: actAStarted,
        cancelStarted: cancelStarted,
        cleanupGate: cleanupGate,
      )
      let d = newFlow(c, handoff = FsmHandoffMode.Concurrent)
      var sawRunningAtFinal = false
      var sawFinalAtFinal = false
      d.onStep = proc(ev: FlowTrigger, f: FsmFiredTransition[FlowState, FlowTrigger, FsmNoGuard, FlowEffect]) {.gcsafe, raises: [].} =
        if f.handled and f.target == Done:
          sawRunningAtFinal = d.isRunning
          sawFinalAtFinal = d.isFinal
          # Even a re-entrant stop() inside onStep on a final transition must not fire onStop!
          discard d.stop()
      d.start(Go)
      waitFor actAStarted.wait(2.seconds)
      d.post(Timeout) # cancels PhaseA and transitions straight to Done
      check:
        d.isFinal
        not d.isRunning
        sawFinalAtFinal
        not sawRunningAtFinal
        "stop" notin c.log

      # Typical `finally: await d.stop()` still awaits cancelled activities without firing onStop!
      let stopFut = d.stop()
      waitFor cancelStarted.wait(2.seconds)
      waitFor sleepAsync(ZeroDuration)
      check not stopFut.finished()
      cleanupGate.complete()
      check waitFor stopFut.withTimeout(2.seconds)
      check:
        "actA:cancel-end" in c.log
        "stop" notin c.log

      # Calling start() or start(ev) on a final driver must not fire onResume or set isRunning!
      d.start()
      check:
        not d.isRunning
        "resume" notin c.log

      let dropsBefore = d.dropped
      d.start(Reset)
      check:
        not d.isRunning
        d.dropped == dropsBefore + 1
        "resume" notin c.log

      # Restoring directly into a final state also keeps isRunning == false and skips onResume.
      let c2 = FlowCtx()
      let d2 = newFlow(c2).restore(Done)
      check:
        d2.isFinal
        not d2.isRunning
      d2.start()
      check:
        not d2.isRunning
        "resume" notin c2.log
    run()

  test "onStep re-entrancy (stop+start and post under stopAt) preserves visit and stop invariants":
    proc run() =
      # Case 1: onStep stops and immediately restarts when entering PhaseB.
      let actAStarted = Future[void].Raising([CancelledError]).init("reent.actA")
      let c1 = FlowCtx(actAStarted: actAStarted)
      let d1 = newFlow(c1)
      var toggled = false
      d1.onStep = proc(ev: FlowTrigger, f: FsmFiredTransition[FlowState, FlowTrigger, FsmNoGuard, FlowEffect]) {.gcsafe, raises: [].} =
        if f.handled and f.target == PhaseB and not toggled:
          toggled = true
          discard d1.stop()
          d1.start()
      d1.start(Go)
      waitFor actAStarted.wait(2.seconds)
      d1.post(Next)
      waitFor d1.waitFinal().wait(2.seconds)
      check:
        d1.state == Done
        d1.isFinal
        not d1.isRunning
        "stop" in c1.log
        "resume" in c1.log
        "actB:start" in c1.log

      # Case 2: stopAt(PhaseA) stops cleanly even if onStep posts Next synchronously.
      let c2 = FlowCtx()
      let d2 = newFlow(c2)
      d2.activity = nil
      d2.onStep = proc(ev: FlowTrigger, f: FsmFiredTransition[FlowState, FlowTrigger, FsmNoGuard, FlowEffect]) {.gcsafe, raises: [].} =
        if f.handled and f.target == PhaseA:
          d2.post(Next)
      let stopFut = d2.stopAt(PhaseA)
      d2.start(Go)
      waitFor stopFut.wait(2.seconds)
      check:
        not d2.isRunning
        d2.state == PhaseA
        d2.dropped == 1
    run()

  test "mid-handoff timer race preserves Sequential non-overlap":
    proc run() =
      let firstActAStarted = Future[void].Raising([CancelledError]).init("mid.actA1")
      let secondActAStarted = Future[void].Raising([CancelledError]).init("mid.actA2")
      let cancelStarted = Future[void].Raising([CancelledError]).init("mid.cancel")
      let cleanupGate = Future[void].Raising([CancelledError]).init("mid.cleanup")
      let phaseAReentered = Future[void].Raising([CancelledError]).init("mid.reenter")
      let c = FlowCtx(
        cancelStarted: cancelStarted,
        cleanupGate: cleanupGate,
        onActAStart: proc(step: int) {.gcsafe, raises: [].} =
          if step == 1 and not firstActAStarted.finished():
            firstActAStarted.complete()
          elif step == 2 and not secondActAStarted.finished():
            secondActAStarted.complete(),
      )
      let d = newFlow(c, handoff = FsmHandoffMode.Sequential)
      # Timer on PhaseB fires immediately on the next tick — WHILE PhaseA's teardown is held on cleanupGate!
      d.after(PhaseB, ZeroDuration, Back)
      d.onStep = proc(ev: FlowTrigger, f: FlowFired) {.gcsafe, raises: [].} =
        if ev == Back and f.handled and f.target == PhaseA and not phaseAReentered.finished():
          phaseAReentered.complete()
      d.start(Go)
      waitFor firstActAStarted.wait(2.seconds)
      d.post(Next)
      check d.state == PhaseB
      waitFor cancelStarted.wait(2.seconds)
      # Timer fires Back -> PhaseA while PhaseA's first activity is STILL held in teardown.
      waitFor phaseAReentered.wait(2.seconds)
      waitFor sleepAsync(ZeroDuration)
      check:
        d.state == PhaseA
        c.phaseAStepCount == 1 # Second PhaseA activity MUST wait for first teardown!
        c.activeActivities == 1
        c.maxConcurrent == 1
      # Release first activity teardown -> second PhaseA activity launches cleanly.
      cleanupGate.complete()
      waitFor secondActAStarted.wait(2.seconds)
      check:
        c.phaseAStepCount == 2
        c.maxConcurrent == 1
      waitFor d.stop()
      check c.activeActivities == 0
    run()

  test "restored and fresh drivers synchronize in scheduler.cascade regardless of start order":
    proc runOrder(freshFirst: bool) =
      let sched = FsmScheduler.new()
      let log = BootLog()
      let da = newFsmDriver(bootA, log, BootATrigger, sched)
      let db = newFsmDriver(bootB, log, BootBTrigger, sched).restore(BootBState.Off)
      log.wakeB = proc() {.gcsafe, raises: [].} =
        db.post(BootBTrigger.Wake)
      db.onResume = proc() {.gcsafe, raises: [].} =
        log.entries.add("B:resume")
        da.post(BootATrigger.Launch)

      sched.cascade:
        if freshFirst:
          da.start()
          db.start()
        else:
          db.start()
          da.start()

      check:
        da.state == BootAState.Done
        db.state == BootBState.Ready
        da.dropped == 0
        db.dropped == 0

    runOrder(freshFirst = true)
    runOrder(freshFirst = false)

  test "adversarial randomized Sequential schedules maintain zero overlap and clean teardown":
    proc run() =
      var rng = initRand(20261209)
      for iter in 0 ..< 80:
        let c = FlowCtx(cleanupTicks: rng.rand(1 .. 3))
        let d = newFlow(c, handoff = FsmHandoffMode.Sequential)
        d.after(PhaseA, ZeroDuration, Next)
        d.afterRegion("work", ZeroDuration, Timeout)
        d.start(Go)
        var stopFut: Future[void].Raising([CancelledError])
        for _ in 0 ..< 6:
          case rng.rand(0 .. 6)
          of 0: d.post(Next)
          of 1: d.post(Back)
          of 2: d.post(Reset)
          of 3: discard d.stop()
          of 4: d.start()
          of 5:
            if stopFut.isNil:
              stopFut = d.stopAt(PhaseB)
            else:
              stopFut.cancelSoon()
              stopFut = nil
          else:
            for _ in 0 ..< rng.rand(1 .. 2):
              waitFor sleepAsync(ZeroDuration)
          check c.maxConcurrent <= 1
        waitFor d.stop()
        check:
          c.maxConcurrent <= 1
          c.activeActivities == 0
          not d.isRunning
        if d.isFinal:
          d.start()
          check not d.isRunning
    run()

  test "driver lifecycle under ORC retains flat memory across repeated cycles":
    when defined(gcOrc) or defined(gcArc):
      # Exercises driver + cancelled non-async activity future + cancelled state/region
      # timers + completed activity + self-capturing onStop cycle under ORC.
      proc runBatch() =
        for i in 0 ..< 200:
          let c = FlowCtx()
          let d = newFlow(c)
          d.after(PhaseA, 5.seconds, Next)
          d.afterRegion("work", 5.seconds, Timeout)
          d.onStop = proc() {.gcsafe, raises: [].} =
            discard d.state
          if (i and 1) == 0:
            # Cancelled activity path (using a plain Future to isolate FsmDriver from
            # Chronos's own cancelled `{.async.}` closure-iterator allocation).
            d.activity = proc(s: FlowState): Future[FlowTrigger].Raising([CancelledError]) {.closure, gcsafe, raises: [].} =
              if s == PhaseA:
                Future[FlowTrigger].Raising([CancelledError]).init("soak.act")
              else:
                nil
            d.start(Go)
            waitFor d.stop()
          else:
            # Completed activity path reaching final state Done.
            let gate = Future[void].Raising([CancelledError]).init("soak.gate")
            c.externalGate = gate
            d.start(Go)
            gate.complete()
            waitFor d.waitFinal().wait(2.seconds)
            waitFor d.stop()

      var mems: array[3, int]
      for b in 0 .. 2:
        runBatch()
        GC_fullCollect()
        mems[b] = getOccupiedMem()
      # Steady-state growth between batch 2 and batch 3 must stay bounded (near zero).
      check mems[2] - mems[1] < 64_000

  test "re-entrant stop + start(ev) inside onStep still enforces FsmScheduler.limit":
    proc run() =
      let sched = FsmScheduler.new(limit = 6)
      let c = FlowCtx()
      let d = newFlow(c, scheduler = sched)
      var steps = 0
      d.onStep = proc(ev: FlowTrigger, fired: FsmFiredTransition[FlowState, FlowTrigger, FsmNoGuard, FlowEffect]) {.gcsafe, raises: [].} =
        inc steps
        if steps < 50:
          discard d.stop()
          d.start(Reset)
      expect AssertionDefect:
        d.start(Reset)
      check steps <= 7
    run()

  test "start and start(ev) on stopped/restored drivers run onResume atomically inside scheduler":
    proc run() =
      let c = FlowCtx()
      let d = newFlow(c)
      var order: seq[string]
      d.activity = proc(s: FlowState): Future[FlowTrigger].Raising([CancelledError]) {.closure, gcsafe, raises: [].} =
        order.add("act:" & $s)
        Future[FlowTrigger].Raising([CancelledError]).init("never")
      d.onResume = proc() {.gcsafe, raises: [].} =
        order.add("resume:" & $d.state)
        d.post(Next)
      d.onStep = proc(ev: FlowTrigger, fired: FsmFiredTransition[FlowState, FlowTrigger, FsmNoGuard, FlowEffect]) {.gcsafe, raises: [].} =
        order.add("step:" & $ev & "->" & $fired.target)
      discard d.restore(PhaseA)
      d.start(Finish)
      # onResume runs inside scheduler -> Next moves PhaseA->PhaseB BEFORE start's Finish moves PhaseB->Done -> visit never opens in PhaseA!
      check:
        d.state == Done
        order == @["resume:PhaseA", "step:Next->PhaseB", "step:Finish->Done"]
      waitFor d.stop()
    run()

  test "nested scheduler.cascade inside onStep runs new driver start before its posted event":
    proc run() =
      let sched = FsmScheduler.new()
      let c1 = FlowCtx()
      let c2 = FlowCtx()
      let d1 = newFlow(c1, scheduler = sched)
      let d2 = newFlow(c2, scheduler = sched)
      var order: seq[string]
      d2.onStep = proc(ev: FlowTrigger, fired: FsmFiredTransition[FlowState, FlowTrigger, FsmNoGuard, FlowEffect]) {.gcsafe, raises: [].} =
        order.add("d2:" & $ev & "->" & $fired.target)
      d1.onStep = proc(ev: FlowTrigger, fired: FsmFiredTransition[FlowState, FlowTrigger, FsmNoGuard, FlowEffect]) {.gcsafe, raises: [].} =
        if fired.target == PhaseA:
          order.add("d1:nested")
          sched.cascade:
            d2.start()
            d2.post(Go)
      d1.start(Go)
      check:
        d2.state == PhaseA
        c2.log == @["boot", "regIn", "s1In", "actA:start"]
        order == @["d1:nested", "d2:Go->PhaseA"]
      waitFor d1.stop()
      waitFor d2.stop()
    run()

  test "waitFinal waits for start when initial state is final":
    proc run() =
      let c = InstCtx()
      let d = newFsmDriver(instant, c, InstantTrigger)
      let wf = d.waitFinal()
      check:
        not wf.finished()
        not d.isFinal
      d.start()
      waitFor wf.wait(1.seconds)
      check:
        wf.finished()
        c.booted
        d.isFinal
        not d.isRunning
      # Restored final driver resolves waitFinal immediately.
      let d2 = newFsmDriver(instant, InstCtx(), InstantTrigger).restore(InstantState.Done)
      let wf2 = d2.waitFinal()
      check wf2.finished()
    run()

  test "cancelling queued start in cascade does not fire spurious onStop or duplicate onResume":
    proc run() =
      let sched = FsmScheduler.new()
      let c = FlowCtx()
      let d = newFlow(c, scheduler = sched)
      var stops, resumes: int
      d.onStop = proc() {.gcsafe, raises: [].} = inc stops
      d.onResume = proc() {.gcsafe, raises: [].} = inc resumes
      sched.cascade:
        d.start()
        discard d.stop()
      check:
        stops == 0
        not d.isRunning

      # Restored driver: start + stop + start inside one cascade runs onResume once, onStop zero times.
      let d2 = newFlow(FlowCtx(), scheduler = sched).restore(PhaseA)
      var stops2, resumes2: int
      d2.onStop = proc() {.gcsafe, raises: [].} = inc stops2
      d2.onResume = proc() {.gcsafe, raises: [].} = inc resumes2
      sched.cascade:
        d2.start()
        discard d2.stop()
        d2.start()
      check:
        stops2 == 0
        resumes2 == 1
        d2.isRunning
      waitFor d2.stop()
      check stops2 == 1
    run()

  test "onDrop re-entrant posting loop stops at scheduler job limit instead of hanging":
    proc run() =
      let sched = FsmScheduler.new(limit = 8)
      let c = FlowCtx()
      let d = newFlow(c, scheduler = sched)
      var drops = 0
      d.onDrop = proc(ev: FlowTrigger) {.gcsafe, raises: [].} =
        inc drops
        d.post(ev)
      # Post while driver is stopped -> drops and re-posts inside drain(), bounded cleanly.
      expect AssertionDefect:
        d.post(Go)
      check:
        drops == 65 # 1 external + 64 internal jobs before hitting jobLimit
        d.dropped == drops
    run()

type
  ValDrvCtx = object
    effects: seq[string]
    unhandleds: int
  OtherEv = object
    tag: int

proc runEffect(c: var ValDrvCtx, e: FlowEffect) {.gcsafe, raises: [].} =
  c.effects.add($e)
proc unhandled(c: var ValDrvCtx, s: FlowState, ev: FlowTrigger) {.gcsafe, raises: [].} =
  inc c.unhandleds
proc unhandled(c: var ValDrvCtx, s: FlowState, ev: OtherEv) {.gcsafe, raises: [].} =
  discard

suite "Chronos FsmDriver (var value context)":
  test "newFsmDriver works with var value context, 2-arg runEffect, and overloaded var unhandled":
    proc run() =
      let d = newFsmDriver(flow, ValDrvCtx(), FlowTrigger)
      d.start()
      d.post(Finish) # unhandled in Idle
      d.post(Go)
      check:
        d.state == PhaseA
        d.ctx.effects == @["Boot", "RegIn", "S1In"]
        d.ctx.unhandleds == 1
      waitFor d.stop()
    run()

  test "FsmScheduler handles limit = int.high without overflow and large start batches without false livelock":
    proc run() =
      # limit = int.high must not overflow s.limit * 4 or wedge s.busy.
      let bigSched = FsmScheduler.new(limit = int.high)
      let cBig = FlowCtx()
      let dBig = newFlow(cBig, scheduler = bigSched)
      dBig.start(Go)
      check dBig.state == PhaseA
      waitFor dBig.stop()

      # Starting 80 drivers in one cascade with limit = 8 (jobLimit = 64) must NOT trigger false livelock!
      let batchSched = FsmScheduler.new(limit = 8)
      var drivers: seq[FsmDriver[FlowState, FlowTrigger, FsmNoGuard, FlowEffect, FlowCtx, FlowTrigger]]
      batchSched.cascade:
        for _ in 0 ..< 80:
          let drv = newFlow(FlowCtx(), scheduler = batchSched)
          drv.activity = nil
          drivers.add(drv)
          drv.start()
      check drivers.len == 80
      for drv in drivers:
        check:
          drv.isRunning
          drv.state == Idle
      for drv in drivers:
        waitFor drv.stop()
    run()

  test "start and start(event) recover fresh and restored drivers whose queued start/resume was lost":
    proc run() =
      let sched = FsmScheduler.new()
      let c1 = FlowCtx()
      let d1 = newFlow(c1, scheduler = sched).restore(Idle)
      d1.activity = nil
      d1.onResume = proc() {.gcsafe, raises: [].} =
        raiseAssert "simulated start-phase defect"
      let c2 = FlowCtx()
      let d2 = newFlow(c2, scheduler = sched) # fresh: will lose startJob!
      d2.activity = nil
      let c3 = FlowCtx()
      let d3 = newFlow(c3, scheduler = sched).restore(PhaseA) # restored: will lose resumeJob!
      d3.activity = nil

      expect AssertionDefect:
        sched.cascade:
          d1.start()
          d2.start()
          d3.start()
      # Neither d2 nor d3 ran its start/resume job before d1 aborted drain().
      check:
        c2.log.len == 0
        "resume" notin c3.log
        d2.isRunning
        d3.isRunning

      # Recover fresh d2 via start(Go) -> runs boot AND steps Go -> PhaseA!
      d2.start(Go)
      check:
        d2.state == PhaseA
        "boot" in c2.log

      # Recover restored d3 via start() -> runs onResume, and subsequent stop() runs onStop!
      d3.start()
      check "resume" in c3.log
      waitFor d3.stop()
      check "stop" in c3.log
      waitFor d1.stop()
      waitFor d2.stop()
    run()

  test "start(event) during pending cascade start runs after boot, and stop() in final state does not fire onStop":
    proc run() =
      # 1. Calling d.start() then d.start(Go) inside one cascade: d.running is true and d.begun is false.
      #    Go must be queued AFTER Boot (never double-booting and never running before start)!
      let sched = FsmScheduler.new()
      let c = FlowCtx()
      let d = newFlow(c, scheduler = sched)
      d.activity = nil
      sched.cascade:
        d.start()
        d.start(Go)
      check:
        d.state == PhaseA
        c.log == @["boot", "regIn", "s1In"]
      waitFor d.stop()

      # 2. Calling stop() from inside onStep when entering a final state (while d2.active is still
      #    true before finish() runs) must NOT emit a spurious onStop!
      let c2 = FlowCtx()
      let d2 = newFlow(c2)
      d2.activity = nil
      var stopFut: Future[void].Raising([])
      d2.onStep = proc(ev: FlowTrigger, f: FsmFiredTransition[FlowState, FlowTrigger, FsmNoGuard, FlowEffect]) {.gcsafe, raises: [].} =
        if f.target == Done:
          stopFut = d2.stop()
      d2.start(Go)
      d2.post(Next)
      d2.post(Finish)
      check not stopFut.isNil
      check waitFor stopFut.withTimeout(2.seconds)
      check:
        d2.state == Done
        d2.isFinal
        not d2.isRunning
        "stop" notin c2.log
    run()

  test "cancelled start(event) drops cleanly on restart, onStep start+post stays FIFO, restore validates state, and at/InfiniteDuration/region-exit work":
    proc run() =
      # 1. d.start(Go); stop(); d.start() in one cascade must drop the cancelled Go!
      let sched1 = FsmScheduler.new()
      let c1 = FlowCtx()
      let d1 = newFlow(c1, scheduler = sched1)
      d1.activity = nil
      var dropped1: seq[FlowTrigger]
      d1.onDrop = proc(ev: FlowTrigger) {.gcsafe, raises: [].} =
        dropped1.add(ev)
      sched1.cascade:
        d1.start(Go)
        discard d1.stop()
        d1.start()
      check:
        d1.state == Idle
        dropped1 == @[Go]
      waitFor d1.stop()

      # 2. Inside onStep, d2.start(Go); d2.post(Next) must stay strictly FIFO (Go then Next)!
      let sched2 = FsmScheduler.new()
      let c2a = FlowCtx()
      let d2a = newFlow(c2a, scheduler = sched2)
      d2a.activity = nil
      let c2b = FlowCtx()
      let d2b = newFlow(c2b, scheduler = sched2)
      d2b.activity = nil
      d2a.onStep = proc(ev: FlowTrigger, f: FsmFiredTransition[FlowState, FlowTrigger, FsmNoGuard, FlowEffect]) {.gcsafe, raises: [].} =
        if f.target == PhaseA:
          d2b.start(Go)
          d2b.post(Next)
      d2a.start(Go)
      check:
        d2b.state == PhaseB
        c2b.log == @["boot", "regIn", "s1In", "s1Out", "note"]
      waitFor d2a.stop()
      waitFor d2b.stop()

      # 3. restore rejects a state omitted by the active machine configuration.
      let omitM = FsmMachine[FlowState, FlowTrigger, FsmNoGuard, FlowEffect].build(
        initial = FlowState.Idle, final = {FlowState.Done}
      ):
        Idle -- Go --> Done
        triggers Idle, Go
      let dOmit = newFsmDriver(omitM, FlowCtx(), FlowTrigger)
      expect AssertionDefect:
        discard dOmit.restore(PhaseB)

      # 4. `at` and `atRegion` deadlines fire cleanly, and InfiniteDuration / Moment.high disable timers safely.
      let cAt = FlowCtx()
      let dAt = newFlow(cAt)
      dAt.activity = nil
      dAt.after(FlowState.Idle, InfiniteDuration, Go)
      dAt.at({FlowState.Idle}, proc(): Moment {.gcsafe, raises: [].} = Moment.high, Go)
      dAt.at({FlowState.Idle}, proc(): Moment {.gcsafe, raises: [].} = Moment.now() + 8.milliseconds, Go)
      dAt.atRegion("work", proc(): Moment {.gcsafe, raises: [].} = Moment.now() + 10.milliseconds, Timeout)
      dAt.start()
      waitFor dAt.waitFinal().wait(2.seconds)
      check dAt.state == FlowState.Done

      # 5. Region timer cancels cleanly when exiting the region into a non-final state (Idle).
      let cReg = FlowCtx()
      let dReg = newFlow(cReg)
      dReg.activity = nil
      var regSteps: seq[FlowTrigger]
      dReg.onStep = proc(ev: FlowTrigger, f: FlowFired) {.gcsafe, raises: [].} =
        regSteps.add(ev)
      var regVisits = 0
      # Visit 1 arms an immediate region timer; visit 2 disables it so only an uncancelled visit-1 timer could fire Timeout.
      dReg.atRegion(
        "work",
        proc(): Moment {.gcsafe, raises: [].} =
          inc regVisits
          if regVisits == 1: Moment.now() else: Moment.high,
        Timeout,
      )
      dReg.start(Go)
      check dReg.state == PhaseA
      dReg.post(Reset) # Leaves region `work` to non-final `Idle`, cancelling visit-1 timer!
      check dReg.state == FlowState.Idle
      # Re-enter `work` (visit 2, no timer) and pump the event loop so any leaked visit-1 timer would fire.
      dReg.post(Go)
      check dReg.state == PhaseA
      waitFor sleepAsync(ZeroDuration)
      waitFor sleepAsync(ZeroDuration)
      check:
        regVisits == 2
        dReg.state == PhaseA
        not dReg.isFinal
        FlowTrigger.Timeout notin regSteps
      waitFor dReg.stop()

      # Also verify afterRegion cancels cleanly on exit to non-final Idle.
      let cReg2 = FlowCtx()
      let dReg2 = newFlow(cReg2)
      dReg2.activity = nil
      var regSteps2: seq[FlowTrigger]
      dReg2.onStep = proc(ev: FlowTrigger, f: FlowFired) {.gcsafe, raises: [].} =
        regSteps2.add(ev)
      dReg2.afterRegion("work", ZeroDuration, Timeout)
      dReg2.start(Go)
      check dReg2.state == PhaseA
      dReg2.post(Reset)
      check dReg2.state == FlowState.Idle
      waitFor sleepAsync(ZeroDuration)
      waitFor sleepAsync(ZeroDuration)
      check:
        dReg2.state == FlowState.Idle
        not dReg2.isFinal
        FlowTrigger.Timeout notin regSteps2
      waitFor dReg2.stop()

      # 6. Lost-start recovery works even when retried inside `cascade:`, `onResume` start+post stays FIFO,
      #    and `stopAt` cancels when reaching final state!
      let sched6 = FsmScheduler.new()
      let cFail = FlowCtx()
      let dFail = newFlow(cFail, scheduler = sched6).restore(FlowState.Idle)
      dFail.activity = nil
      dFail.onResume = proc() {.gcsafe, raises: [].} =
        raiseAssert "abort start phase"
      let cLost = FlowCtx()
      let dLost = newFlow(cLost, scheduler = sched6)
      dLost.activity = nil
      expect AssertionDefect:
        sched6.cascade:
          dFail.start()
          dLost.start()
      check cLost.log.len == 0
      # Retry inside `cascade:` — must still recover and boot dLost!
      sched6.cascade:
        dLost.start(Go)
      check:
        dLost.state == PhaseA
        "boot" in cLost.log
      waitFor dFail.stop()
      waitFor dLost.stop()

      # Calling b.start(Go); b.post(Next) inside onResume (inStart == true) keeps FIFO order!
      let sched7 = FsmScheduler.new()
      let cResA = FlowCtx()
      let dResA = newFlow(cResA, scheduler = sched7).restore(FlowState.Idle)
      dResA.activity = nil
      let cResB = FlowCtx()
      let dResB = newFlow(cResB, scheduler = sched7)
      dResB.activity = nil
      dResA.onResume = proc() {.gcsafe, raises: [].} =
        dResB.start(Go)
        dResB.post(Next)
      dResA.start()
      check:
        dResB.state == PhaseB
        cResB.log == @["boot", "regIn", "s1In", "s1Out", "note"]
      waitFor dResA.stop()
      waitFor dResB.stop()

      # stopAt future cancels with CancelledError when driver enters a final state first!
      let cFin = FlowCtx()
      let dFin = newFlow(cFin)
      dFin.activity = nil
      let waitStop = dFin.stopAt(PhaseB)
      dFin.start(Go)
      dFin.post(Timeout) # PhaseA -> Done (final), never visits PhaseB!
      expect CancelledError:
        waitFor waitStop
      check dFin.isFinal
    run()

  test "bounded stop(grace) and stop(graceMs) do not hang on uncooperative noCancel activity":
    proc run() =
      let blocker = Future[void].Raising([CancelledError]).init("hung-nocancel")
      let entered = Future[void].Raising([CancelledError]).init("hung-entered")
      let finished = Future[void].Raising([CancelledError]).init("hung-finished")
      let c = FlowCtx()
      let d = newFlow(c)
      d.activity = proc(
          s: FlowState
      ): Future[FlowTrigger] {.async: (raises: [CancelledError]).} =
        if s == PhaseA:
          if not entered.finished():
            entered.complete()
          await noCancel blocker
          if not finished.finished():
            finished.complete()
          return Next
        return Go
      d.start(Go)
      waitFor entered.wait(2.seconds)
      check d.state == PhaseA
      let t0 = Moment.now()
      check waitFor d.stop(graceMs = 20).withTimeout(2.seconds)
      let elapsed = Moment.now() - t0
      check:
        not d.isRunning
        elapsed >= 15.milliseconds
        not blocker.finished()
      # Completing the abandoned activity later drops its trigger harmlessly.
      blocker.complete()
      waitFor finished.wait(2.seconds)
      waitFor sleepAsync(ZeroDuration)
      check d.state == PhaseA

      # 0ms grace returns without waiting for the stuck activity.
      let blocker2 = Future[void].Raising([CancelledError]).init("hung-zero")
      let entered2 = Future[void].Raising([CancelledError]).init("hung-zero-entered")
      let c2 = FlowCtx()
      let d2 = newFlow(c2)
      d2.activity = proc(
          s: FlowState
      ): Future[FlowTrigger] {.async: (raises: [CancelledError]).} =
        if s == PhaseA:
          if not entered2.finished():
            entered2.complete()
          await noCancel blocker2
          return Next
        return Go
      d2.start(Go)
      waitFor entered2.wait(2.seconds)
      check waitFor d2.stop(grace = ZeroDuration).withTimeout(2.seconds)
      check:
        not d2.isRunning
        not blocker2.finished()
      blocker2.complete()

      # Cooperative cleanup within a large grace window completes immediately on signal.
      let blocker3 = Future[void].Raising([CancelledError]).init("coop-grace")
      let entered3 = Future[void].Raising([CancelledError]).init("coop-entered")
      let c3 = FlowCtx()
      let d3 = newFlow(c3)
      d3.activity = proc(
          s: FlowState
      ): Future[FlowTrigger] {.async: (raises: [CancelledError]).} =
        if s == PhaseA:
          if not entered3.finished():
            entered3.complete()
          await noCancel blocker3
          return Next
        return Go
      d3.start(Go)
      waitFor entered3.wait(2.seconds)
      let sf3 = d3.stop(graceMs = 60_000)
      waitFor sleepAsync(ZeroDuration)
      check not sf3.finished()
      blocker3.complete()
      check waitFor sf3.withTimeout(2.seconds)
      check not d3.isRunning
    run()

  test "overflow-safe timers/grace, post-entry stopAt cancel, settle livelock guard, and scheduler int.low":
    proc run() =
      # 1. Huge graceMs / near-InfiniteDuration / near-Moment.high do not raise OverflowDefect.
      let c = FlowCtx()
      let d = newFlow(c)
      d.after(PhaseA, InfiniteDuration - 1.nanoseconds, Next)
      d.afterRegion("work", days(106_751), Timeout)
      d.at({PhaseA}, proc(): Moment {.gcsafe, raises: [].} = Moment.high - 1.nanoseconds, Next)
      d.atRegion("work", proc(): Moment {.gcsafe, raises: [].} = Moment.high - 1.nanoseconds, Timeout)
      d.start(Go)
      waitFor d.stop(graceMs = int.high)
      waitFor d.stop(grace = InfiniteDuration - 1.nanoseconds)

      # 2. stopAt future remains cancellable after target state entry even when teardown blocks.
      let blocker = Future[void].Raising([CancelledError]).init("stopAt-cancel")
      let entered = Future[void].Raising([CancelledError]).init("stopAt-entered")
      let c2 = FlowCtx()
      let d2 = newFlow(c2)
      d2.activity = proc(
          s: FlowState
      ): Future[FlowTrigger] {.async: (raises: [CancelledError]).} =
        if s == PhaseA:
          if not entered.finished():
            entered.complete()
          await noCancel blocker
          return Next
        return Go
      d2.start(Go)
      waitFor entered.wait(2.seconds)
      let sf = d2.stopAt(PhaseB)
      d2.post(Next)
      check d2.state == PhaseB
      waitFor sleepAsync(ZeroDuration)
      check not sf.finished()
      check waitFor sf.cancelAndWait().withTimeout(2.seconds)
      check sf.cancelled()
      blocker.complete()
      check waitFor d2.stop().withTimeout(2.seconds)

      # 3. Re-entrant settle livelock (activity calling d.start() and returning nil) hits jobLimit.
      let sched = FsmScheduler.new(limit = 8)
      let c3 = FlowCtx()
      let d3 = newFlow(c3, sched)
      d3.activity = proc(
          s: FlowState
      ): Future[FlowTrigger].Raising([CancelledError]) {.gcsafe, raises: [].} =
        d3.start()
        nil
      expect AssertionDefect:
        d3.start(Go)

      # 4. Non-positive scheduler limits are rejected cleanly instead of overflowing drain.
      expect AssertionDefect:
        discard FsmScheduler.new(limit = int.low)
      expect AssertionDefect:
        discard FsmScheduler.new(limit = 0)

      # 5. Deferred onStop still runs if a Defect escapes onStep after stop().
      var stopLog: seq[string]
      let c5 = FlowCtx()
      let d5 = newFlow(c5)
      d5.onStop = proc() {.gcsafe, raises: [].} =
        stopLog.add("onStop")
      d5.onResume = proc() {.gcsafe, raises: [].} =
        stopLog.add("onResume")
      d5.onStep = proc(ev: FlowTrigger, fired: FsmFiredTransition[FlowState, FlowTrigger, FsmNoGuard, FlowEffect]) {.gcsafe, raises: [].} =
        if ev == Go:
          discard d5.beginStop()
          raiseAssert "boom-in-onStep"
      d5.start()
      var caught = false
      try:
        d5.post(Go)
      except AssertionDefect:
        caught = true
      check:
        caught
        not d5.isRunning
        stopLog == @["onStop"]
      d5.start()
      check stopLog == @["onStop", "onResume"]
      waitFor d5.stop()
    run()

  test "after/at set-and-single parity, nil deadline check, onStopState/onResumeState, type aliases, and stale startEventJob":
    # 1. Type aliases emitted by `drive flow(...)`
    check:
      FlowDriver is FsmDriver[FlowState, FlowTrigger, FsmNoGuard, FlowEffect, FlowCtx, FlowTrigger]
      FlowFired is FsmFiredTransition[FlowState, FlowTrigger, FsmNoGuard, FlowEffect]

    # 2. Regression: `at` and `atRegion` previously stored a nil deadline callback
    #    without validation and crashed later inside `settle`/`openRegionVisit` with
    #    a NilAccessDefect when the state or region was eventually entered.
    let cNil = FlowCtx()
    let dNil = newFsmDriver(flow, cNil, FlowTrigger)
    expect AssertionDefect:
      dNil.at(PhaseA, nil, Timeout)
    expect AssertionDefect:
      dNil.at({PhaseA, PhaseB}, nil, Timeout)
    expect AssertionDefect:
      dNil.atRegion("work", nil, Timeout)

    # 3. `after` set overload & `at` single-state overload + cycle-free `onStopState`/`onResumeState`
    #    (avoids capturing `driver` inside onStop/onResume closures under `--mm:arc`).
    proc runParity() =
      let c = FlowCtx()
      let d = newFsmDriver(flow, c, FlowTrigger)
      var stoppedStates, resumedStates: seq[FlowState]
      d.onStopState = proc(st: FlowState) {.gcsafe, raises: [].} =
        stoppedStates.add(st)
      d.onResumeState = proc(st: FlowState) {.gcsafe, raises: [].} =
        resumedStates.add(st)
      d.after({PhaseA, PhaseB}, ZeroDuration, Timeout)
      d.at(Idle, proc(): Moment {.gcsafe, raises: [].} = Moment.high, Go)
      d.start(Go)
      check d.state == PhaseA
      waitFor d.stop()
      check stoppedStates == @[PhaseA]
      d.start()
      check resumedStates == @[PhaseA]
      waitFor d.waitFinal().wait(2.seconds)
      check d.state == Done
    runParity()

    # 4. Regression: `startEventJob` previously decremented `d.pendingStartEvents`
    #    BEFORE checking `d.startGen != gen`, so a stale gen-1 startEventJob could
    #    steal the pendingStartEvents count belonging to a restarted gen-2 driver
    #    and break FIFO ordering of subsequent `post` calls during start cascades.
    proc runStaleStartEvent() =
      let sched = FsmScheduler.new()
      let cA = FlowCtx()
      let cB = FlowCtx()
      let dA = newFsmDriver(flow, cA, FlowTrigger, scheduler = sched)
      let dB = newFsmDriver(flow, cB, FlowTrigger, scheduler = sched)
      var bDrops: seq[FlowTrigger]
      var bSteps: seq[(FlowTrigger, FlowState)]
      dB.onDrop = proc(ev: FlowTrigger) {.gcsafe, raises: [].} =
        bDrops.add(ev)
      dB.onStep = proc(ev: FlowTrigger, fired: FlowFired) {.gcsafe, raises: [].} =
        bSteps.add((ev, fired.target))
      var restarted = false
      dA.onStep = proc(ev: FlowTrigger, fired: FlowFired) {.gcsafe, raises: [].} =
        if not restarted:
          restarted = true
          discard dB.beginStop()
          dB.start(Go)
          dB.post(Next)
      # Start dB with stale Timeout (gen 1) and dA with Go inside a single cascade:
      # dB's gen-1 startEventJob is invalidated when dA's step restarts dB (gen 2),
      # and dB must process gen-2 Go followed by Next in order.
      sched.cascade:
        dA.start(Go)
        dB.start(Timeout)
      check:
        bDrops == @[FlowTrigger.Timeout]
        bSteps == @[(Go, PhaseA), (Next, PhaseB)]
        dB.state == PhaseB
      waitFor dA.stop()
      waitFor dB.stop()
    runStaleStartEvent()

    # 5. Regression: fireOnStop must snapshot stopped state and suppress onStopState
    #    if onStop restarts the driver (matching resume's d.running guard for onResumeState).
    proc runOnStopRestarts() =
      let c = FlowCtx()
      let d = newFsmDriver(flow, c, FlowTrigger)
      var stopStates: seq[FlowState]
      var restarted = false
      d.onStop = proc() {.gcsafe, raises: [].} =
        if not restarted:
          restarted = true
          d.start()
      d.onStopState = proc(st: FlowState) {.gcsafe, raises: [].} =
        stopStates.add(st)
      d.start(Go)
      waitFor d.stop()
      check:
        d.isRunning
        stopStates.len == 0
      waitFor d.stop()
      check stopStates == @[PhaseA]
    runOnStopRestarts()
