## Chronos driver tests: lifecycle (`FsmDriverPhase`, `start`, `pause`, `resume`,
## `restore`, `pauseAt`, `waitFinal`, `close`), state and group timers, `FsmHandoffMode`
## (Sequential vs Concurrent), `onInvalidEvent` contract safety, `onAbort`,
## `onDrop`, `onStep`, shared `FsmScheduler` cascades & livelock limits.

import std/[importutils, random, sequtils, strutils, unittest]
import fefsm, fefsm/fsm_driver
from fefsm/fsm_composition import initCircuit, addPart, addWire, verified
from fefsm/private/scheduler import
  abortGen, countStep, inStart, lostStartGen, postExternal, postInternal, postSettle,
  postStart

machine flow:
  initial Idle / {Boot}
  final Done
  ambient Reset
  effects Boot, RegIn, RegOut, S1In, S1Out, Note

  group work = {PhaseA, PhaseB}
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

  onPause = c.log.add("pause")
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

# This builder is `unchecked`: without `fallback`, `Poll` in `Waiting` has no row
# when `Ready` does not hold, so `verify` has a finding. The state accepts the
# trigger of its own activity and no transition fires.
machine unchecked gapped(fallback: bool):
  initial Waiting
  final Done
  guards Ready
  effects Count
  Waiting -- Poll[Ready] --> Done
  if fallback:
    Waiting -- Poll --> Waiting
  Waiting -- Retry --> Waiting
  Waiting -- Nudge / {Count}
  triggers Waiting, {Poll, Retry, Nudge}

type GapCtx = ref object
  ready: bool
  runs: int
  nudges: int
  unhandledSeen: int
  script: seq[GappedTrigger]

proc runScript(c: GapCtx): Future[GappedTrigger] {.async: (raises: [CancelledError]).} =
  ## Returns the next trigger of the script at once. With no script left, it
  ## waits until the driver cancels it.
  inc c.runs
  if c.script.len == 0:
    await Future[void].Raising([CancelledError]).init("gap.idle")
  result = c.script[0]
  c.script.delete(0)

drive GappedMachine(c: GapCtx):
  guard Ready = c.ready
  effect Count = inc c.nudges
  activity Waiting = c.runScript()
  unhandled:
    inc c.unhandledSeen

# An effect that pauses and resumes its own driver inside a step.
machine bounce:
  initial Up
  effects Restart
  Up -- Kick / {Restart} --> Down
  Down -- Kick --> Up
  triggers Up, Kick
  triggers Down, Kick

type BounceCtx = ref object
  d: FsmDriver[BounceState, BounceTrigger, FsmNoGuard, BounceEffect, BounceCtx, BounceTrigger]
  restarts: int
  pauseAgain: bool

proc runEffect(c: BounceCtx, e: BounceEffect) {.gcsafe, raises: [].} =
  case e
  of Restart:
    discard c.d.pause()
    for _ in 0 ..< c.restarts:
      c.d.resume()
    if c.pauseAgain:
      discard c.d.pause()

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
    let pauseFut = d.pause() # A final driver still waits for its cancelled activities.
    waitFor sleepAsync(ZeroDuration)
    check not pauseFut.finished()
    cleanupGate.complete()
    check waitFor pauseFut.withTimeout(2.seconds)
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
        d.unhandledEvents == 0
        c.invalidSeen == @[(PhaseA, Reset)]
      # External events still work normally!
      d.post(Timeout)
      check d.state == Done
    run()

  test "a group timer survives transitions inside the group and cancels on exit":
    let c = FlowCtx()
    let d = newFlow(c)
    d.activity = nil # drive transitions manually
    var groupOpens = 0
    d.atGroup(
      "work",
      proc(): Moment {.gcsafe, raises: [].} =
        inc groupOpens
        Moment.high,
      Timeout,
    )
    d.afterGroup("work", ZeroDuration, Timeout)
    d.start(Go)
    check:
      d.state == PhaseA
      groupOpens == 1
    # Bounce PhaseA -> PhaseB -> PhaseA; group visit & timer must NOT reset!
    d.post(Next)
    check:
      d.state == PhaseB
      groupOpens == 1
    d.post(Back)
    check:
      d.state == PhaseA
      groupOpens == 1
    # Original group timer fires Timeout -> Done!
    waitFor d.waitFinal().wait(2.seconds)
    check:
      d.state == Done
      groupOpens == 1
      c.log == @["boot", "regIn", "s1In", "s1Out", "note", "s1In", "s1Out", "regOut"]

  test "start, pause, resume, restore, and pauseAt obey exact entry/exit semantics":
    let c = FlowCtx()
    let d = newFlow(c)
    d.activity = nil
    let pauseFut = d.pauseAt(PhaseA)
    d.start(Go)
    waitFor pauseFut.wait(2.seconds)
    check:
      d.phase == Paused and d.isPaused and not d.isRunning
      d.state == PhaseA
      c.log == @["boot", "regIn", "s1In", "pause"]

    # Resume runs onResume with NO entry effects.
    c.log.setLen(0)
    d.resume()
    check:
      d.isRunning
      c.log == @["resume"]

    # A restored driver is paused in the saved state: no boot, no entry effects.
    let c2 = FlowCtx()
    let d2 = newFlow(c2).restore(PhaseB)
    d2.activity = nil
    check d2.phase == Paused
    d2.resume()
    check:
      d2.state == PhaseB
      c2.log == @["resume"]
    waitFor d2.pause()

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
      waitFor d.pause()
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
        d.unhandledEvents == 0
        c.drops == @[Go, Reset]
    run()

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

      sched.cascade do ():
        da.start(BootATrigger.Launch)
        db.start()

      check:
        da.state == BootAState.Done
        db.state == BootBState.Ready
        db.dropped == 0
        # Start effect Signal wired to db (after db started!) BEFORE A's Launch ran!
        log.entries == @["A:signal", "B:wake", "A:launch"]
    run()

  test "a final state ends the run without onPause or onResume":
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
          sawFinalAtFinal = d.isFinal and d.phase == Final
          # Even a re-entrant pause() inside onStep on a final transition must not fire onPause!
          discard d.pause()
      d.start(Go)
      waitFor actAStarted.wait(2.seconds)
      d.post(Timeout) # cancels PhaseA and transitions straight to Done
      check:
        d.isFinal
        not d.isRunning
        sawFinalAtFinal
        not sawRunningAtFinal
        "pause" notin c.log

      # Typical `finally: await d.pause()` still awaits cancelled activities without firing onPause!
      let pauseFut = d.pause()
      waitFor cancelStarted.wait(2.seconds)
      waitFor sleepAsync(ZeroDuration)
      check not pauseFut.finished()
      cleanupGate.complete()
      check waitFor pauseFut.withTimeout(2.seconds)
      check:
        d.phase == Final
        "actA:cancel-end" in c.log
        "pause" notin c.log

      # No start and no resume, with an event or without one, runs a final driver.
      let dropsBefore = d.dropped
      d.start()
      d.resume()
      check d.phase == Final and d.dropped == dropsBefore
      d.start(Reset)
      d.resume(Reset)
      check:
        d.phase == Final
        d.dropped == dropsBefore + 2
        "resume" notin c.log

      # Restoring directly into a final state also keeps isRunning == false and skips onResume.
      let c2 = FlowCtx()
      let d2 = newFlow(c2).restore(Done)
      check d2.isFinal and d2.phase == Final
      d2.resume()
      check:
        not d2.isRunning
        "resume" notin c2.log
    run()

  test "onStep re-entrancy (pause+resume and post under pauseAt) preserves the visits":
    proc run() =
      # Case 1: onStep pauses and immediately resumes when entering PhaseB.
      let actAStarted = Future[void].Raising([CancelledError]).init("reent.actA")
      let c1 = FlowCtx(actAStarted: actAStarted)
      let d1 = newFlow(c1)
      var toggled = false
      d1.onStep = proc(ev: FlowTrigger, f: FsmFiredTransition[FlowState, FlowTrigger, FsmNoGuard, FlowEffect]) {.gcsafe, raises: [].} =
        if f.handled and f.target == PhaseB and not toggled:
          toggled = true
          discard d1.pause()
          d1.resume()
      d1.start(Go)
      waitFor actAStarted.wait(2.seconds)
      d1.post(Next)
      waitFor d1.waitFinal().wait(2.seconds)
      check:
        d1.state == Done
        d1.isFinal
        not d1.isRunning
        "pause" in c1.log
        "resume" in c1.log
        "actB:start" in c1.log

      # Case 2: pauseAt(PhaseA) pauses cleanly even if onStep posts Next synchronously.
      let c2 = FlowCtx()
      let d2 = newFlow(c2)
      d2.activity = nil
      d2.onStep = proc(ev: FlowTrigger, f: FsmFiredTransition[FlowState, FlowTrigger, FsmNoGuard, FlowEffect]) {.gcsafe, raises: [].} =
        if f.handled and f.target == PhaseA:
          d2.post(Next)
      let pauseFut = d2.pauseAt(PhaseA)
      d2.start(Go)
      waitFor pauseFut.wait(2.seconds)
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
      waitFor d.pause()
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
      db.onResume = proc(state: BootBState) {.gcsafe, raises: [].} =
        log.entries.add("B:resume " & $state)
        da.post(BootATrigger.Launch)

      sched.cascade do ():
        if freshFirst:
          da.start()
          db.resume()
        else:
          db.resume()
          da.start()

      check:
        da.state == BootAState.Done
        db.state == BootBState.Ready
        da.dropped == 0
        db.dropped == 0
        "B:resume Off" in log.entries

    runOrder(freshFirst = true)
    runOrder(freshFirst = false)

  test "adversarial randomized Sequential schedules maintain zero overlap and clean teardown":
    proc run() =
      var rng = initRand(20261209)
      for iter in 0 ..< 80:
        let c = FlowCtx(cleanupTicks: rng.rand(1 .. 3))
        let d = newFlow(c, handoff = FsmHandoffMode.Sequential)
        d.after(PhaseA, ZeroDuration, Next)
        d.afterGroup("work", ZeroDuration, Timeout)
        d.start(Go)
        var pauseFut: Future[void].Raising([CancelledError])
        for _ in 0 ..< 6:
          case rng.rand(0 .. 7)
          of 0: d.post(Next)
          of 1: d.post(Back)
          of 2: d.post(Reset)
          of 3: discard d.pause()
          of 4: d.resume()
          of 5: d.resume(Next)
          of 6:
            if pauseFut.isNil:
              pauseFut = d.pauseAt(PhaseB)
            else:
              pauseFut.cancelSoon()
              pauseFut = nil
          else:
            for _ in 0 ..< rng.rand(1 .. 2):
              waitFor sleepAsync(ZeroDuration)
          check c.maxConcurrent <= 1
        waitFor d.pause()
        check:
          c.maxConcurrent <= 1
          c.activeActivities == 0
          not d.isRunning
        check d.phase in {Paused, Final}
        if d.isFinal:
          d.resume()
          check d.phase == Final
    run()

  test "driver lifecycle retains flat memory across repeated cycles":
    when defined(gcOrc) or defined(gcArc):
      # Exercises driver + cancelled non-async activity future + cancelled
      # state/group timers + completed activity, 200 drivers for each batch.
      #
      # A closure captures a local of a loop body by reference, and the closures
      # of all iterations share one environment. `closureScope` gives each
      # iteration an environment of its own, so each pause hook holds the driver
      # of its own iteration. The hooks of the cancelled drivers run after the
      # loop, which shows it: with one shared environment each of them would
      # write to the context of the last iteration.
      #
      # Under ORC the hook captures its driver, so each driver is in a cycle
      # that the cycle collector must free. ARC has no cycle collector, so there
      # the hook captures only the context, which makes no cycle.
      var ownPauses = 0
      proc runBatch() =
        var cancelled: seq[FlowDriver]
        for i in 0 ..< 200:
          closureScope:
            let c = FlowCtx()
            let d = newFlow(c)
            d.after(PhaseA, 5.seconds, Next)
            d.afterGroup("work", 5.seconds, Timeout)
            when defined(gcOrc):
              d.onPause = proc(st: FlowState) {.gcsafe, raises: [].} =
                d.ctx.log.add("soak:pause " & $d.state)
            else:
              d.onPause = proc(st: FlowState) {.gcsafe, raises: [].} =
                c.log.add("soak:pause " & $st)
            if (i and 1) == 0:
              # Cancelled activity path (using a plain Future to isolate FsmDriver from
              # Chronos's own cancelled `{.async.}` closure-iterator allocation).
              d.activity = proc(s: FlowState): Future[FlowTrigger].Raising([CancelledError]) {.closure, gcsafe, raises: [].} =
                if s == PhaseA:
                  Future[FlowTrigger].Raising([CancelledError]).init("soak.act")
                else:
                  nil
              d.start(Go)
              cancelled.add(d)
            else:
              # Completed activity path reaching final state Done.
              let gate = Future[void].Raising([CancelledError]).init("soak.gate")
              c.externalGate = gate
              d.start(Go)
              gate.complete()
              waitFor d.waitFinal().wait(2.seconds)
              waitFor d.pause()
        for d in cancelled:
          waitFor d.pause()
          if d.ctx.log.count("soak:pause PhaseA") == 1:
            inc ownPauses

      var mems: array[3, int]
      for b in 0 .. 2:
        runBatch()
        GC_fullCollect()
        mems[b] = getOccupiedMem()
      # Each batch cancels 100 drivers, and the hook of each one wrote to the
      # context of its own driver.
      check ownPauses == 300
      # Steady-state growth between batch 2 and batch 3 must stay bounded (near zero).
      check mems[2] - mems[1] < 64_000

  test "resume(ev) on a restored driver runs onResume and the event in one cascade":
    proc run() =
      let c = FlowCtx()
      let d = newFlow(c)
      var order: seq[string]
      d.activity = proc(s: FlowState): Future[FlowTrigger].Raising([CancelledError]) {.closure, gcsafe, raises: [].} =
        order.add("act:" & $s)
        Future[FlowTrigger].Raising([CancelledError]).init("never")
      d.onResume = proc(st: FlowState) {.gcsafe, raises: [].} =
        order.add("resume:" & $st)
        d.post(Next)
      d.onStep = proc(ev: FlowTrigger, fired: FsmFiredTransition[FlowState, FlowTrigger, FsmNoGuard, FlowEffect]) {.gcsafe, raises: [].} =
        order.add("step:" & $ev & "->" & $fired.target)
      discard d.restore(PhaseA)
      d.resume(Finish)
      # onResume runs inside scheduler -> Next moves PhaseA->PhaseB BEFORE resume's Finish moves PhaseB->Done -> visit never opens in PhaseA!
      check:
        d.state == Done
        order == @["resume:PhaseA", "step:Next->PhaseB", "step:Finish->Done"]
      waitFor d.pause()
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
          sched.cascade do ():
            d2.start()
            d2.post(Go)
      d1.start(Go)
      check:
        d2.state == PhaseA
        c2.log == @["boot", "regIn", "s1In", "actA:start"]
        order == @["d1:nested", "d2:Go->PhaseA"]
      waitFor d1.pause()
      waitFor d2.pause()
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

  test "a pause takes a queued start or resume back and calls no hook for it":
    proc run() =
      let sched = FsmScheduler.new()
      let c = FlowCtx()
      let d = newFlow(c, scheduler = sched)
      sched.cascade do ():
        d.start()
        doAssert d.phase == Starting and not d.isRunning
        let visit = d.snapshot.visit
        discard d.pause()
        doAssert d.phase == Fresh and d.snapshot.visit == visit
      # The start transition did not run, so there is nothing to pause or resume.
      check d.phase == Fresh and c.log.len == 0
      d.resume()
      check d.phase == Fresh and c.log.len == 0
      # The start that was taken back runs now, with its effects.
      d.start()
      check d.isRunning and c.log == @["boot"]
      waitFor d.close()

      # Restored driver: resume + pause + resume inside one cascade runs onResume once.
      let c2 = FlowCtx()
      let d2 = newFlow(c2, scheduler = sched).restore(PhaseA)
      d2.activity = nil
      sched.cascade do ():
        d2.resume()
        discard d2.pause()
        doAssert d2.phase == Paused
        d2.start() # A paused driver has begun, so this does nothing.
        doAssert d2.phase == Paused
        d2.resume()
      check c2.log == @["resume"] and d2.isRunning
      waitFor d2.pause()
      check c2.log == @["resume", "pause"]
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
      waitFor d.pause()
    run()

  test "FsmScheduler handles limit = int.high without overflow and large start batches without false livelock":
    proc run() =
      # limit = int.high must not overflow s.limit * 4 or wedge s.busy.
      let bigSched = FsmScheduler.new(limit = int.high)
      let cBig = FlowCtx()
      let dBig = newFlow(cBig, scheduler = bigSched)
      dBig.start(Go)
      check dBig.state == PhaseA
      waitFor dBig.pause()

      # Starting 80 drivers in one cascade with limit = 8 (jobLimit = 64) must NOT trigger false livelock!
      let batchSched = FsmScheduler.new(limit = 8)
      var drivers: seq[FsmDriver[FlowState, FlowTrigger, FsmNoGuard, FlowEffect, FlowCtx, FlowTrigger]]
      batchSched.cascade do ():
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
        waitFor drv.pause()
    run()

  test "a start or a resume that a defect cut off leaves the driver where it was":
    proc run() =
      let sched = FsmScheduler.new()
      let c1 = FlowCtx()
      let d1 = newFlow(c1, scheduler = sched).restore(Idle)
      d1.activity = nil
      d1.onResume = proc(state: FlowState) {.gcsafe, raises: [].} =
        raiseAssert "simulated start-phase defect"
      let c2 = FlowCtx()
      let d2 = newFlow(c2, scheduler = sched) # fresh: will lose its start!
      d2.activity = nil
      let c3 = FlowCtx()
      let d3 = newFlow(c3, scheduler = sched).restore(PhaseA) # restored: will lose its resume!
      d3.activity = nil

      expect AssertionDefect:
        sched.cascade do ():
          d1.resume()
          d2.start()
          d3.resume()
      # Neither d2 nor d3 ran its job before d1 aborted the cascade.
      check:
        c2.log.len == 0 and c3.log.len == 0
        d2.phase == Fresh and not d2.isRunning
        d3.phase == Paused and d3.isPaused
        d3.snapshot.phase == Paused

      # d2 starts with start(Go): it runs boot AND steps Go -> PhaseA!
      d2.start(Go)
      check:
        d2.state == PhaseA
        "boot" in c2.log

      # d3 does not start, and it resumes: onResume runs, and later onPause!
      d3.start()
      check d3.phase == Paused
      d3.resume()
      check "resume" in c3.log
      waitFor d3.pause()
      check "pause" in c3.log
      waitFor d1.pause()
      waitFor d2.pause()
    run()

  test "start(event) during pending cascade start runs after boot, and pause() in a final state calls no onPause":
    proc run() =
      # 1. Calling d.start() then d.start(Go) inside one cascade: the driver is Starting.
      #    Go must be queued AFTER Boot (never double-booting and never running before start)!
      let sched = FsmScheduler.new()
      let c = FlowCtx()
      let d = newFlow(c, scheduler = sched)
      d.activity = nil
      sched.cascade do ():
        d.start()
        d.start(Go)
      check:
        d.state == PhaseA
        c.log == @["boot", "regIn", "s1In"]
      waitFor d.pause()

      # 2. Calling pause() from inside onStep when entering a final state must NOT emit a
      #    spurious onPause!
      let c2 = FlowCtx()
      let d2 = newFlow(c2)
      d2.activity = nil
      var pauseFut: Future[void].Raising([])
      d2.onStep = proc(ev: FlowTrigger, f: FsmFiredTransition[FlowState, FlowTrigger, FsmNoGuard, FlowEffect]) {.gcsafe, raises: [].} =
        if f.target == Done:
          pauseFut = d2.pause()
      d2.start(Go)
      d2.post(Next)
      d2.post(Finish)
      check not pauseFut.isNil
      check waitFor pauseFut.withTimeout(2.seconds)
      check:
        d2.state == Done
        d2.isFinal
        not d2.isRunning
        "pause" notin c2.log
    run()

  test "a start(event) that was taken back drops its event, onStep start+post stays FIFO, restore validates state, and at/InfiniteDuration/group-exit work":
    proc run() =
      # 1. d.start(Go); pause(); d.start() in one cascade must drop the cancelled Go!
      let sched1 = FsmScheduler.new()
      let c1 = FlowCtx()
      let d1 = newFlow(c1, scheduler = sched1)
      d1.activity = nil
      var dropped1: seq[FlowTrigger]
      d1.onDrop = proc(ev: FlowTrigger) {.gcsafe, raises: [].} =
        dropped1.add(ev)
      sched1.cascade do ():
        d1.start(Go)
        discard d1.pause()
        d1.start()
      check:
        c1.log == @["boot"] and d1.isRunning
        d1.state == Idle
        dropped1 == @[Go]
      waitFor d1.pause()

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
      waitFor d2a.pause()
      waitFor d2b.pause()

      # 3. restore rejects a state omitted by the active machine configuration.
      let omitM = FsmMachine[FlowState, FlowTrigger, FsmNoGuard, FlowEffect].build(
        initial = FlowState.Idle, final = {FlowState.Done}
      ):
        Idle -- Go --> Done
        triggers Idle, Go
      let dOmit = newFsmDriver(omitM, FlowCtx(), FlowTrigger)
      expect AssertionDefect:
        discard dOmit.restore(PhaseB)

      # 4. `at` and `atGroup` deadlines fire cleanly, and InfiniteDuration / Moment.high disable timers safely.
      let cAt = FlowCtx()
      let dAt = newFlow(cAt)
      dAt.activity = nil
      dAt.after(FlowState.Idle, InfiniteDuration, Go)
      dAt.at({FlowState.Idle}, proc(): Moment {.gcsafe, raises: [].} = Moment.high, Go)
      dAt.at({FlowState.Idle}, proc(): Moment {.gcsafe, raises: [].} = Moment.now() + 8.milliseconds, Go)
      dAt.atGroup("work", proc(): Moment {.gcsafe, raises: [].} = Moment.now() + 10.milliseconds, Timeout)
      dAt.start()
      waitFor dAt.waitFinal().wait(2.seconds)
      check dAt.state == FlowState.Done

      # 5. A group timer cancels cleanly when exiting the group into a non-final state (Idle).
      let cReg = FlowCtx()
      let dReg = newFlow(cReg)
      dReg.activity = nil
      var regSteps: seq[FlowTrigger]
      dReg.onStep = proc(ev: FlowTrigger, f: FlowFired) {.gcsafe, raises: [].} =
        regSteps.add(ev)
      var regVisits = 0
      # Visit 1 arms an immediate group timer; visit 2 disables it so only an uncancelled visit-1 timer could fire Timeout.
      dReg.atGroup(
        "work",
        proc(): Moment {.gcsafe, raises: [].} =
          inc regVisits
          if regVisits == 1: Moment.now() else: Moment.high,
        Timeout,
      )
      dReg.start(Go)
      check dReg.state == PhaseA
      dReg.post(Reset) # Leaves group `work` to non-final `Idle`, cancelling visit-1 timer!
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
      waitFor dReg.pause()

      # Also verify afterGroup cancels cleanly on exit to non-final Idle.
      let cReg2 = FlowCtx()
      let dReg2 = newFlow(cReg2)
      dReg2.activity = nil
      var regSteps2: seq[FlowTrigger]
      dReg2.onStep = proc(ev: FlowTrigger, f: FlowFired) {.gcsafe, raises: [].} =
        regSteps2.add(ev)
      dReg2.afterGroup("work", ZeroDuration, Timeout)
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
      waitFor dReg2.pause()

      # 6. A lost start can be retried inside `cascade:`, `onResume` start+post stays FIFO,
      #    and `pauseAt` cancels when reaching final state!
      let sched6 = FsmScheduler.new()
      let cFail = FlowCtx()
      let dFail = newFlow(cFail, scheduler = sched6).restore(FlowState.Idle)
      dFail.activity = nil
      dFail.onResume = proc(state: FlowState) {.gcsafe, raises: [].} =
        raiseAssert "abort start phase"
      let cLost = FlowCtx()
      let dLost = newFlow(cLost, scheduler = sched6)
      dLost.activity = nil
      expect AssertionDefect:
        sched6.cascade do ():
          dFail.resume()
          dLost.start()
      check cLost.log.len == 0
      # Retry inside `cascade:` — must still boot dLost!
      sched6.cascade do ():
        dLost.start(Go)
      check:
        dLost.state == PhaseA
        "boot" in cLost.log
      waitFor dFail.pause()
      waitFor dLost.pause()

      # Calling b.start(Go); b.post(Next) inside onResume (inStart == true) keeps FIFO order!
      let sched7 = FsmScheduler.new()
      let cResA = FlowCtx()
      let dResA = newFlow(cResA, scheduler = sched7).restore(FlowState.Idle)
      dResA.activity = nil
      let cResB = FlowCtx()
      let dResB = newFlow(cResB, scheduler = sched7)
      dResB.activity = nil
      dResA.onResume = proc(state: FlowState) {.gcsafe, raises: [].} =
        dResB.start(Go)
        dResB.post(Next)
      dResA.resume()
      check:
        dResB.state == PhaseB
        cResB.log == @["boot", "regIn", "s1In", "s1Out", "note"]
      waitFor dResA.pause()
      waitFor dResB.pause()

      # pauseAt future cancels with CancelledError when driver enters a final state first!
      let cFin = FlowCtx()
      let dFin = newFlow(cFin)
      dFin.activity = nil
      let waitPause = dFin.pauseAt(PhaseB)
      dFin.start(Go)
      dFin.post(Timeout) # PhaseA -> Done (final), never visits PhaseB!
      expect CancelledError:
        waitFor waitPause
      check dFin.isFinal
    run()

  test "bounded pause(grace) does not hang on an uncooperative noCancel activity":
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
      check waitFor d.pause(grace = 20.milliseconds).withTimeout(2.seconds)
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

      # Zero grace returns without waiting for the stuck activity.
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
      check waitFor d2.pause(grace = ZeroDuration).withTimeout(2.seconds)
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
      let sf3 = d3.pause(grace = 60.seconds)
      waitFor sleepAsync(ZeroDuration)
      check not sf3.finished()
      blocker3.complete()
      check waitFor sf3.withTimeout(2.seconds)
      check not d3.isRunning
    run()

  test "overflow-safe timers/grace, post-entry pauseAt cancel, settle livelock guard, and scheduler int.low":
    proc run() =
      # 1. Near-InfiniteDuration / near-Moment.high do not raise OverflowDefect.
      let c = FlowCtx()
      let d = newFlow(c)
      d.after(PhaseA, InfiniteDuration - 1.nanoseconds, Next)
      d.afterGroup("work", days(106_751), Timeout)
      d.at({PhaseA}, proc(): Moment {.gcsafe, raises: [].} = Moment.high - 1.nanoseconds, Next)
      d.atGroup("work", proc(): Moment {.gcsafe, raises: [].} = Moment.high - 1.nanoseconds, Timeout)
      d.start(Go)
      waitFor d.pause(grace = InfiniteDuration - 1.nanoseconds)

      # 2. pauseAt future remains cancellable after target state entry even when teardown blocks.
      let blocker = Future[void].Raising([CancelledError]).init("pauseAt-cancel")
      let entered = Future[void].Raising([CancelledError]).init("pauseAt-entered")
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
      let sf = d2.pauseAt(PhaseB)
      d2.post(Next)
      check d2.state == PhaseB
      waitFor sleepAsync(ZeroDuration)
      check not sf.finished()
      check waitFor sf.cancelAndWait().withTimeout(2.seconds)
      check sf.cancelled()
      blocker.complete()
      check waitFor d2.pause().withTimeout(2.seconds)

      # 3. Re-entrant settle livelock (activity calling d.start() and returning nil) hits jobLimit
      #    and pauses the spinning driver cleanly instead of crashing in recovery.
      let sched = FsmScheduler.new(limit = 8)
      let c3 = FlowCtx()
      let d3 = newFlow(c3, sched)
      d3.activity = proc(
          s: FlowState
      ): Future[FlowTrigger].Raising([CancelledError]) {.gcsafe, raises: [].} =
        d3.start()
        nil
      d3.start(Go)
      check:
        sched.livelocks == 1
        d3.isPaused and not d3.snapshot.activityActive
      waitFor d3.close()

      # 4. Non-positive scheduler limits are rejected cleanly instead of overflowing drain.
      expect AssertionDefect:
        discard FsmScheduler.new(limit = int.low)
      expect AssertionDefect:
        discard FsmScheduler.new(limit = 0)

      # 5. A deferred onPause still runs if a Defect escapes onStep after pause().
      var pauseLog: seq[string]
      let c5 = FlowCtx()
      let d5 = newFlow(c5)
      d5.onPause = proc(state: FlowState) {.gcsafe, raises: [].} =
        pauseLog.add("onPause " & $state)
      d5.onResume = proc(state: FlowState) {.gcsafe, raises: [].} =
        pauseLog.add("onResume " & $state)
      d5.onStep = proc(ev: FlowTrigger, fired: FsmFiredTransition[FlowState, FlowTrigger, FsmNoGuard, FlowEffect]) {.gcsafe, raises: [].} =
        if ev == Go:
          discard d5.pause()
          raiseAssert "boom-in-onStep"
      d5.start()
      var caught = false
      try:
        d5.post(Go)
      except AssertionDefect:
        caught = true
      check:
        caught
        d5.isPaused
        pauseLog == @["onPause PhaseA"]
      d5.resume()
      check pauseLog == @["onPause PhaseA", "onResume PhaseA"]
      waitFor d5.pause()
    run()

  test "after/at set-and-single parity, nil deadline check, hook states, type aliases, and a stale start event":
    # 1. Type aliases emitted by `drive flow(...)`
    check:
      FlowDriver is FsmDriver[FlowState, FlowTrigger, FsmNoGuard, FlowEffect, FlowCtx, FlowTrigger]
      FlowFired is FsmFiredTransition[FlowState, FlowTrigger, FsmNoGuard, FlowEffect]

    # 2. Regression: `at` and `atGroup` previously stored a nil deadline callback
    #    without validation and crashed later inside `settle` with a
    #    NilAccessDefect when the state or group was eventually entered.
    let cNil = FlowCtx()
    let dNil = newFsmDriver(flow, cNil, FlowTrigger)
    expect AssertionDefect:
      dNil.at(PhaseA, nil, Timeout)
    expect AssertionDefect:
      dNil.at({PhaseA, PhaseB}, nil, Timeout)
    expect AssertionDefect:
      dNil.atGroup("work", nil, Timeout)

    # 3. `after` set overload & `at` single-state overload. The hooks get the state, so
    #    their closures need no capture of the driver under `--mm:arc`.
    proc runParity() =
      let c = FlowCtx()
      let d = newFsmDriver(flow, c, FlowTrigger)
      var pausedStates, resumedStates: seq[FlowState]
      d.onPause = proc(st: FlowState) {.gcsafe, raises: [].} =
        pausedStates.add(st)
      d.onResume = proc(st: FlowState) {.gcsafe, raises: [].} =
        resumedStates.add(st)
      d.after({PhaseA, PhaseB}, ZeroDuration, Timeout)
      d.at(Idle, proc(): Moment {.gcsafe, raises: [].} = Moment.high, Go)
      d.start(Go)
      check d.state == PhaseA
      waitFor d.pause()
      check pausedStates == @[PhaseA]
      d.resume()
      check resumedStates == @[PhaseA]
      waitFor d.waitFinal().wait(2.seconds)
      check d.state == Done
    runParity()

    # 4. Regression: an event of an older start must not take the place of an event of
    #    the newer one in the count that keeps `post` behind the start events.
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
          discard dB.pause()
          dB.resume(Go)
          dB.post(Next)
      # Start dB with stale Timeout and dA with Go inside a single cascade: the step
      # of dA pauses and resumes dB, which takes the event of the first start back,
      # and dB must process Go followed by Next in order.
      sched.cascade do ():
        dA.start(Go)
        dB.start(Timeout)
      check:
        bDrops == @[FlowTrigger.Timeout]
        bSteps == @[(Go, PhaseA), (Next, PhaseB)]
        dB.state == PhaseB
      waitFor dA.pause()
      waitFor dB.pause()
    runStaleStartEvent()

    # 5. An `onPause` that resumes its driver.
    proc runOnPauseResumes() =
      let c = FlowCtx()
      let d = newFsmDriver(flow, c, FlowTrigger)
      var log: seq[string]
      d.onPause = proc(st: FlowState) {.gcsafe, raises: [].} =
        log.add("pause " & $st)
        if log.len == 1:
          d.resume()
      d.onResume = proc(st: FlowState) {.gcsafe, raises: [].} =
        log.add("resume " & $st)
      d.start(Go)
      waitFor d.pause()
      check d.isRunning and log == @["pause PhaseA", "resume PhaseA"]
      waitFor d.pause()
      check d.isPaused and log == @["pause PhaseA", "resume PhaseA", "pause PhaseA"]
    runOnPauseResumes()

  test "an activity whose own accepted trigger fires no transition halts for the visit":
    # Regression: the driver stepped the event as unhandled and then started
    # the activity again in the same visit. A prompt activity spun without end,
    # and each lap was a new external job, so the step limit never tripped.
    check FsmFindingKind.Unhandled in gapped(fallback = false).verify().mapIt(it.kind)
    check gapped(fallback = true).verify().len == 0

    proc run() =
      let c = GapCtx(script: @[Nudge, Poll, Poll, Poll, Poll])
      let d = newGappedMachine(gapped(fallback = false), c)
      d.start()
      for _ in 0 ..< 20:
        waitFor sleepAsync(ZeroDuration)
      check:
        # Run 1 gives Nudge: an internal transition fires, and the activity
        # starts again in the same visit, as before. Run 2 gives Poll with
        # `Ready` false: no transition fires, and the activity halts.
        c.runs == 2
        c.nudges == 1
        c.unhandledSeen == 1
        c.script == @[Poll, Poll, Poll]
        d.state == Waiting
        d.isRunning
        # The trigger is in `triggers(Waiting)`, so it is not an invalid event.
        d.invalidEvents == 0

      # An internal transition keeps the visit, and the activity stays halted.
      d.post(Nudge)
      for _ in 0 ..< 20:
        waitFor sleepAsync(ZeroDuration)
      check:
        c.runs == 2
        c.nudges == 2

      # A transition that leaves and enters the state opens a new visit, and
      # the activity runs again. It halts again on its unhandled trigger.
      d.post(Retry)
      for _ in 0 ..< 20:
        waitFor sleepAsync(ZeroDuration)
      check:
        c.runs == 3
        c.unhandledSeen == 2
        c.script == @[Poll, Poll]

      # With the guard true, the trigger of the next visit fires its transition.
      c.ready = true
      d.post(Retry)
      waitFor d.waitFinal().wait(2.seconds)
      check:
        c.runs == 4
        c.unhandledSeen == 2
        d.state == GappedState.Done
      waitFor d.pause()

    run()

    proc runHandled() =
      # A self-loop that fires on the trigger of the activity is a new visit
      # each time, and the activity starts again each time, as before.
      let c = GapCtx(script: @[Poll, Poll, Poll])
      let d = newGappedMachine(gapped(fallback = true), c)
      d.start()
      for _ in 0 ..< 20:
        waitFor sleepAsync(ZeroDuration)
      check:
        c.runs == 4
        c.unhandledSeen == 0
        c.script.len == 0
        d.state == Waiting
      waitFor d.pause()

    runHandled()

  test "a pause and a resume inside one step call onPause and then onResume":
    # The pause of a step is announced after the step, also when the step resumed
    # the driver again.
    proc run(resumes: int, pauseAgain: bool): seq[string] =
      let c = BounceCtx(restarts: resumes, pauseAgain: pauseAgain)
      let d = newFsmDriver(bounce, c, BounceTrigger)
      c.d = d
      var log: seq[string]
      d.onPause = proc(st: BounceState) {.gcsafe, raises: [].} =
        log.add("pause " & $st)
      d.onResume = proc(st: BounceState) {.gcsafe, raises: [].} =
        log.add("resume " & $st)
      d.start()
      d.post(Kick)
      check:
        d.state == Down
        d.isRunning == (resumes > 0 and not pauseAgain)
      result = log
      waitFor d.pause()
      c.d = nil

    check run(1, false) == @["pause Down", "resume Down"]
    # Two resumes in the step are one.
    check run(2, false) == @["pause Down", "resume Down"]
    # A pause alone in the step.
    check run(0, false) == @["pause Down"]
    # Pause, resume and pause in the step: the resume is taken back, so one pause
    # and no resume.
    check run(1, true) == @["pause Down"]

machine clocked:
  initial Waiting
  final Expired
  group interval = {Waiting}
  Waiting -- Elapse --> Expired
  triggers Waiting, Elapse

type ClockCtx = ref object
  stalls: seq[(ClockedState, int)]

let fixedClock = clocked
var mutableClock = clocked

drive clocked(c: ClockCtx):
  afterGroup interval, 10.seconds, Elapse
  atGroup "interval", Moment.fromNow(10.seconds), Elapse
  onHandoffStall(state, count):
    c.stalls.add((state, count))

drive fixedClock(c: ClockCtx):
  afterGroup "interval", 10.seconds, Elapse
  atGroup interval, Moment.fromNow(10.seconds), Elapse

drive mutableClock(c: ClockCtx):
  afterGroup interval, 10.seconds, Elapse
  atGroup "interval", Moment.fromNow(10.seconds), Elapse

drive ClockedMachine(c: ClockCtx):
  afterGroup "interval", 10.seconds, Elapse
  atGroup interval, Moment.fromNow(10.seconds), Elapse

type SameNameCtx = ref object

var pausedIn {.threadvar.}: seq[ClockedState]

drive ClockedMachine(s: SameNameCtx):
  onPause s:
    pausedIn.add(s)

suite "Driver diagnostics and disposal":
  test "group clauses work with every machine form, bare and in quotes":
    let ctx = ClockCtx()
    let d = newClocked(ctx)
    d.onHandoffStall(Waiting, 2)
    check ctx.stalls == @[(ClockedState.Waiting, 2)]
    for driver in [d, newFixedClock(ctx), newMutableClock(ctx), newClockedMachine(clocked, ctx)]:
      driver.start()
      check driver.snapshot.armedGroupTimers == 2
      waitFor driver.close()
      check driver.snapshot.armedGroupTimers == 0

  test "a callback parameter reusing the context name is the parameter, not the context (L5B-02)":
    pausedIn.setLen(0)
    let d = newClockedMachine(clocked, SameNameCtx())
    d.start()
    waitFor d.pause()
    check pausedIn == @[ClockedState.Waiting]
    waitFor d.close()

  test "snapshot is a value and close releases hooks, registrations and waiters":
    let c = FlowCtx()
    let d = newFlow(c)
    let initial = d.snapshot
    d.after(PhaseA, 10.seconds, Next)
    d.afterGroup("work", 10.seconds, Timeout)
    d.at(PhaseA, proc(): Moment = Moment.high, Next)
    let waiter = d.waitFinal()
    let request = d.pauseAt(PhaseB)
    d.start(Go)
    let live = d.snapshot
    check:
      initial.phase == Fresh and initial.state == Idle
      live.phase == Running and live.state == PhaseA
      live.armedTimers == 1 and live.armedGroupTimers == 1
      live.activityActive and not live.activityHalted
      live.endingActivities == 0 and live.endingTimers == 0
      ($live).startsWith("state=PhaseA phase=Running visit=")
    waitFor d.close()
    let closed = d.snapshot
    check:
      d.isClosed and closed.phase == Closed and not d.isRunning
      closed.armedTimers == 0 and closed.armedGroupTimers == 0
      not closed.activityActive and not closed.waitingHandoff
      d.activity.isNil and d.onPause.isNil and d.onResume.isNil and d.onClose.isNil
      waiter.cancelled() and request.cancelled()
      d.waitFinal().cancelled() and d.pauseAt(Idle).cancelled()
    waitFor d.close()
    d.start()
    d.resume()
    waitFor d.pause()
    discard d.restore(Done)
    d.after(PhaseA, ZeroDuration, Next)
    d.at(PhaseA, nil, Next)
    d.afterGroup("absent", ZeroDuration, Next)
    d.atGroup("absent", nil, Next)
    d.post(Next)
    check:
      d.state == PhaseA and d.snapshot.visit == closed.visit
      d.snapshot.dropped == 1 and d.phase == Closed
    d.start(Next)
    d.resume(Next)
    check d.snapshot.dropped == 3 and d.phase == Closed
    # A closed driver never enters a state again, so no `pauseAt` can complete,
    # not even for the state that it is in. `waitFinal` asks about the present.
    let finalDriver = newFlow(c).restore(Done)
    check finalDriver.pauseAt(Done).cancelled()
    waitFor finalDriver.close()
    check finalDriver.waitFinal().completed()
    # The machine ended, and the close did not change that.
    check finalDriver.isFinal and finalDriver.phase == Closed
    for state in FlowState:
      check finalDriver.pauseAt(state).cancelled()

  test "wait and withTimeout release a stuck pause or close without cancelling its result":
    for closing in [false, true]:
      for timed in [false, true]:
        let gate = Future[void].Raising([CancelledError]).init("cleanup")
        let d = newFlow(FlowCtx(cleanupGate: gate))
        d.start(Go)
        let ending = if closing: d.close(1.hours) else: d.pause()
        if timed:
          check waitFor withTimeout(ending, 50.milliseconds)
        else:
          # Chronos probes failed() and error() even for a no-raises future.
          {.push warning[User]: off.}
          waitFor ending.wait(50.milliseconds)
          {.pop.}
        check:
          ending.completed() and not gate.finished()
          not d.isRunning and d.isClosed == closing
        gate.complete()
        waitFor sleepAsync(ZeroDuration)
        waitFor d.close()

  test "close cancels a pauseAt that already reached its target":
    let gate = Future[void].Raising([CancelledError]).init("cleanup")
    let d = newFlow(FlowCtx(cleanupGate: gate))
    d.start(Go)
    let done = d.pauseAt(PhaseB)
    d.post(Next)
    check not done.finished()
    waitFor d.close(ZeroDuration)
    check done.cancelled()
    gate.complete()
    waitFor sleepAsync(ZeroDuration)

  test "sequential stall fires once without allowing overlap and is scoped to a visit":
    proc run() =
      for grace in [5.milliseconds, InfiniteDuration, InfiniteDuration - 1.nanoseconds]:
        let gate = Future[void].Raising([CancelledError]).init("cleanup")
        let c = FlowCtx(cleanupGate: gate)
        let d = newFlow(c)
        check d.handoffGrace == 30.seconds # A hook alone is enough to get a report.
        d.handoffGrace = grace
        var stalls: seq[(FlowState, int)]
        d.onHandoffStall = proc(state: FlowState, count: int) =
          stalls.add((state, count))
        d.start(Go)
        d.post(Next)
        check d.snapshot.waitingHandoff and d.snapshot.endingActivities == 1
        waitFor sleepAsync(20.milliseconds)
        if grace == 5.milliseconds:
          check stalls == @[(PhaseB, 1)]
        else:
          check stalls.len == 0
        check c.maxConcurrent == 1
        let count = stalls.len
        d.post(Back)
        waitFor d.pause(ZeroDuration)
        waitFor sleepAsync(10.milliseconds)
        check stalls.len == count and not d.snapshot.waitingHandoff
        gate.complete()
        waitFor d.close()
    run()

type
  Packet = object
    trigger: ClockedTrigger
    value: int
  Lifetime = object
    released: ptr int
  Token = ref Lifetime

proc `=destroy`(token: Lifetime) =
  if not token.released.isNil:
    inc token.released[]

proc runEffect(c: Token, e: FlowEffect) {.gcsafe, raises: [].} = discard

machine pump:
  initial Low
  final Off
  effects Tick
  group wet = {Low, High}
  Low -- Rise / {Tick} --> High
  High -- Fall --> Low
  {Low, High} -- Cut --> Off
  triggers Low, {Rise, Cut}
  triggers High, {Fall, Cut}

type
  PumpCtx = ref object
    inTick: proc() {.gcsafe, raises: [].}
    log: seq[string]
    token: Token
  PumpDriver = FsmDriver[PumpState, PumpTrigger, FsmNoGuard, PumpEffect, PumpCtx, PumpTrigger]
  PumpFired = FsmFiredTransition[PumpState, PumpTrigger, FsmNoGuard, PumpEffect]
  PumpFuture = Future[PumpTrigger].Raising([CancelledError])

proc runEffect(c: PumpCtx, e: PumpEffect) {.gcsafe, raises: [].} =
  if not c.inTick.isNil:
    c.inTick()

proc idlePump(state: PumpState): Future[PumpTrigger] {.async: (raises: [CancelledError]).} =
  await sleepAsync(1.hours)
  return Cut

proc fallingPump(state: PumpState): Future[PumpTrigger] {.async: (raises: [CancelledError]).} =
  await sleepAsync(1.milliseconds)
  return Fall

proc slowPump(state: PumpState): Future[PumpTrigger] {.async: (raises: [CancelledError]).} =
  try:
    await sleepAsync(1.hours)
  finally:
    if state == Low:
      await sleepAsync(5.milliseconds)
  return Cut

proc shielded(
    gate: Future[void].Raising([CancelledError])
): proc(state: PumpState): PumpFuture {.gcsafe, raises: [].} =
  ## An activity that no cancel stops before `gate` is complete. It is a proc of
  ## its own, so that the activity holds only the gate.
  result = proc(state: PumpState): Future[PumpTrigger] {.async: (raises: [CancelledError]).} =
    await noCancel gate
    return Cut

suite "Scheduler bounds":
  test "limit= checks the value and keeps the old one":
    let s = FsmScheduler.new(limit = 8)
    s.limit = 3
    check s.limit == 3
    s.limit = s.limit + 3
    for wrong in [0, -1, int.low]:
      expect AssertionDefect:
        s.limit = wrong
      expect AssertionDefect:
        discard FsmScheduler.new(limit = wrong)
    check s.limit == 6
    check not compiles(FsmScheduler(limit: 8))

  test "a scheduler with no positive limit refuses its next cascade and recovers":
    proc run() =
      let s = FsmScheduler() # The limit is zero here.
      var ran = 0
      s.cascade do ():
        inc ran # A cascade with no job needs no bound.
      check ran == 1
      let d = newFlow(FlowCtx(), s)
      expect AssertionDefect:
        d.start()
      check d.phase == Fresh
      s.limit = 8
      d.start(Go)
      check d.state == PhaseA and s.livelocks == 0
      waitFor d.close()
    run()

  test "a plain FsmScheduler() whose limit is set later still contains its first livelock":
    proc run() =
      let s = FsmScheduler()
      s.limit = 4
      let d = newFlow(FlowCtx(), s)
      d.activity = nil
      let target {.cursor.} = d
      var pauses = 0
      d.onPause = proc(state: FlowState) = inc pauses
      d.onStep = proc(ev: FlowTrigger, fired: FlowFired) =
        target.post(if target.state == PhaseA: Next else: Back)
      d.start(Go)
      check:
        s.livelocks == 1
        d.isPaused and d.state == PhaseB
        pauses == 1
      waitFor d.close()
    run()

  test "a defect in a cascade closure takes the batch back":
    proc run(restored: bool) =
      let s = FsmScheduler.new()
      let c = FlowCtx()
      let d = newFlow(c, s)
      if restored:
        discard d.restore(PhaseA)
      let other = newFlow(FlowCtx(), s)
      var dropped = 0
      d.onDrop = proc(ev: FlowTrigger) = inc dropped
      var message = ""
      try:
        s.cascade do ():
          if restored: d.resume(Next) else: d.start(Go)
          doAssert d.phase == Starting
          if c.log.len == 0:
            raiseAssert "in the block"
          other.start()
      except AssertionDefect as e:
        message = e.msg
      check:
        message == "in the block"
        # No hook, no effect, no activity and no drop callback ran.
        c.log.len == 0 and dropped == 0 and d.dropped == 0
        d.phase == (if restored: Paused else: Fresh)
        other.phase == Fresh
        s.livelocks == 0 and s.lostStartGen == 1
        not d.snapshot.activityActive
      # The scheduler holds nothing back, and the driver starts as if new.
      if restored: d.resume() else: d.start(Go)
      other.start()
      check d.isRunning and other.isRunning and d.snapshot.activityActive
      check "actA:start" in c.log
      waitFor d.close()
      waitFor other.close()
    for restored in [false, true]:
      run(restored)

  test "cascade rejects raising code, await, and nil batches":
    let s = FsmScheduler.new()
    check:
      not compiles(
        s.cascade do ():
          raise newException(ValueError, "nope")
      )
      not compiles(
        proc(): Future[void] {.async.} =
          s.cascade do ():
            await sleepAsync(1.milliseconds)
      )
    let missing: FsmScheduler = nil
    expect AssertionDefect:
      missing.cascade do ():
        discard
    expect AssertionDefect:
      s.cascade(nil)

  test "nested cascade batches run together and an inner defect rolls back only at the outermost hold":
    proc run() =
      let s = FsmScheduler.new()
      let d = newFlow(FlowCtx(), s)
      let inner = newFlow(FlowCtx(), s)
      s.cascade do ():
        d.start()
        s.cascade do ():
          inner.start()
        doAssert d.phase == Starting and inner.phase == Starting
      check d.isRunning and inner.isRunning and s.lostStartGen == 0
      waitFor d.close()
      waitFor inner.close()
    run()

  test "a bare return in a cascade closure ends only the batch and not the enclosing proc (L4C-01)":
    proc run(early: bool): bool =
      let s = FsmScheduler.new()
      let a = newFlow(FlowCtx(), s)
      let b = newFlow(FlowCtx(), s)
      s.cascade do ():
        a.start()
        if early:
          return
        b.start()
      check a.isRunning and b.phase == (if early: Fresh else: Running)
      waitFor a.close()
      waitFor b.close()
      true
    check run(early = true) and run(early = false)

  test "start(event) in a start hook stays behind an earlier start(event) regardless of batch order (L4B-04)":
    proc run(bossFirst: bool) =
      let s = FsmScheduler.new()
      let boss = newFlow(FlowCtx(), s).restore(Idle)
      let worker = newFlow(FlowCtx(), s)
      boss.activity = nil
      worker.activity = nil
      let target {.cursor.} = worker
      var steps: seq[FlowTrigger]
      worker.onStep = proc(ev: FlowTrigger, fired: FlowFired) = steps.add(ev)
      boss.onResume = proc(state: FlowState) = target.start(Next)
      s.cascade do ():
        if bossFirst:
          boss.resume()
        worker.start(Go)
        if not bossFirst:
          boss.resume()
      check steps == @[Go, Next] and worker.state == PhaseB
      waitFor boss.close()
      waitFor worker.close()
    run(bossFirst = true)
    run(bossFirst = false)

  test "post after start(event) in one hook preserves FIFO order regardless of batch order (L5B-01)":
    proc run(fromStep, bossFirst: bool) =
      checkpoint "fromStep=" & $fromStep & " bossFirst=" & $bossFirst
      let s = FsmScheduler.new()
      let boss = newFlow(FlowCtx(), s)
      if not fromStep:
        discard boss.restore(Idle)
      let worker = newFlow(FlowCtx(), s)
      boss.activity = nil
      worker.activity = nil
      let target {.cursor.} = worker
      var steps: seq[FlowTrigger]
      worker.onStep = proc(ev: FlowTrigger, fired: FlowFired) = steps.add(ev)
      boss.onResume = proc(state: FlowState) =
        target.start(Next)
        target.post(Back)
      boss.onStep = proc(ev: FlowTrigger, fired: FlowFired) =
        target.start(Next)
        target.post(Back)
      proc startBoss() {.gcsafe, raises: [].} =
        if fromStep: boss.start(Go) else: boss.resume()
      s.cascade do ():
        if bossFirst:
          startBoss()
        worker.start(Go)
        if not bossFirst:
          startBoss()
      check:
        steps == @[Go, Next, Back]
        worker.state == PhaseA and worker.unhandledEvents == 0
      waitFor boss.close()
      waitFor worker.close()
    for fromStep in [false, true]:
      for bossFirst in [false, true]:
        run(fromStep, bossFirst)

  test "an event posted behind start(event) reaches a driver that paused and resumed in that step (L17B-02)":
    proc run(mode: int) =
      checkpoint "mode=" & $mode
      let s = FsmScheduler.new()
      let d = newFlow(FlowCtx(), s)
      d.activity = nil
      let target {.cursor.} = d
      d.onStep = proc(ev: FlowTrigger, fired: FlowFired) =
        if ev == Go:
          discard target.pause()
          target.resume()
      s.cascade do ():
        case mode
        of 0:
          d.start()
          d.post(Go)
          d.post(Next)
        of 1:
          d.start(Go)
          d.post(Next)
        else:
          d.start()
          d.start(Go)
          d.start(Next)
      check d.isRunning and d.state == PhaseB and d.dropped == 0
      waitFor d.close()
    for mode in 0 .. 2:
      run(mode)

  test "start(ev) and resume(ev) on a running driver deliver the event as post (L5C-02)":
    proc run() =
      let d = newFlow(FlowCtx())
      d.activity = nil
      var drops = 0
      d.onDrop = proc(ev: FlowTrigger) = inc drops
      d.start(Go)
      check d.isRunning and d.state == PhaseA
      d.start(Next)
      check d.isRunning and d.state == PhaseB
      d.resume(Back)
      check d.isRunning and d.state == PhaseA and drops == 0 and d.dropped == 0
      waitFor d.close()
    run()

  test "an event for a driver that lost its start does not count as a start event":
    proc run() =
      let s = FsmScheduler.new()
      let d = newFlow(FlowCtx(), s)
      let other = newFlow(FlowCtx(), s)
      for each in [d, other]:
        each.activity = nil
      try:
        s.cascade do ():
          d.start(Go)
          raiseAssert "lost"
      except AssertionDefect:
        discard
      s.cascade do ():
        other.start(Go)
        d.post(Go)
        d.start()
      check d.state == PhaseA and d.dropped == 0 and other.state == PhaseA
      waitFor d.close()
      waitFor other.close()
    run()

  test "a start event dropped by a caught defect does not reorder a later start(event) (L6B-01)":
    proc run(defect: bool) =
      checkpoint "defect=" & $defect
      let s = FsmScheduler.new()
      let worker = newFlow(FlowCtx(), s)
      let faulty = newFlow(FlowCtx(), s).restore(Idle)
      let other = newFlow(FlowCtx(), s)
      let boss = newFlow(FlowCtx(), s).restore(Idle)
      let aide = newFlow(FlowCtx(), s).restore(Idle)
      for each in [worker, faulty, other, boss, aide]:
        each.activity = nil
      if defect:
        faulty.onResume = proc(state: FlowState) = raiseAssert "resume hook"
        expect AssertionDefect:
          s.cascade do ():
            worker.start(Go)
            faulty.resume()
        worker.post(Go)
      else:
        worker.start(Go)
      check worker.isRunning and worker.state == PhaseA
      let target {.cursor.} = worker
      var steps: seq[FlowTrigger]
      worker.onStep = proc(ev: FlowTrigger, fired: FlowFired) = steps.add(ev)
      boss.onResume = proc(state: FlowState) = target.start(Next)
      aide.onResume = proc(state: FlowState) = target.post(Back)
      s.cascade do ():
        other.start(Go)
        boss.resume()
        aide.resume()
      check steps == @[Next, Back] and worker.state == PhaseA
      for each in [worker, faulty, other, boss, aide]:
        waitFor each.close()
    run(defect = false)
    run(defect = true)

  test "a batch of a start hook stays before a later post after a caught defect (L32B-01)":
    proc run(defect, withStart: bool) =
      checkpoint "defect=" & $defect & " withStart=" & $withStart
      let s = FsmScheduler.new()
      let worker = newFlow(FlowCtx(), s)
      let faulty = newFlow(FlowCtx(), s).restore(Idle)
      let boss = newFlow(FlowCtx(), s).restore(Idle)
      let aide = newFlow(FlowCtx(), s).restore(Idle)
      for each in [worker, faulty, boss, aide]:
        each.activity = nil
      if defect:
        faulty.onResume = proc(state: FlowState) = raiseAssert "resume hook"
        expect AssertionDefect:
          s.cascade do ():
            worker.start(Go)
            faulty.resume()
        worker.post(Go)
      else:
        worker.start(Go)
      check worker.isRunning and worker.state == PhaseA
      let target {.cursor.} = worker
      var steps: seq[FlowTrigger]
      worker.onStep = proc(ev: FlowTrigger, fired: FlowFired) = steps.add(ev)
      boss.onResume = proc(state: FlowState) =
        s.cascade do ():
          if withStart: target.start(Next) else: target.post(Next)
      aide.onResume = proc(state: FlowState) = target.post(Back)
      s.cascade do ():
        boss.resume()
        aide.resume()
      check:
        steps == @[Next, Back]
        worker.state == PhaseA and worker.unhandledEvents == 0
      for each in [worker, faulty, boss, aide]:
        waitFor each.close()
    for defect in [false, true]:
      for withStart in [false, true]:
        run(defect, withStart)

  test "a post of a start hook stays behind the event of an earlier start hook (L9B-01)":
    type Place = enum
      workerFirst, workerBetween, workerLast
    proc run(place: Place) =
      checkpoint $place
      let s = FsmScheduler.new()
      let boss = newFlow(FlowCtx(), s).restore(Idle)
      let worker = newFlow(FlowCtx(), s).restore(PhaseA)
      let aide = newFlow(FlowCtx(), s).restore(Idle)
      for each in [boss, worker, aide]:
        each.activity = nil
      let target {.cursor.} = worker
      var steps: seq[FlowTrigger]
      worker.onStep = proc(ev: FlowTrigger, fired: FlowFired) = steps.add(ev)
      boss.onResume = proc(state: FlowState) = target.resume(Next)
      aide.onResume = proc(state: FlowState) = target.post(Back)
      s.cascade do ():
        if place == workerFirst:
          worker.resume()
        boss.resume()
        if place == workerBetween:
          worker.resume()
        aide.resume()
        if place == workerLast:
          worker.resume()
      check:
        steps == @[Next, Back]
        worker.state == PhaseA and worker.unhandledEvents == 0
      for each in [boss, worker, aide]:
        waitFor each.close()
    for place in Place:
      run(place)

  test "a post after a cascade batch in one hook stays behind the batch (L20B-01)":
    proc run(fromStep, running: bool) =
      checkpoint "fromStep=" & $fromStep & " running=" & $running
      let s = FsmScheduler.new()
      let boss = newFlow(FlowCtx(), s)
      if not fromStep:
        discard boss.restore(Idle)
      let worker = newFlow(FlowCtx(), s)
      boss.activity = nil
      worker.activity = nil
      if running:
        worker.start()
      let target {.cursor.} = worker
      var steps: seq[FlowTrigger]
      worker.onStep = proc(ev: FlowTrigger, fired: FlowFired) = steps.add(ev)
      proc order() {.gcsafe, raises: [].} =
        s.cascade do ():
          target.start()
          target.post(Go)
        target.post(Next)
      boss.onResume = proc(state: FlowState) = order()
      boss.onStep = proc(ev: FlowTrigger, fired: FlowFired) = order()
      if fromStep: boss.start(Go) else: boss.resume()
      check:
        steps == @[Go, Next]
        worker.state == PhaseB and worker.unhandledEvents == 0
      waitFor boss.close()
      waitFor worker.close()
    for fromStep in [false, true]:
      for running in [false, true]:
        run(fromStep, running)

  test "a post after a pause and a resume in one hook stays behind an earlier post (L21B-01)":
    proc run(inHook, withEvent: bool) =
      checkpoint "inHook=" & $inHook & " withEvent=" & $withEvent
      let s = FsmScheduler.new()
      let boss = newFlow(FlowCtx(), s)
      let worker = newFlow(FlowCtx(), s).restore(PhaseA)
      for each in [boss, worker]:
        each.activity = nil
      let target {.cursor.} = worker
      var steps: seq[FlowTrigger]
      worker.onStep = proc(ev: FlowTrigger, fired: FlowFired) = steps.add(ev)
      proc order() {.gcsafe, raises: [].} =
        if withEvent:
          target.resume(Next) # The pause takes this event back.
          target.post(Back)
        else:
          target.resume()
          target.resume(Back)
        discard target.pause()
        target.resume()
        target.post(Next)
      boss.onStep = proc(ev: FlowTrigger, fired: FlowFired) = order()
      if inHook:
        boss.start(Go)
      else:
        s.cascade do ():
          order()
      check:
        steps == @[Back, Next]
        worker.state == PhaseB and worker.unhandledEvents == 1
        worker.dropped == ord(withEvent)
      waitFor boss.close()
      waitFor worker.close()
    for inHook in [false, true]:
      for withEvent in [false, true]:
        run(inHook, withEvent)

  test "a post of a start hook stays behind an earlier event after a restart (L31B-01)":
    type Place = enum
      workerFirst, workerBetween, workerLast
    proc run(place: Place) =
      checkpoint $place
      let s = FsmScheduler.new()
      let boss = newFlow(FlowCtx(), s).restore(Idle)
      let worker = newFlow(FlowCtx(), s).restore(PhaseA)
      let aide = newFlow(FlowCtx(), s).restore(Idle)
      for each in [boss, worker, aide]:
        each.activity = nil
      let target {.cursor.} = worker
      var steps: seq[FlowTrigger]
      worker.onStep = proc(ev: FlowTrigger, fired: FlowFired) = steps.add(ev)
      boss.onResume = proc(state: FlowState) = target.resume(Next)
      aide.onResume = proc(state: FlowState) =
        discard target.pause()
        target.resume()
        target.post(Back)
      s.cascade do ():
        if place == workerFirst:
          worker.resume()
        boss.resume()
        if place == workerBetween:
          worker.resume()
        aide.resume()
        if place == workerLast:
          worker.resume()
      check:
        steps == @[Next, Back]
        worker.state == PhaseA and worker.unhandledEvents == 0
      for each in [boss, worker, aide]:
        waitFor each.close()
    for place in Place:
      run(place)

    # Also when the pause+post happen in one start hook and a later start hook resumes.
    proc runSplit(place: Place) =
      checkpoint "split:" & $place
      let s = FsmScheduler.new()
      let boss = newFlow(FlowCtx(), s).restore(Idle)
      let worker = newFlow(FlowCtx(), s).restore(PhaseA)
      let aide = newFlow(FlowCtx(), s).restore(Idle)
      let clerk = newFlow(FlowCtx(), s).restore(Idle)
      for each in [boss, worker, aide, clerk]:
        each.activity = nil
      let target {.cursor.} = worker
      var steps: seq[FlowTrigger]
      worker.onStep = proc(ev: FlowTrigger, fired: FlowFired) = steps.add(ev)
      boss.onResume = proc(state: FlowState) = target.resume(Next)
      aide.onResume = proc(state: FlowState) =
        discard target.pause()
        target.post(Back)
      clerk.onResume = proc(state: FlowState) = target.resume()
      s.cascade do ():
        if place == workerFirst:
          worker.resume()
        boss.resume()
        if place == workerBetween:
          worker.resume()
        aide.resume()
        clerk.resume()
        if place == workerLast:
          worker.resume()
      check:
        steps == @[Next, Back]
        worker.state == PhaseA and worker.unhandledEvents == 0
      for each in [boss, worker, aide, clerk]:
        waitFor each.close()
    for place in Place:
      runSplit(place)

  test "restore is discardable as a statement, matching the docs (L6C-02)":
    let c = FlowCtx()
    let d = newFlow(c)
    d.activity = nil
    d.restore(PhaseB)
    check d.isPaused and d.state == PhaseB
    d.resume()
    check d.isRunning and c.log == @["resume"]
    waitFor d.close()

  test "no onPause and no onClose runs while a defect is in flight":
    type Owed = enum owesPause, owesClose, owesBoth, inStart, pauseRaises
    proc run(owed: Owed) =
      let c = PumpCtx()
      let s = FsmScheduler.new()
      let d = newFsmDriver(pump, c, PumpTrigger, s)
      let boot = newFlow(FlowCtx(), s)
      let target {.cursor.} = d
      let started {.cursor.} = boot
      var log: seq[string]
      d.onPause = proc(state: PumpState) =
        log.add("pause in " & $state)
        if owed == pauseRaises:
          raiseAssert "onPause"
      d.onClose = proc(state: PumpState) = log.add("close in " & $state)
      boot.onPause = proc(state: FlowState) = log.add("pause in " & $state)
      boot.onClose = proc(state: FlowState) = log.add("close in " & $state)
      c.inTick = proc() =
        if owed != owesClose:
          discard target.pause(ZeroDuration)
        if owed != owesPause:
          discard target.close(ZeroDuration)
        if owed != pauseRaises:
          raiseAssert "effect"
      let waiting = if owed == inStart: boot.waitFinal() else: d.waitFinal()
      if owed == inStart:
        boot.wire(Boot, boot, proc(): FlowTrigger =
          discard started.pause(ZeroDuration)
          discard started.close(ZeroDuration)
          raiseAssert "wire")
        expect AssertionDefect:
          boot.start()
      else:
        d.start()
        expect AssertionDefect:
          d.post(Rise)
      check log == (if owed == pauseRaises: @["pause in High"] else: @[])
      if owed == owesPause:
        # The pause holds. The driver goes on, and the next pause has its hook.
        check d.isPaused and not waiting.finished()
        c.inTick = nil
        d.resume()
        waitFor d.pause()
        check log == @["pause in High"]
      elif owed == inStart:
        check boot.isClosed and boot.onClose.isNil and waiting.cancelled()
      else:
        # The close holds too, and it released the hooks.
        check d.isClosed and d.onClose.isNil and d.onPause.isNil
        check waiting.cancelled()
      c.inTick = nil
      waitFor d.close()
      waitFor boot.close()
    for owed in Owed:
      checkpoint $owed
      run(owed)

  test "start opens the visits that a defect of a hook left closed":
    proc run() =
      let d = newFlow(FlowCtx())
      d.activity = nil
      d.after(PhaseB, 1.hours, Timeout)
      d.onStep = proc(ev: FlowTrigger, fired: FlowFired) =
        if ev == Next:
          raiseAssert "step hook"
      d.start(Go)
      expect AssertionDefect:
        d.post(Next)
      check d.isRunning and d.state == PhaseB and d.snapshot.armedTimers == 0
      d.start()
      check d.snapshot.armedTimers == 1
      # On a healthy driver it changes nothing.
      let before = d.snapshot
      d.start()
      check d.snapshot == before
      waitFor d.close()
    run()

  test "a defect of an effect in a step to a final state ends the driver all the same":
    proc run() =
      let c = PumpCtx()
      let d = newFsmDriver(pump, c, PumpTrigger)
      d.activity = idlePump
      d.after(High, 1.hours, Cut)
      d.start(Rise)
      let finished = d.waitFinal()
      let paused = d.pauseAt(Low)
      let other = newFsmDriver(pump, PumpCtx(), PumpTrigger, d.scheduler)
      d.onStep = proc(ev: PumpTrigger, fired: PumpFired) = raiseAssert "step hook"
      expect AssertionDefect:
        d.post(Cut)
      waitFor sleepAsync(2.milliseconds)
      check:
        d.phase == Final and finished.completed() and paused.cancelled()
        d.snapshot.armedTimers == 0 and not d.snapshot.activityActive
      # A pause on a driver that does not run changes nothing in it.
      for each in [d, other]:
        let before = each.snapshot
        waitFor each.pause()
        check each.snapshot == before
        waitFor each.close()
    run()

  test "a livelock that begins in onLivelock raises instead of calling the hook again":
    proc run(kind: FsmLivelockKind) =
      let s = FsmScheduler.new(limit = 4)
      let d = newFlow(FlowCtx(), s)
      let target {.cursor.} = d
      var calls = 0
      if kind == FsmLivelockKind.Steps:
        d.activity = nil
        d.onStep = proc(ev: FlowTrigger, fired: FlowFired) =
          target.post(if target.state == PhaseA: Next else: Back)
      else:
        d.onDrop = proc(ev: FlowTrigger) = target.post(ev)
      s.onLivelock = proc(info: FsmLivelock) =
        inc calls
        doAssert calls < 10, "onLivelock called itself"
        doAssert info.kind == kind
        if kind == FsmLivelockKind.Steps:
          target.resume(if target.state == PhaseA: Next else: Back)
        else:
          target.post(Go)
      var message = ""
      try:
        if kind == FsmLivelockKind.Steps:
          d.start(Go)
        else:
          d.post(Go)
      except AssertionDefect as e:
        message = e.msg
      check:
        calls == 1 and s.livelocks == 2
        "(livelock) while handling another livelock" in message
      # The scheduler is clean again, and the next livelock calls the hook.
      d.activity = nil
      d.onDrop = nil
      s.onLivelock = proc(info: FsmLivelock) = inc calls
      d.onStep = proc(ev: FlowTrigger, fired: FlowFired) = target.post(Reset)
      if d.isPaused:
        d.resume(Reset)
      else:
        d.start(Reset)
      check calls == 2 and s.livelocks == 3 and d.isPaused
      s.onLivelock = nil
      waitFor d.close()
    for kind in FsmLivelockKind:
      checkpoint $kind
      run(kind)

  test "drop callbacks run outside of the failed job and do not change the report":
    proc run(inStartJob: bool) =
      let s = FsmScheduler.new(limit = 1)
      var reports: seq[FsmLivelock]
      var drops, late = 0
      s.onLivelock = proc(info: FsmLivelock) = reports.add(info)
      let tooLate = proc() {.gcsafe, raises: [].} = inc late
      let onDrop = proc() {.gcsafe, raises: [].} =
        inc drops
        doAssert not s.inStart
        # Each of these goes to a queue that `drain` looks at later.
        s.postInternal(tooLate, tooLate)
        s.postSettle(tooLate)
        s.postExternal(tooLate, tooLate)
      let overrun = proc() {.gcsafe, raises: [].} =
        s.postInternal(tooLate, onDrop)
        s.postExternal(tooLate, onDrop)
        doAssert s.countStep()
        doAssert not s.countStep()
      if inStartJob:
        s.postStart(overrun)
      else:
        s.postExternal(overrun, onDrop)
      check:
        reports == @[FsmLivelock(
          kind: FsmLivelockKind.Steps, limit: 1, count: 2, droppedJobs: 3)]
        drops == (if inStartJob: 2 else: 3)
        late == 0 and s.abortGen == 1
      s.onLivelock = nil

  test "start runs at once in onLivelock, and a cascade there batches two starts (L29C-01)":
    proc run(batched: bool) =
      let s = FsmScheduler.new(limit = 4)
      let spin = newFlow(FlowCtx(), s)
      spin.activity = nil
      let a = newFsmDriver(pump, PumpCtx(), PumpTrigger, s)
      let b = newFsmDriver(pump, PumpCtx(), PumpTrigger, s)
      a.wire(PumpEffect.Tick, b, Rise)
      let target {.cursor.} = spin
      let (first, second) = (a, b)
      var seen: seq[FsmDriverPhase]
      spin.onStep = proc(ev: FlowTrigger, fired: FlowFired) =
        target.post(if target.state == PhaseA: Next else: Back)
      s.onLivelock = proc(info: FsmLivelock) =
        if batched:
          s.cascade do ():
            first.start(Rise)
            seen.add(first.phase)
            second.start()
        else:
          first.start(Rise)
          seen.add(first.phase)
          second.start()
      spin.start(Go)
      check:
        s.livelocks == 1
        seen == @[if batched: FsmDriverPhase.Starting else: FsmDriverPhase.Running]
        a.state == High and b.isRunning
        b.state == (if batched: High else: Low)
        b.dropped == (if batched: 0 else: 1)
      s.onLivelock = nil
      waitFor spin.close()
      waitFor a.close()
      waitFor b.close()
    run(batched = false)
    run(batched = true)
    run(false)
    run(true)

  test "a drop callback after too many start jobs is not in a start job":
    proc run() =
      let s = FsmScheduler.new(limit = 1)
      var reports: seq[FsmLivelock]
      var flags: seq[bool]
      s.onLivelock = proc(info: FsmLivelock) = reports.add(info)
      proc again() {.gcsafe, raises: [].} =
        if s.livelocks == 0:
          s.postStart(again)
      s.postStart(proc() =
        s.postExternal(proc() = discard, proc() = flags.add(s.inStart))
        again()
      )
      check:
        reports.len == 1 and reports[0].kind == FsmLivelockKind.Jobs
        flags == @[false]
      s.onLivelock = nil
    run()

  test "start and resume in a drop callback do nothing while the scheduler discards":
    proc run() =
      let s = FsmScheduler.new(limit = 1)
      let d = newFlow(FlowCtx(), s)
      let idle = newFlow(FlowCtx(), s)
      let saved = newFlow(FlowCtx(), s).restore(Idle)
      let (target, other, third) = (d, idle, saved)
      d.activity = nil
      d.onDrop = proc(ev: FlowTrigger) =
        other.start()
        other.start(Go)
        third.resume()
        doAssert other.phase == Fresh and third.phase == Paused
        target.start()
      d.onStep = proc(ev: FlowTrigger, fired: FlowFired) = target.post(Next)
      var reports: seq[FsmLivelock]
      s.onLivelock = proc(info: FsmLivelock) = reports.add(info)
      d.start(Go)
      check:
        reports.len == 1 and reports[0].droppedJobs == 1
        idle.phase == Fresh and idle.dropped == 1 and saved.phase == Paused
      idle.start()
      check idle.isRunning
      s.onLivelock = nil
      waitFor saved.close()
      waitFor d.close()
      waitFor idle.close()
    run()

  test "a defect in onDrop at the end of an activity does not block the next one":
    proc run(leaving: bool) =
      let gate = Future[void].Raising([CancelledError]).init("cleanup")
      let d = newFlow(FlowCtx())
      var started: seq[FlowState]
      var finish = true
      d.activity = proc(state: FlowState): Future[FlowTrigger] {.async: (raises: [CancelledError]).} =
        started.add(state)
        if finish:
          finish = false
          await noCancel gate # The cancel does not stop it: it returns an event.
          return Next
        await sleepAsync(1.hours)
        return Finish
      d.onDrop = proc(ev: FlowTrigger) = raiseAssert "drop hook"
      d.start(Go)
      d.post(Next)
      check d.state == PhaseB and d.snapshot.waitingHandoff
      gate.complete()
      expect AssertionDefect:
        waitFor sleepAsync(5.milliseconds)
      # The code after the defect has run nothing of the next activity yet.
      check started == @[PhaseA] and not d.snapshot.activityActive
      d.onDrop = nil
      if leaving:
        # The driver leaves the state before its activity could start.
        d.post(Back)
      waitFor sleepAsync(5.milliseconds)
      check:
        started == (if leaving: @[PhaseA, PhaseA] else: @[PhaseA, PhaseB])
        d.snapshot.activityActive and not d.snapshot.waitingHandoff
      waitFor d.close()
    run(false)
    run(true)

  test "a handoff does not wait for an activity that ended without a report":
    proc run() =
      let gate = Future[void].Raising([CancelledError]).init("cleanup")
      let d = newFlow(FlowCtx(cleanupGate: gate))
      privateAccess(typeof(d))
      let ended = Future[void].Raising([CancelledError]).init("ended")
      ended.complete()
      d.start(Go)
      d.blocker = FutureBase(ended)
      d.post(Next)
      check d.snapshot.waitingHandoff
      gate.complete()
      waitFor sleepAsync(5.milliseconds)
      check d.snapshot.activityActive or d.isFinal
      waitFor d.close()
    run()

# --- A defect in the middle of a step ---------------------------------------------

machine moves:
  initial Here
  final Lost
  effects LeaveState, LeaveGroup, Move, EnterGroup, EnterState
  group both = {Here, There}
  group near = {Here}
  group far = {There}
  Here.exit / {LeaveState}
  near.exit / {LeaveGroup}
  far.entry / {EnterGroup}
  There.entry / {EnterState}
  Here -- Go / {Move} --> There
  Here -- Late --> Lost
  Here -- Again --> Here
  There -- Late --> Lost
  triggers Here, {Go, Late, Again}
  triggers There, Late

type
  MovesCtx = ref object
    raiseIn: set[MovesEffect]
    log: seq[string]
  MovesFired = FsmFiredTransition[MovesState, MovesTrigger, FsmNoGuard, MovesEffect]

proc runEffect(c: MovesCtx, e: MovesEffect) {.gcsafe, raises: [].} =
  if e in c.raiseIn:
    raiseAssert $e

suite "A defect in the middle of a step":
  test "the visits of the old state end when the machine has left it":
    proc run(place: MovesEffect, wired, own, restart: bool) =
      let c = MovesCtx()
      if not wired:
        c.raiseIn = {place}
      let d = newFsmDriver(moves, c, MovesTrigger)
      let gate = Future[void].Raising([CancelledError]).init("moves")
      var runs: array[MovesState, int]
      let old = d.waitFinal()
      d.activity = proc(state: MovesState): Future[MovesTrigger] {.
          async: (raises: [CancelledError]).} =
        inc runs[state]
        try:
          if state == Here:
            await gate
          else:
            await sleepAsync(1.hours)
        except CancelledError as e:
          c.log.add("cancel " & $state)
          raise e
        return Go
      d.onStep = proc(ev: MovesTrigger, fired: MovesFired) = c.log.add("step")
      d.onPause = proc(state: MovesState) = c.log.add("pause")
      d.onClose = proc(state: MovesState) = c.log.add("close")
      if wired:
        d.wire(place, d, proc(): MovesTrigger = raiseAssert "wire")
      d.after(Here, 20.milliseconds, Late)
      d.afterGroup("near", 20.milliseconds, Late)
      d.afterGroup("both", 1.hours, Late)
      d.after(There, 1.hours, Late)
      d.start()
      check d.snapshot.armedTimers == 1 and d.snapshot.armedGroupTimers == 2
      expect AssertionDefect:
        if own:
          gate.complete()
          poll()
          poll()
        else:
          d.post(Go)
      check d.isRunning and c.log.len == 0
      if not wired and place in {LeaveState, LeaveGroup}:
        # The step ended before the machine moved, so nothing of the state changed.
        check d.state == Here
        check d.snapshot.armedTimers == 1 and d.snapshot.armedGroupTimers == 2
      else:
        check:
          d.state == There
          d.snapshot.armedTimers == 0 and not d.snapshot.activityActive
          d.snapshot.armedGroupTimers == 1 # Of `both`, which the step did not leave.
          runs[There] == 0
        if restart:
          d.start()
        else:
          d.post(Go) # `There` does not take it, and the visits open behind it.
          c.log.setLen(0)
        check:
          d.snapshot.armedTimers == 1 and d.snapshot.armedGroupTimers == 1
        waitFor sleepAsync(35.milliseconds)
        # No timer of `Here` fired in `There`, and its activity is over.
        check:
          d.state == There and d.dropped == 0 and runs == [1, 1, 0]
          c.log == (if own: @[] else: @["cancel Here"])
          not old.finished()
      d.onClose = nil
      waitFor d.close()
    for place in MovesEffect:
      for wired in [false, true]:
        for own in [false, true]:
          for restart in [false, true]:
            checkpoint $place & " wired=" & $wired & " own=" & $own & " restart=" & $restart
            run(place, wired, own, restart)

  test "a wire that raises in a self-loop ends the visit too":
    let d = newFsmDriver(moves, MovesCtx(), MovesTrigger)
    d.after(Here, 1.hours, Late)
    d.wire(LeaveState, d, proc(): MovesTrigger = raiseAssert "wire")
    d.start()
    expect AssertionDefect:
      d.post(Again)
    check d.state == Here and d.snapshot.armedTimers == 0
    d.start()
    check d.snapshot.armedTimers == 1
    waitFor d.close()

suite "Livelock containment":
  # Nothing here raises a defect, so each test runs with `--panics:on` too.
  test "a livelock pauses stepped drivers without a defect, names the refused step, and counts it":
    proc run() =
      let sched = FsmScheduler.new(limit = 32)
      let c = LoopCtx()
      let d = newFsmDriver(echoLoop, c, EchoLoopTrigger, sched)
      c.d = d
      var pauses = 0
      var reports: seq[FsmLivelock]
      d.onPause = proc(state: EchoLoopState) = inc pauses
      sched.onLivelock = proc(info: FsmLivelock) = reports.add(info)
      d.start()
      d.post(Tick)
      check:
        sched.livelocks == 1 and d.dropped == 1
        d.isPaused and d.state == A and pauses == 1
        reports == @[FsmLivelock(
          kind: FsmLivelockKind.Steps, limit: 32, count: 33, droppedJobs: 1,
          refused: "A -- Tick"
        )]
      # Owner explicitly resumes; hitting the livelock again pauses cleanly again.
      d.resume(Tick)
      check sched.livelocks == 2 and d.isPaused and pauses == 2
      sched.onLivelock = nil
      waitFor d.close()
    run()

  test "re-entrant pause + resume(ev) inside onStep still enforces FsmScheduler.limit":
    proc run() =
      let sched = FsmScheduler.new(limit = 6)
      let c = FlowCtx()
      let d = newFlow(c, scheduler = sched)
      var steps = 0
      d.onStep = proc(ev: FlowTrigger, fired: FsmFiredTransition[FlowState, FlowTrigger, FsmNoGuard, FlowEffect]) {.gcsafe, raises: [].} =
        inc steps
        if steps < 50:
          discard d.pause()
          d.resume(Reset)
      d.start(Reset)
      check:
        steps == 6
        sched.livelocks == 1 and d.dropped == 1
        d.isPaused and d.state == Idle
      waitFor d.close()
    run()

  test "onDrop re-entrant posting loop stops at scheduler job limit and drops queued starts":
    proc run() =
      let sched = FsmScheduler.new(limit = 8)
      let c = FlowCtx()
      let d = newFlow(c, scheduler = sched)
      let target {.cursor.} = d
      var drops = 0
      d.onDrop = proc(ev: FlowTrigger) {.gcsafe, raises: [].} =
        inc drops
        if drops == 65:
          target.start()
        else:
          target.post(ev)
      d.post(Go)
      check:
        drops == 65
        sched.livelocks == 1 and sched.abortGen == 1 and sched.lostStartGen == 1
        d.phase == Fresh and c.log.len == 0
      d.onDrop = nil
      d.start()
      check d.isRunning
      waitFor d.close()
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
      d.post(Go)
      check:
        drops == 66
        d.dropped == 67
        sched.livelocks == 1
    run()

  test "onDrop calling start(ev) or resume(ev) stops at the scheduler job limit (L7B-01)":
    proc run(resuming: bool) =
      let sched = FsmScheduler.new(limit = 8)
      let d = newFlow(FlowCtx(), scheduler = sched)
      d.activity = nil
      let target {.cursor.} = d
      d.start(Go)
      d.post(Timeout)
      check d.isFinal and d.dropped == 0
      d.onDrop = proc(ev: FlowTrigger) {.gcsafe, raises: [].} =
        if resuming: target.resume(ev) else: target.start(ev)
      d.post(Reset)
      check sched.livelocks == 1 and d.dropped == 67 and d.phase == Final
      d.onDrop = nil
      waitFor d.close()
    run(resuming = false)
    run(resuming = true)

  test "step overflow pauses stepped drivers and reports refused step before notifying onLivelock":
    proc run() =
      let s = FsmScheduler.new(limit = 1)
      let d = newFlow(FlowCtx(), s)
      d.activity = nil
      let target {.cursor.} = d
      var reports: seq[FsmLivelock]
      var drops: seq[FlowTrigger]
      d.onDrop = proc(ev: FlowTrigger) = drops.add(ev)
      d.onStep = proc(ev: FlowTrigger, fired: FlowFired) =
        if ev == Go:
          target.post(Next)
          target.post(Timeout)
      s.onLivelock = proc(info: FsmLivelock) =
        doAssert target.isPaused and target.state == PhaseA and target.dropped == 2
        reports.add(info)
        target.resume(Reset)
      d.start()
      d.post(Go)
      check:
        drops == @[Next, Timeout]
        reports == @[FsmLivelock(
          kind: FsmLivelockKind.Steps, limit: 1, count: 2, droppedJobs: 2,
          refused: "PhaseA -- Next"
        )]
        s.livelocks == 1 and s.abortGen == 1
        d.isRunning and d.state == Idle
      s.onLivelock = nil
      waitFor d.close()
    run()

  test "a multi-driver livelock pauses all stepped drivers before onPause or onLivelock run":
    proc run() =
      let s = FsmScheduler.new(limit = 6)
      let a = newFsmDriver(pump, PumpCtx(), PumpTrigger, s)
      let b = newFsmDriver(pump, PumpCtx(), PumpTrigger, s)
      let late = newFsmDriver(pump, PumpCtx(), PumpTrigger, s)
      for d in [a, b, late]:
        d.activity = idlePump
        d.after({Low, High}, 1.hours, Cut)
        d.afterGroup("wet", 1.hours, Cut)
      let (first, second) = (a, b)
      var pauseOrder: seq[string]
      a.onPause = proc(state: PumpState) =
        doAssert first.isPaused and second.isPaused
        pauseOrder.add("a")
      b.onPause = proc(state: PumpState) =
        doAssert first.isPaused and second.isPaused
        pauseOrder.add("b")
      a.onStep = proc(ev: PumpTrigger, fired: PumpFired) =
        if ev == Rise and first.state == High:
          second.post(Rise)
        first.post(if ev == Rise: Fall else: Rise)
      a.start()
      b.start()
      a.post(Rise)
      check:
        s.livelocks == 1 and s.abortGen == 1
        pauseOrder == @["a", "b"]
        a.isPaused and b.isPaused
        a.snapshot.armedTimers == 0 and a.snapshot.armedGroupTimers == 0
        b.snapshot.armedTimers == 0 and b.snapshot.armedGroupTimers == 0
      # A driver started in a cascade whose startEvents livelock is also paused cleanly
      # (never stranded Running without settled visits).
      a.onStep = proc(ev: PumpTrigger, fired: PumpFired) =
        first.post(if ev == Rise: Fall else: Rise)
      a.resume()
      s.cascade do ():
        a.post(if a.state == Low: Rise else: Fall)
        late.start(Rise)
      check:
        s.livelocks == 2
        a.isPaused and late.isPaused
        late.snapshot.armedTimers == 0 and late.snapshot.armedGroupTimers == 0
      for d in [a, b, late]:
        waitFor d.close()
    run()

  test "an activity whose event begins a livelock stays paused and never spins even if onLivelock posts":
    proc run() =
      let s = FsmScheduler.new(limit = 4)
      let d = newFlow(FlowCtx(), s)
      let target {.cursor.} = d
      var runs = 0
      d.activity = proc(state: FlowState): Future[FlowTrigger] {.async: (raises: [CancelledError]).} =
        if state == FlowState.Idle:
          inc runs
          return FlowTrigger.Go
        await sleepAsync(1.hours)
        return FlowTrigger.Finish
      d.onStep = proc(ev: FlowTrigger, fired: FlowFired) =
        if ev == FlowTrigger.Go or ev == FlowTrigger.Back:
          target.post(FlowTrigger.Next)
        elif ev == FlowTrigger.Next:
          target.post(FlowTrigger.Back)
      # Posting to a paused driver from onLivelock drops cleanly instead of spinning.
      s.onLivelock = proc(info: FsmLivelock) = target.post(FlowTrigger.Reset)
      d.start()
      for _ in 0 ..< 20:
        waitFor sleepAsync(ZeroDuration)
      check:
        s.livelocks == 1 and runs == 1
        d.isPaused and not d.snapshot.activityActive
      s.onLivelock = nil
      waitFor d.close()
    run()

  test "random livelocks leave every driver in a consistent phase with matching visits":
    proc run(seed: int): int =
      var rng = initRand(seed)
      let s = FsmScheduler.new(limit = rng.rand(1 .. 6))
      var drivers: seq[PumpDriver]
      var hooked = 0
      for i in 0 ..< 3:
        let d = newFsmDriver(
          pump, PumpCtx(), PumpTrigger, s, sample(rng, [Sequential, Concurrent])
        )
        d.activity = idlePump
        d.after({Low, High}, 1.hours, Cut)
        d.afterGroup("wet", 1.hours, Cut)
        d.onDrop = proc(ev: PumpTrigger) = inc hooked
        drivers.add(d)
      let all = addr drivers
      let random = addr rng
      proc poke() {.gcsafe, raises: [].} =
        let d = all[][random[].rand(2)]
        case random[].rand(11)
        of 0: d.start()
        of 1: d.start(Rise)
        of 2: d.resume()
        of 3: d.resume(Fall)
        of 4: discard d.pause(ZeroDuration)
        else: d.post(if d.state == Low: Rise else: Fall)
      for d in drivers:
        d.onStep = proc(ev: PumpTrigger, fired: PumpFired) =
          for _ in 0 ..< random[].rand(2):
            poke()
      if rng.rand(1) == 1:
        s.onLivelock = proc(info: FsmLivelock) = doAssert info.count > info.limit
      for step in 0 ..< 12:
        if rng.rand(2) == 0:
          s.cascade do ():
            for _ in 0 .. 2: poke()
        else:
          poke()
        for d in drivers:
          let now = d.snapshot
          let live = ord(now.phase == Running)
          doAssert now.phase in {Fresh, Running, Paused}
          doAssert now.armedTimers == live and now.armedGroupTimers == live
          doAssert (now.activityActive or now.waitingHandoff) == (live == 1)
      check drivers.mapIt(it.dropped).foldl(a + b) == hooked
      result = s.livelocks
      s.onLivelock = nil
      for d in drivers:
        waitFor d.close()
    var livelocks = 0
    for seed in 1 .. 400:
      livelocks += run(seed)
    check livelocks > 100

suite "Live wires":
  test "fixed events and factories run in registration order after all effects":
    proc run() =
      let s = FsmScheduler.new()
      let c = FlowCtx()
      let src = newFlow(c, s)
      src.activity = nil
      let one = newFsmDriver(clocked, ClockCtx(), Packet, s)
      let two = newFsmDriver(clocked, ClockCtx(), Packet, s)
      var values: seq[int]
      one.onStep = proc(event: Packet, fired: ClockedFired) = values.add(event.value)
      two.onStep = one.onStep
      src.wire(RegIn, one, Packet(trigger: Elapse, value: 1))
      src.wire(RegIn, two, proc(): Packet =
        doAssert c.log == @["boot", "regIn", "s1In"]
        Packet(trigger: Elapse, value: c.log.len)
      )
      s.cascade do ():
        src.start(Go)
        one.start()
        two.start()
      check values == @[1, 3]
      waitFor src.close()
      waitFor one.close()
      waitFor two.close()
    run()

  test "direct wires validate the scheduler and the factory before registration":
    proc run() =
      let src = newFlow(FlowCtx())
      let other = newClocked(ClockCtx())
      let dst = newClocked(ClockCtx(), src.scheduler)
      let missing: proc(): ClockedTrigger {.gcsafe, raises: [].} = nil
      expect AssertionDefect:
        src.wire(Boot, other, Elapse)
      expect AssertionDefect:
        src.wire(Boot, dst, missing)
      src.wire(Boot, dst, trigger = Elapse)
      src.scheduler.cascade do ():
        src.start()
        dst.start()
      check dst.isFinal
      waitFor src.close()
      src.wire(Boot, other, Elapse)
      waitFor dst.close()
      waitFor other.close()
    run()

  test "close releases both sides of a circuit and a self wire under ARC":
    proc pair(released: ptr int) =
      let s = FsmScheduler.new()
      let a = newFsmDriver(flow, Token(released: released), FlowTrigger, s)
      let b = newFsmDriver(flow, Token(released: released), FlowTrigger, s)
      a.wire(Boot, b, Go)
      b.wire(RegIn, a, Go)
      a.wire(Note, a, Finish)
      s.cascade do ():
        a.start()
        b.start()
      check a.state == PhaseA and b.state == PhaseA
      a.post(Next)
      check a.isFinal
      waitFor a.close()
      waitFor b.close()
    var released = 0
    pair(addr released)
    check released == 2

  test "FsmLiveCircuit starts, pauses, resumes, closes under ARC, and wakes restored parts":
    const pairNet = verified(block:
      var net = initCircuit(open = true)
      net.addPart("first", flow)
      net.addPart("second", flow)
      net.addWire("first", flow, Boot, "second", flow, Go)
      net
    )
    proc run(released: ptr int) =
      let s = FsmScheduler.new()
      let a = newFsmDriver(flow, Token(released: released), FlowTrigger, s)
      let b = newFsmDriver(flow, Token(released: released), FlowTrigger, s)
      let live = pairNet.bindCircuit((first: a, second: b))
      live.start()
      check a.state == Idle and b.state == PhaseA and b.dropped == 0
      waitFor live.pause()
      check a.isPaused and b.isPaused
      live.resume()
      check a.isRunning and b.isRunning
      waitFor live.close()
      check a.isClosed and b.isClosed
      waitFor live.close() # A second close changes nothing.
    var released = 0
    run(addr released)
    waitFor sleepAsync(1.milliseconds)
    check released == 2

    # Restored parts resume in live.start() in the same cascade as fresh parts.
    let s = FsmScheduler.new()
    let a = newFlow(FlowCtx(), s)
    let b = newFlow(FlowCtx(), s)
    a.activity = nil
    b.activity = nil
    let live = pairNet.bindCircuit((first: a, second: b))
    discard b.restore(PhaseB)
    live.start()
    check a.isRunning and b.isRunning and a.state == Idle and b.state == PhaseB and b.dropped == 0
    waitFor live.close()

  test "FsmLiveCircuit.close waits for all drivers together":
    const pairNet = verified(block:
      var net = initCircuit()
      net.addPart("a", flow)
      net.addPart("b", flow)
      net
    )
    let gates = [
      Future[void].Raising([CancelledError]).init("first"),
      Future[void].Raising([CancelledError]).init("second"),
    ]
    let s = FsmScheduler.new()
    let a = newFlow(FlowCtx(cleanupGate: gates[0]), s)
    let b = newFlow(FlowCtx(cleanupGate: gates[1]), s)
    let live = pairNet.bindCircuit((a: a, b: b))
    live.start()
    a.post(Go)
    b.post(Go)
    waitFor live.close(1.milliseconds)
    check a.isClosed and b.isClosed
    check a.snapshot.endingActivities == 1 and b.snapshot.endingActivities == 1
    let ending = live.close()
    gates[1].complete()
    waitFor sleepAsync(1.milliseconds)
    check not ending.finished() and b.snapshot.endingActivities == 0
    gates[0].complete()
    waitFor ending.wait(1.seconds)
    check a.snapshot.endingActivities == 0

suite "Independent teardown waits":
  test "a close whose grace ends keeps the activity that still cleans up":
    proc run() =
      let gate = Future[void].Raising([CancelledError]).init("cleanup")
      let d = newFlow(FlowCtx(cleanupGate: gate))
      d.start(Go)
      waitFor d.close(1.milliseconds)
      check d.isClosed and d.snapshot.endingActivities == 1
      waitFor d.close(ZeroDuration)
      waitFor d.close(1.milliseconds)
      check d.snapshot.endingActivities == 1
      # The first close is over, and a new one still waits for the cleanup.
      let last = d.close()
      waitFor sleepAsync(2.milliseconds)
      check not last.finished()
      gate.complete()
      waitFor last.wait(1.seconds)
      check d.snapshot.endingActivities == 0
      waitFor d.close()
    run()

  test "an activity that closes its driver when it starts is still waited for":
    proc run() =
      let gate = Future[void].Raising([CancelledError]).init("cleanup")
      let d = newFlow(FlowCtx())
      let target {.cursor.} = d
      d.activity = proc(state: FlowState): Future[FlowTrigger] {.async: (raises: [CancelledError]).} =
        discard target.close(ZeroDuration)
        await noCancel gate
        return Next
      d.start(Go)
      check d.isClosed and d.snapshot.endingActivities == 1
      let last = d.close()
      waitFor sleepAsync(1.milliseconds)
      check not last.finished()
      gate.complete()
      waitFor last.wait(1.seconds)
      check d.snapshot.endingActivities == 0 and d.dropped == 0
    run()

  test "a pauseAt that onPause cancels leaves nothing in the driver":
    proc run() =
      let d = newFlow(FlowCtx())
      privateAccess(typeof(d))
      var request: Future[void].Raising([CancelledError])
      d.onPause = proc(state: FlowState) = request.cancelSoon()
      for round in 1 .. 3:
        request = d.pauseAt(PhaseA)
        if d.phase == Fresh: d.start(Go) else: d.resume(Back)
        check:
          request.cancelled() and not d.isRunning
          d.state == PhaseA and d.pausing.len == 0
        discard d.pause()
        request = d.pauseAt(PhaseB)
        d.resume(Next)
        check request.cancelled() and d.state == PhaseB and d.pausing.len == 0
      d.onPause = nil
      waitFor d.close()
    run()

  test "pauseAt requests for one state keep independent grace periods":
    let gate = Future[void].Raising([CancelledError]).init("cleanup")
    let d = newFlow(FlowCtx(cleanupGate: gate))
    d.start(Go)
    let immediate = d.pauseAt(PhaseB, ZeroDuration)
    let delayed = d.pauseAt(PhaseB)
    d.post(Next)
    waitFor immediate.wait(1.seconds)
    check not delayed.finished()
    gate.complete()
    waitFor delayed.wait(1.seconds)
    waitFor d.close()

  test "a completed handoff cancels its warning even if the visit stays open":
    proc run() =
      let gate = Future[void].Raising([CancelledError]).init("cleanup")
      let nextGate = Future[void].Raising([CancelledError]).init("hold")
      let d = newFlow(FlowCtx(cleanupGate: gate, phaseBGate: nextGate))
      var warnings = 0
      d.onHandoffStall = proc(state: FlowState, count: int) = inc warnings
      d.handoffGrace = 20.milliseconds
      d.start(Go)
      d.post(Next)
      gate.complete()
      waitFor sleepAsync(40.milliseconds)
      check:
        not d.snapshot.waitingHandoff
        d.snapshot.activityActive and d.state == PhaseB
        warnings == 0
      waitFor d.close()
    run()

  test "a defect in onPause does not lose the pauseAt requests of the state (A04-02)":
    proc run(closing: bool) =
      let d = newFlow(FlowCtx())
      d.activity = nil
      var raises = true
      d.onPause = proc(state: FlowState) =
        if raises:
          raises = false
          raiseAssert "pause hook"
      d.start(Go)
      let first = d.pauseAt(PhaseB)
      let second = d.pauseAt(PhaseB)
      expect AssertionDefect:
        d.post(Next)
      check d.isPaused and d.state == PhaseB
      if closing:
        waitFor d.close()
        check first.cancelled() and second.cancelled()
      else:
        d.resume(Back)
        d.post(Next)
        waitFor first.wait(1.seconds)
        waitFor second.wait(1.seconds)
        check d.isPaused and d.state == PhaseB
        waitFor d.close()
    run(closing = true)
    run(closing = false)

  test "driver diagnostic counters are read-only":
    let d = newFlow(FlowCtx())
    check:
      not compiles(d.dropped = 0)
      not compiles(d.aborted = 0)
      not compiles(d.invalidEvents = 0)
      not compiles(d.unhandledEvents = 0)
      not compiles(d.skippedActivities = 0)
    waitFor d.close()

type PumpHook = enum
  hookStep, hookDrop, hookPause, hookResume, hookClose, hookInvalid, hookStall,
  hookDeadline, hookGroupDeadline, hookActivity, hookFactory

proc closing(
    d: PumpDriver,
    released: ptr int,
    seen: ptr seq[int],
    fired: Future[void].Raising([CancelledError]),
): proc() {.gcsafe, raises: [].} =
  ## Closes `d`, and then reads its own environment, which holds the token.
  let token = Token(released: released)
  result = proc() {.gcsafe, raises: [].} =
    discard d.close(ZeroDuration)
    if token.released == released:
      seen[].add(released[])
    if not fired.finished():
      fired.complete()

proc closeFrom(driver, other: PumpDriver, hook: PumpHook, act: proc() {.gcsafe, raises: [].}) =
  ## Sets one hook of `driver` that calls `act`.
  let d {.cursor.} = driver
  case hook
  of hookStep:
    d.onStep = proc(ev: PumpTrigger, fired: PumpFired) =
      act()
  of hookDrop:
    d.onDrop = proc(ev: PumpTrigger) = act()
  of hookPause:
    d.onPause = proc(state: PumpState) = act()
  of hookResume:
    d.onResume = proc(state: PumpState) = act()
  of hookClose:
    d.onClose = proc(state: PumpState) = act()
  of hookInvalid:
    d.activity = fallingPump
    d.onInvalidEvent = proc(state: PumpState, ev: PumpTrigger) = act()
  of hookStall:
    d.activity = slowPump
    d.handoffGrace = 1.milliseconds
    d.onHandoffStall = proc(state: PumpState, count: int) = act()
  of hookDeadline, hookGroupDeadline:
    let deadline = proc(): Moment {.gcsafe, raises: [].} =
      act()
      Moment.high
    if hook == hookDeadline:
      d.at(Low, deadline, Cut)
    else:
      d.atGroup("wet", deadline, Cut)
  of hookActivity:
    d.activity = proc(state: PumpState): PumpFuture =
      act()
      idlePump(state)
  of hookFactory:
    d.wire(Tick, other, proc(): PumpTrigger =
      act()
      Cut
    )

proc installClosing(
    d, other: PumpDriver,
    hook: PumpHook,
    released: ptr int,
    seen: ptr seq[int],
    fired: Future[void].Raising([CancelledError]),
) =
  # A proc of its own: after it returns, only the hook of `d` holds the closure.
  d.closeFrom(other, hook, closing(d, released, seen, fired))

suite "Driver lifetime":
  test "a driver that nobody closes is free when its old activity ends":
    proc run(released: ptr int, viaFinal: bool) =
      let gate = Future[void].Raising([CancelledError]).init("cleanup")
      let d = newFsmDriver(flow, Token(released: released), FlowTrigger)
      d.activity = proc(state: FlowState): Future[FlowTrigger] {.async: (raises: [CancelledError]).} =
        await noCancel gate
        return Next
      d.start(Go)
      if viaFinal:
        d.post(Timeout)
        check d.isFinal
      else:
        waitFor d.pause(ZeroDuration)
      check d.snapshot.endingActivities == 1
      gate.complete()
      waitFor sleepAsync(5.milliseconds)
      check d.snapshot.endingActivities == 0
    for viaFinal in [false, true]:
      var released = 0
      run(addr released, viaFinal)
      waitFor sleepAsync(1.milliseconds)
      check released == 1

  test "no future of a driver keeps it alive when the future has ended":
    # Each of these futures has a cancel callback that holds the driver, or the
    # wait for its teardown. Only a closed driver may need `close` for that.
    type Path = enum
      pausePending, closePending, pauseAtCompleted, pauseAtCancelled,
      pauseAtCancelledInTeardown, pauseAtCancelledThenClosed, waitFinalCancelled
    proc run(path: Path, released: ptr int) =
      let gate = Future[void].Raising([CancelledError]).init("cleanup")
      let d = newFsmDriver(flow, Token(released: released), FlowTrigger)
      if path in {pausePending, closePending, pauseAtCancelledInTeardown}:
        d.activity = proc(state: FlowState): Future[FlowTrigger] {.async: (raises: [CancelledError]).} =
          await noCancel gate
          return Next
      d.start(Go)
      case path
      of pausePending, closePending:
        let ending = if path == pausePending: d.pause() else: d.close(1.hours)
        waitFor sleepAsync(1.milliseconds)
        check not ending.finished()
        gate.complete()
        waitFor ending
      of pauseAtCompleted:
        let done = d.pauseAt(PhaseB)
        d.post(Next)
        waitFor done
      of pauseAtCancelledInTeardown:
        let done = d.pauseAt(PhaseB)
        d.post(Next)
        check d.isPaused and not done.finished()
        waitFor done.cancelAndWait()
        check done.cancelled() and not gate.finished()
        gate.complete()
      of pauseAtCancelled, pauseAtCancelledThenClosed:
        let done = d.pauseAt(PhaseB)
        waitFor done.cancelAndWait()
        d.post(Next)
        check done.cancelled() and d.isRunning # The request is gone.
        if path == pauseAtCancelledThenClosed:
          waitFor d.close()
      of waitFinalCancelled:
        let done = d.waitFinal()
        waitFor done.cancelAndWait()
        check done.cancelled()
    for path in Path:
      checkpoint $path
      var released = 0
      run(path, addr released)
      waitFor sleepAsync(2.milliseconds)
      check released == 1

  test "a stall report in the poll that ends the old activity starts the next one":
    proc run() =
      for round in 0 ..< 5:
        let c = PumpCtx()
        let d = newFsmDriver(pump, c, PumpTrigger)
        let highStarted = Future[void].Raising([CancelledError]).init("highStarted")
        d.handoffGrace = 6.milliseconds
        d.onHandoffStall = proc(state: PumpState, count: int) = discard
        d.activity = proc(state: PumpState): PumpFuture =
          c.log.add($state)
          if state == High and not highStarted.finished():
            highStarted.complete()
          slowPump(state)
        d.start()
        d.post(Rise)
        waitFor sleepAsync(1.milliseconds)
        # A busy callback: the cleanup and the stall timer expire in one poll.
        let busyUntil = Moment.now() + 12.milliseconds
        while Moment.now() < busyUntil:
          discard
        waitFor highStarted.wait(2.seconds)
        check:
          c.log == @["Low", "High"]
          d.snapshot.activityActive and not d.snapshot.waitingHandoff
        waitFor d.close()
    run()

  test "pruning the ended activities during a handoff keeps the next activity":
    proc run() =
      let c = PumpCtx()
      let d = newFsmDriver(pump, c, PumpTrigger)
      let gate = Future[void].Raising([CancelledError]).init("cleanup")
      d.activity = proc(state: PumpState): Future[PumpTrigger] {.async: (raises: [CancelledError]).} =
        c.log.add($state)
        await noCancel gate
        await sleepAsync(1.hours)
        return Cut
      d.start()
      d.post(Rise)
      check d.snapshot.waitingHandoff
      # Prunes between each two callbacks of the event loop, so also between the
      # end of the activity and the callback that reports it.
      privateAccess(typeof(d))
      privateAccess(typeof(d.endingActivities[0]))
      let target {.cursor.} = d
      var left = 60
      var tick: CallbackFunc
      tick = proc(udata: pointer) {.gcsafe, raises: [].} =
        target.endingActivities.keepItIf(not it.future.finished())
        dec left
        if left > 0:
          callSoon(tick)
      callSoon(tick)
      gate.complete()
      waitFor sleepAsync(5.milliseconds)
      tick = nil
      check left == 0 and c.log == @["Low", "High"]
      waitFor d.close()
    run()

  test "a hook that closes its driver stays alive until it returns":
    proc run(hook: PumpHook, released: ptr int, seen: ptr seq[int]) =
      let s = FsmScheduler.new()
      let d = newFsmDriver(pump, PumpCtx(), PumpTrigger, s)
      let other = newFsmDriver(pump, PumpCtx(), PumpTrigger, s)
      let fired = Future[void].Raising([CancelledError]).init("hookFired")
      d.installClosing(other, hook, released, seen, fired)
      if hook == hookDrop:
        d.post(Rise)
      d.start()
      if hook in {hookResume, hookPause}:
        waitFor d.pause()
        d.resume()
      if hook == hookClose:
        waitFor d.close()
      if hook in {hookStep, hookStall, hookFactory}:
        d.post(Rise)
      waitFor fired.wait(2.seconds)
      check d.isClosed
      waitFor d.close()
      waitFor other.close()
    for hook in PumpHook:
      checkpoint $hook
      var released = 0
      var seen: seq[int]
      run(hook, addr released, addr seen)
      waitFor sleepAsync(1.milliseconds)
      check:
        seen == @[0] # The token was alive after the close,
        released == 1 # and the close released it.

  test "an onLivelock hook that clears or replaces itself stays alive until it returns (L24B-01)":
    proc install(s: FsmScheduler, released: ptr int, seen: ptr seq[int], replace: bool) =
      # A proc of its own: after it returns, only the field of `s` holds the closure.
      let token = Token(released: released)
      let target {.cursor.} = s
      s.onLivelock = proc(info: FsmLivelock) =
        if replace:
          target.onLivelock = proc(info: FsmLivelock) = discard
        else:
          target.onLivelock = nil
        if token.released == released:
          seen[].add(released[])
    proc run(released: ptr int, seen: ptr seq[int], replace: bool) =
      let s = FsmScheduler.new(limit = 4)
      let c = LoopCtx()
      let d = newFsmDriver(echoLoop, c, EchoLoopTrigger, s)
      c.d = d
      s.install(released, seen, replace)
      d.start()
      d.post(Tick)
      check s.livelocks == 1 and d.isPaused
      if replace:
        check not s.onLivelock.isNil
      else:
        check s.onLivelock.isNil
      s.onLivelock = nil
      c.d = nil
      waitFor d.close()
    for replace in [false, true]:
      var released = 0
      var seen: seq[int]
      run(addr released, addr seen, replace)
      check:
        seen == @[0] # The token was alive after the hook cleared or replaced the field,
        released == 1 # and the end of the hook released it.

  test "a deadline can add a timer to the visit that it opens":
    proc run() =
      let d = newFsmDriver(pump, PumpCtx(), PumpTrigger)
      let target {.cursor.} = d
      var adding = true
      d.at(Low, proc(): Moment =
        if adding:
          adding = false
          for i in 0 ..< 20: # Enough to move the list to new memory.
            target.at(Low, proc(): Moment = Moment.fromNow(1.hours), Cut)
        Moment.fromNow(1.hours), Cut)
      d.start()
      check d.snapshot.armedTimers == 1
      waitFor d.pause()
      d.resume()
      check d.snapshot.armedTimers == 21
      waitFor d.close()
    run()

  test "a timer registered during an open visit waits for the next visit (L8B-03)":
    proc run() =
      let d = newFsmDriver(pump, PumpCtx(), PumpTrigger)
      d.start()
      d.after(Low, 1.hours, Cut)
      d.afterGroup("wet", 1.hours, Cut)
      d.start()
      check d.snapshot.armedTimers == 0 and d.snapshot.armedGroupTimers == 0
      waitFor d.pause()
      d.resume()
      check d.snapshot.armedTimers == 1 and d.snapshot.armedGroupTimers == 1
      waitFor d.close()
    run()

  test "a close inside a step finishes the step and then calls onClose":
    proc run(event: PumpTrigger, final: bool) =
      let c = PumpCtx()
      let s = FsmScheduler.new()
      let d = newFsmDriver(pump, c, PumpTrigger, s)
      let other = newFsmDriver(pump, PumpCtx(), PumpTrigger, s)
      d.wire(Tick, other, Cut)
      let target {.cursor.} = d
      c.inTick = proc() =
        discard target.close()
        target.post(Fall)
        c.log.add("effect")
      d.onStep = proc(ev: PumpTrigger, fired: PumpFired) =
        c.log.add("step " & $ev)
        if final:
          discard target.close()
      d.onPause = proc(state: PumpState) = c.log.add("pause")
      d.onClose = proc(state: PumpState) = c.log.add("close in " & $state)
      let finished = d.waitFinal()
      s.cascade do ():
        d.start()
        other.start()
      d.post(event)
      waitFor sleepAsync(1.milliseconds)
      check:
        d.isClosed and d.onClose.isNil and d.onStep.isNil
        other.state == Low # A closed driver has no wires.
      if final:
        # The step reached the final state before the close.
        check c.log == @["step Cut"] and finished.completed()
      else:
        check c.log == @["effect", "step Rise", "close in High"]
        check finished.cancelled() and d.dropped == 1
      c.inTick = nil
      waitFor other.close()
    run(Rise, false)
    run(Cut, true)

  test "a pause and a close in one step call onPause and then onClose":
    # Where a pause and a close can meet in one step. Each row gives the log.
    type Place = enum
      inOnPause, inOnPauseWithStep, inFactory, pauseInFactory, pauseThenClose,
      pauseResumeClose, inStartFactory
    proc run(place: Place): seq[string] =
      let c = PumpCtx()
      let s = FsmScheduler.new()
      let d = newFsmDriver(pump, c, PumpTrigger, s)
      let other = newFsmDriver(pump, PumpCtx(), PumpTrigger, s)
      let boot = newFlow(FlowCtx(), s)
      let target {.cursor.} = d
      let started {.cursor.} = boot
      d.onStep = proc(ev: PumpTrigger, fired: PumpFired) =
        c.log.add("step")
        if place in {pauseThenClose, pauseResumeClose}:
          if place == pauseResumeClose:
            target.resume()
          discard target.close(ZeroDuration)
      d.onPause = proc(state: PumpState) =
        c.log.add("pause in " & $state)
        if place in {inOnPause, inOnPauseWithStep}:
          discard target.close(ZeroDuration)
      d.onClose = proc(state: PumpState) = c.log.add("close in " & $state)
      case place
      of inOnPause:
        discard
      of inOnPauseWithStep, pauseThenClose, pauseResumeClose:
        c.inTick = proc() =
          c.log.add("effect")
          discard target.pause(ZeroDuration)
      of inFactory, pauseInFactory:
        d.wire(Tick, other, proc(): PumpTrigger =
          c.log.add("factory")
          if place == inFactory:
            discard target.close(ZeroDuration)
          else:
            discard target.pause(ZeroDuration)
          Cut
        )
      of inStartFactory:
        boot.onPause = proc(state: FlowState) =
          c.log.add("pause in " & $state)
          discard started.close(ZeroDuration)
        boot.onClose = proc(state: FlowState) = c.log.add("close in " & $state)
        boot.wire(Boot, other, proc(): PumpTrigger =
          c.log.add("factory")
          discard started.pause(ZeroDuration)
          Cut
        )
      s.cascade do ():
        d.start()
        other.start()
      case place
      of inOnPause: waitFor d.pause()
      of inStartFactory: boot.start()
      else: d.post(Rise)
      let closed = if place == inStartFactory: boot.isClosed else: d.isClosed
      check closed == (place != pauseInFactory)
      if closed:
        check:
          (if place == inStartFactory: boot.onPause.isNil else: d.onPause.isNil)
          (if place == inStartFactory: boot.onClose.isNil else: d.onClose.isNil)
      result = c.log
      c.inTick = nil
      waitFor d.close()
      waitFor boot.close()
      waitFor other.close()
    check:
      run(inOnPause) == @["pause in Low", "close in Low"]
      run(inOnPauseWithStep) == @["effect", "step", "pause in High", "close in High"]
      run(inFactory) == @["factory", "step", "close in High"]
      run(pauseInFactory) == @["factory", "step", "pause in High"]
      run(pauseThenClose) == @["effect", "step", "pause in High", "close in High"]
      run(pauseResumeClose) == @["effect", "step", "pause in High", "close in High"]
      run(inStartFactory) == @["factory", "pause in Idle", "close in Idle"]

  test "onClose runs one time, and only for a driver that has begun and is not final":
    proc run(prepare: proc(d: PumpDriver)): seq[string] =
      let d = newFsmDriver(pump, PumpCtx(), PumpTrigger)
      var log: seq[string]
      d.onPause = proc(state: PumpState) = log.add("pause in " & $state)
      d.onClose = proc(state: PumpState) = log.add("close in " & $state)
      prepare(d)
      log.setLen(0)
      waitFor d.close()
      waitFor d.close()
      check d.phase == Closed
      log
    check:
      run(proc(d: PumpDriver) = discard).len == 0
      run(proc(d: PumpDriver) = d.start()) == @["close in Low"]
      run(proc(d: PumpDriver) = d.start(Rise)) == @["close in High"]
      run(proc(d: PumpDriver) = discard d.restore(High)) == @["close in High"]
      run(proc(d: PumpDriver) = d.start(Cut)).len == 0
      run(proc(d: PumpDriver) = discard d.restore(Off)).len == 0
      run(proc(d: PumpDriver) =
        d.start()
        waitFor d.pause()) == @["close in Low"]

  test "a close in an effect frees the driver while its activity still cleans up":
    proc run(released: ptr int, gate: Future[void].Raising([CancelledError]), hook: PumpHook) =
      let s = FsmScheduler.new()
      # Only the driver holds the context with the token.
      let d = newFsmDriver(
        pump, PumpCtx(token: Token(released: released)), PumpTrigger, s)
      let other = newFsmDriver(pump, PumpCtx(), PumpTrigger, s)
      d.activity = shielded(gate)
      let target {.cursor.} = d
      if hook == hookFactory:
        d.wire(Tick, other, proc(): PumpTrigger =
          discard target.close(ZeroDuration)
          Cut
        )
      else:
        d.ctx.inTick = proc() = discard target.close(ZeroDuration)
      d.start()
      d.post(Rise)
      check d.isClosed and d.snapshot.endingActivities == 1
      # No callback of the driver is left on the activity.
      privateAccess(typeof(d))
      privateAccess(typeof(d.endingActivities[0]))
      check d.endingActivities.allIt(it.callback.isNil)
      d.ctx.inTick = nil
      waitFor other.close()
    for hook in [hookStep, hookFactory]:
      let gate = Future[void].Raising([CancelledError]).init("cleanup")
      var released = 0
      run(addr released, gate, hook)
      waitFor sleepAsync(1.milliseconds)
      check released == 1 and not gate.finished()
      gate.complete()
      waitFor sleepAsync(1.milliseconds)
      check released == 1

  test "a second close waits for the teardown that is left":
    let gate = Future[void].Raising([CancelledError]).init("cleanup")
    let d = newFlow(FlowCtx(cleanupGate: gate))
    d.start(Go)
    let first = d.close()
    let second = d.close()
    let bounded = d.close(1.milliseconds)
    waitFor bounded
    check not first.finished() and not second.finished()
    gate.complete()
    waitFor first.wait(1.seconds)
    waitFor second.wait(1.seconds)

machine basin(zoned: bool):
  initial Filling
  final Drained
  if zoned:
    group busy = {Filling, Mixing}
  Filling -- Stir --> Mixing
  {Filling, Mixing} -- Drain --> Drained
  triggers Filling, {Stir, Drain}
  triggers Mixing, Drain

const zonedBasin = basin(true)

type BasinCtx = ref object

drive zonedBasin(c: BasinCtx):
  afterGroup busy, 12.milliseconds, Drain

drive BasinMachine(c: BasinCtx):
  atGroup busy, Moment.fromNow(12.milliseconds), Drain

machine clock:
  initial Early
  final Rung
  group wait = {Early, Late}
  Early -- Turn --> Late
  {Early, Late} -- Ring --> Rung
  triggers Early, {Turn, Ring}
  triggers Late, Ring

machine private spare(c: bool):
  initial Filling
  final Drained
  group busy = {Filling}
  Filling -- Drain --> Drained
  triggers Filling, Drain

# A typo in the name of a group, on a machine that the compiler does not know.
let spareLet = spare(true)
var spareVar = spare(true)

drive spareLet(c: BasinCtx):
  afterGroup bussy, 1.hours, Drain

drive spareVar(c: BasinCtx):
  atGroup "bussy", Moment.high, Drain

drive SpareMachine(c: BasinCtx):
  afterGroup bussy, 1.hours, Drain

# `after` with the name of a group, whose set of states has the same name.
drive ClockMachine(c: BasinCtx):
  after wait, 1.hours, Ring

suite "Group clauses at run time":
  test "a group timer survives a transition inside the group and then fires":
    let c = BasinCtx()
    for d in [newZonedBasin(c), newBasinMachine(basin(true), c)]:
      d.start()
      d.post(Stir)
      check d.state == Mixing and d.snapshot.armedGroupTimers == 1
      waitFor d.waitFinal().wait(2.seconds)
      check d.state == Drained and d.snapshot.armedGroupTimers == 0
      waitFor d.close()

  test "afterGroup and atGroup of a driver open one visit for the group":
    proc run(fixedDelay: bool) =
      let d = newFsmDriver(pump, PumpCtx(), PumpTrigger)
      if fixedDelay:
        d.afterGroup("wet", 12.milliseconds, Cut)
        d.atGroup("wet", proc(): Moment = Moment.high, Cut)
      else:
        d.afterGroup("wet", InfiniteDuration, Cut)
        d.atGroup("wet", proc(): Moment = Moment.fromNow(12.milliseconds), Cut)
      d.start()
      check d.snapshot.armedGroupTimers == 1
      d.post(Rise)
      check d.state == High and d.snapshot.armedGroupTimers == 1
      waitFor d.waitFinal().wait(2.seconds)
      check d.state == Off
      waitFor d.close()
      d.afterGroup("absent", ZeroDuration, Cut) # Nothing after a close.
      d.atGroup("absent", nil, Cut)
    run(true)
    run(false)

  test "inGroup follows the state in each phase":
    let d = newFlow(FlowCtx())
    d.activity = nil
    check d.phase == Fresh and not d.inGroup("work")
    d.start(Go)
    check d.inGroup("work")
    d.post(Next)
    check d.state == PhaseB and d.inGroup("work")
    waitFor d.pause()
    check d.inGroup("work")
    d.resume(Finish)
    check d.isFinal and not d.inGroup("work")
    waitFor d.close()
    check not d.inGroup("work")
    var text = ""
    try:
      discard d.inGroup("wrok")
    except AssertionDefect as e:
      text = e.msg
    check text == "unknown group `wrok` (groups: work)"

  test "a delay below zero fires at once and does not overflow the clock":
    proc run() =
      for delay in [Duration.low, nanoseconds(-1)]:
        let d = newFlow(FlowCtx())
        d.activity = nil
        d.after(PhaseA, delay, Next)
        d.at(PhaseB, proc(): Moment = Moment.low, Back)
        d.start(Go)
        let atB = d.pauseAt(PhaseB)
        waitFor atB.wait(1.seconds)
        check d.state == PhaseB
        d.resume()
        let atA = d.pauseAt(PhaseA)
        waitFor atA.wait(1.seconds)
        check d.state == PhaseA
        waitFor d.close(delay)
        let grouped = newFlow(FlowCtx())
        grouped.activity = nil
        grouped.afterGroup("work", delay, Timeout)
        grouped.start(Go)
        waitFor grouped.waitFinal().wait(1.seconds)
        waitFor grouped.close()
        let gate = Future[void].Raising([CancelledError]).init("cleanup")
        let stalled = newFlow(FlowCtx(cleanupGate: gate))
        let stalledOnce = Future[void].Raising([CancelledError]).init("stalledOnce")
        var stalls = 0
        stalled.onHandoffStall = proc(state: FlowState, count: int) =
          inc stalls
          if not stalledOnce.finished():
            stalledOnce.complete()
        stalled.handoffGrace = delay
        stalled.start(Go)
        stalled.post(Next)
        waitFor stalledOnce.wait(2.seconds)
        check stalls == 1 and stalled.snapshot.waitingHandoff
        gate.complete()
        waitFor stalled.close()
    run()

  test "afterGroup and atGroup refuse an unknown name and a nil deadline":
    let d = newFsmDriver(pump, PumpCtx(), PumpTrigger)
    expect AssertionDefect:
      d.afterGroup("absent", ZeroDuration, Cut)
    expect AssertionDefect:
      d.atGroup("absent", proc(): Moment = Moment.high, Cut)
    expect AssertionDefect:
      d.atGroup("wet", nil, Cut)
    waitFor d.close()

  test "a mistyped group name stops the constructor for every form of machine":
    template message(code: untyped): string =
      var text = ""
      try:
        discard code
      except AssertionDefect as e:
        text = e.msg
      text
    let c = BasinCtx()
    check:
      message(newSpareLet(c)) == "unknown group `bussy` (groups: busy)"
      message(newSpareVar(c)) == "unknown group `bussy` (groups: busy)"
      message(newSpareMachine(spare(true), c)) == "unknown group `bussy` (groups: busy)"
      # A machine of the type that has no such group is a mistake too.
      message(newBasinMachine(basin(false), c)) == "unknown group `busy`"

  test "after with the name of a group stops and names afterGroup":
    var text = ""
    try:
      discard newClockMachine(clock, BasinCtx())
    except AssertionDefect as e:
      text = e.msg
    check text ==
      "`wait` is a group; write `afterGroup wait, ...` for one timer over the group, " &
      "or `after {State, ...}, ...` for one in each state"

  test "handoffGrace fires once across rapid state visits and skippedActivities counts skipped visits (P02-01, P02-02)":
    proc run() =
      let gate = Future[void].Raising([CancelledError]).init("cleanup")
      let c = FlowCtx(cleanupGate: gate)
      let d = newFlow(c)
      d.handoffGrace = 20.milliseconds
      var stalls: seq[(FlowState, int)]
      d.onHandoffStall = proc(state: FlowState, count: int) =
        stalls.add((state, count))
      d.start(Go)
      # Leave PhaseA while cleanupGate hangs, then hop rapidly (every 5 ms < 20 ms grace)
      # across 8 visits (~40 ms total). Cumulative grace must still fire once, and each
      # skipped waitingHandoff visit must increment skippedActivities.
      d.post(Next)
      for i in 0 ..< 8:
        waitFor sleepAsync(5.milliseconds)
        d.post(if (i mod 2) == 0: Back else: Next)
      waitFor sleepAsync(15.milliseconds)
      check:
        stalls.len == 1
        stalls[0][1] == 1
        d.skippedActivities == 8
        d.snapshot.skippedActivities == 8
        "skippedActivities=8" in $d.snapshot()
      # Continuing to hop does not spam onHandoffStall for the same stuck activity.
      d.post(Back)
      waitFor sleepAsync(25.milliseconds)
      check stalls.len == 1 and d.skippedActivities == 9
      gate.complete()
      waitFor d.close()
    run()

  test "onAbort can post a recovery trigger and resume restarts relative group timers (P02-07, P02-08)":
    proc run() =
      let d = newFlow(FlowCtx())
      var running: Future[FlowTrigger].Raising([CancelledError])
      d.activity = proc(
          s: FlowState
      ): Future[FlowTrigger].Raising([CancelledError]) {.gcsafe, raises: [].} =
        if s == PhaseA:
          running = Future[FlowTrigger].Raising([CancelledError]).init("ext-cancel")
          return running
        nil
      d.onAbort = proc(s: FlowState) =
        if s == PhaseA:
          d.post(Timeout)
      d.start(Go)
      check d.state == PhaseA and not running.isNil
      running.cancelSoon()
      waitFor sleepAsync(ZeroDuration)
      check d.aborted == 1 and d.state == Done and d.isFinal
      waitFor d.close()

      # Relative group timer restarts from zero after pause + resume.
      let d2 = newFlow(FlowCtx())
      d2.activity = nil
      d2.afterGroup("work", 35.milliseconds, Timeout)
      d2.start(Go)
      waitFor sleepAsync(15.milliseconds)
      waitFor d2.pause()
      waitFor sleepAsync(30.milliseconds)
      check d2.isPaused and d2.state == PhaseA
      d2.resume()
      waitFor sleepAsync(15.milliseconds)
      # Only 15 ms elapsed since resume (< 35 ms), so group timer has not fired yet.
      check d2.isRunning and d2.state == PhaseA
      waitFor d2.waitFinal().wait(1.seconds)
      check d2.state == Done
      waitFor d2.close()
    run()

type
  UnhS = enum UnhA, UnhDone
  UnhT = enum UnhPing, UnhStop
  UnhG = enum UnhAllow
  UnhM = FsmMachine[UnhS, UnhT, UnhG, FsmNoEffect]
  UnhCtx = ref object
    allow: bool

proc holds(c: UnhCtx, g: UnhG): bool {.gcsafe, raises: [].} = c.allow

suite "Driver SRE diagnostics":
  test "unhandledEvents counts both external and activity unhandled steps (P02-06)":
    proc run() =
      let gapped = UnhM.build(initial = UnhA, final = {UnhDone}):
        UnhA -- UnhPing[UnhAllow] --> UnhDone
        UnhA -- UnhStop --> UnhDone
        triggers UnhA, {UnhPing, UnhStop}
      let c = UnhCtx(allow: false)
      let d = newFsmDriver(gapped, c, UnhT)
      let gate = Future[void].Raising([CancelledError]).init("ping")
      d.activity = proc(s: UnhS): Future[UnhT] {.async: (raises: [CancelledError]).} =
        if s == UnhA:
          await gate
          return UnhPing
        return UnhStop
      d.start()
      d.post(UnhPing)
      check:
        d.unhandledEvents == 1
        d.snapshot.unhandledEvents == 1
        "unhandledEvents=1" in $d.snapshot()
        not d.snapshot.activityHalted
      gate.complete()
      waitFor sleepAsync(ZeroDuration)
      check:
        d.unhandledEvents == 2
        d.snapshot.unhandledEvents == 2
        d.snapshot.activityHalted
      waitFor d.close()
    run()

  test "an event the state does not accept counts in unhandledEvents (R03-02)":
    proc run() =
      let m = UnhM.build(initial = UnhA, final = {UnhDone}):
        UnhA -- UnhStop --> UnhDone
        triggers UnhA, {UnhStop}
      check m.verify().len == 0
      let d = newFsmDriver(m, UnhCtx(), UnhT)
      d.start()
      d.post(UnhPing)
      check d.state == UnhA and d.unhandledEvents == 1
      waitFor d.close()
    run()

  test "a driver resumed by another onPause after a livelock gets its own onPause first (R02-01)":
    proc run() =
      let s = FsmScheduler.new(limit = 6)
      let a = newFsmDriver(pump, PumpCtx(), PumpTrigger, s)
      let b = newFsmDriver(pump, PumpCtx(), PumpTrigger, s)
      let (first, second) = (a, b)
      var log: seq[string]
      a.onPause = proc(state: PumpState) =
        log.add("a pause")
        second.resume()
      b.onPause = proc(state: PumpState) = log.add("b pause")
      b.onResume = proc(state: PumpState) = log.add("b resume")
      a.onStep = proc(ev: PumpTrigger, fired: PumpFired) =
        if ev == Rise and second.state == Low:
          second.post(Rise)
        first.post(if ev == Rise: Fall else: Rise)
      a.start()
      b.start()
      a.post(Rise)
      check:
        s.livelocks == 1
        log == @["a pause", "b pause", "b resume"]
        a.isPaused and b.isRunning
      waitFor a.close()
      waitFor b.close()
    run()

  test "a state changing every poll still reports hung cleanup to onHandoffStall (R02-02)":
    proc run() =
      let gate = Future[void].Raising([CancelledError]).init("cleanup")
      let d = newFlow(FlowCtx(cleanupGate: gate))
      d.handoffGrace = 5.milliseconds
      var stalls = 0
      d.onHandoffStall = proc(state: FlowState, count: int) = inc stalls
      d.start(Go)
      d.after(PhaseA, ZeroDuration, Next)
      d.after(PhaseB, ZeroDuration, Back)
      d.post(Next)
      waitFor sleepAsync(50.milliseconds)
      check stalls == 1
      gate.complete()
      waitFor d.close()
    run()

  test "a hook catching a defect from its own cascade keeps what the batch queued (R02-05)":
    proc run() =
      let s = FsmScheduler.new()
      let d1 = newFlow(FlowCtx(), s)
      let d2 = newFlow(FlowCtx(), s)
      let d3 = newFlow(FlowCtx(), s)
      for each in [d1, d2, d3]:
        each.activity = nil
      var caught = false
      d1.onStep = proc(ev: FlowTrigger, fired: FlowFired) =
        try:
          s.cascade do ():
            d2.start()
            if not caught:
              raiseAssert "in the batch"
            d3.start()
        except AssertionDefect:
          caught = true
      d1.start(Go)
      check caught and d3.phase == Fresh and d2.isRunning
      for each in [d1, d2, d3]:
        waitFor each.close()
    run()

  test "an event in a cascade batch kept by a catching hook is delivered once (L8C-01)":
    proc run() =
      let s = FsmScheduler.new()
      let d1 = newFlow(FlowCtx(), s)
      let d2 = newFlow(FlowCtx(), s)
      for each in [d1, d2]:
        each.activity = nil
      d1.onStep = proc(ev: FlowTrigger, fired: FlowFired) =
        try:
          s.cascade do ():
            d2.start(Go)
            raiseAssert "in the batch"
        except AssertionDefect:
          discard
      d1.start(Go)
      check d2.isRunning and d2.state == PhaseA
      check d2.dropped == 0 and d2.unhandledEvents == 0
      for each in [d1, d2]:
        waitFor each.close()
    run()

machine sparse:
  initial Work
  final Over
  Work -- Leave --> Rest
  Rest -- Enter --> Work
  Work -- Stop --> Over
  triggers Work, {Leave, Stop}
  triggers Rest, Enter

type SparseCtx = ref object
  gate: Future[void].Raising([CancelledError])

drive sparse(c: SparseCtx):
  activity Work:
    await noCancel c.gate
    return Stop

suite "Sparse activity skippedActivities":
  test "skippedActivities does not count states with no activity clause (R02-03)":
    proc run() =
      let gate = Future[void].Raising([CancelledError]).init("cleanup")
      let d = newSparse(SparseCtx(gate: gate))
      d.start()
      d.post(Leave)
      check d.snapshot.waitingHandoff
      d.post(Enter)
      check d.skippedActivities == 0
      d.post(Leave)
      check d.skippedActivities == 1
      gate.complete()
      waitFor d.close()
    run()

  test "skippedActivities follows an activity assigned after drive (C01-01)":
    proc run() =
      let gate = Future[void].Raising([CancelledError]).init("cleanup")
      let d = newSparse(SparseCtx(gate: gate))
      d.activity = proc(
          state: SparseState
      ): Future[SparseTrigger] {.async: (raises: [CancelledError]).} =
        await noCancel gate
        return SparseTrigger.Stop
      d.start()
      d.post(Leave)
      check d.snapshot.waitingHandoff
      d.post(Enter)
      check d.skippedActivities == 1
      gate.complete()
      waitFor d.close()

      let gate2 = Future[void].Raising([CancelledError]).init("cleanup2")
      let d2 = newSparse(SparseCtx(gate: gate2))
      d2.start()
      d2.activity = nil
      d2.post(Leave)
      d2.post(Enter)
      check d2.snapshot.waitingHandoff
      d2.post(Leave)
      check d2.skippedActivities == 0
      gate2.complete()
      waitFor d2.close()
    run()

  test "multiple pauseAt waiters on same entry call beginPause once (L33B3-01)":
    proc run() =
      let s = FsmScheduler.new()
      let d = newFlow(FlowCtx(), s)
      d.activity = nil
      var pauses = 0
      d.onPause = proc(st: FlowState) =
        inc pauses
        if st == PhaseA:
          d.resume(Next)
      let r1 = d.pauseAt(PhaseA)
      let r2 = d.pauseAt(PhaseA)
      d.start(Go)
      waitFor r1.wait(2.seconds)
      waitFor r2.wait(2.seconds)
      check:
        pauses == 1
        d.isRunning
        d.state == PhaseB
        d.dropped == 0
      waitFor d.close()
    run()

  test "live.pause and live.close transition all parts before firing hooks (L33B3-02)":
    proc run() =
      func makeNet(): typeof(initCircuit()) =
        result = initCircuit()
        result.addPart("a", flow)
        result.addPart("b", flow)
      const vc = verified(makeNet())

      # 1. live.pause: da.onPause observes db already Paused; live.resume() resumes both cleanly.
      block:
        let s = FsmScheduler.new()
        let da = newFlow(FlowCtx(), s)
        let db = newFlow(FlowCtx(), s)
        da.activity = nil
        db.activity = nil
        let live = vc.bindCircuit((a: da, b: db))
        live.start()
        var order: seq[string]
        var bPausedDuringA = false
        da.onPause = proc(st: FlowState) =
          order.add("a.pause")
          bPausedDuringA = db.isPaused
          db.post(Go) # must drop because db is already Paused
          live.resume()
        db.onPause = proc(st: FlowState) = order.add("b.pause")
        da.onResume = proc(st: FlowState) = order.add("a.resume")
        db.onResume = proc(st: FlowState) = order.add("b.resume")
        waitFor live.pause()
        check:
          bPausedDuringA
          db.dropped == 1
          da.isRunning and db.isRunning
          order == @["a.pause", "b.pause", "a.resume", "b.resume"]
        waitFor live.close()

      # 2. live.close: da.onClose observes db already Closed; db.post drops and Defect still disconnects db.
      block:
        let s = FsmScheduler.new()
        let da = newFlow(FlowCtx(), s)
        let db = newFlow(FlowCtx(), s)
        da.activity = nil
        db.activity = nil
        let live = vc.bindCircuit((a: da, b: db))
        live.start()
        var bClosedDuringA = false
        da.onClose = proc(st: FlowState) =
          bClosedDuringA = db.isClosed
          db.post(Go)
          raiseAssert "boom in a.onClose"
        db.onClose = proc(st: FlowState) =
          raiseAssert "must not run after a.onClose defect"
        var caught = false
        try:
          waitFor live.close()
        except AssertionDefect:
          caught = true
        check:
          caught
          bClosedDuringA
          da.isClosed and db.isClosed
          db.dropped == 1
          db.onClose.isNil # finally disconnected db despite defect in da.onClose
    run()

  test "finishLivelock clears deferred pause flags when an earlier onPause defects (L34B3-01)":
    proc run() =
      let s = FsmScheduler.new(limit = 4)
      let da = newFlow(FlowCtx(), s)
      let db = newFlow(FlowCtx(), s)
      da.activity = nil
      db.activity = nil
      da.start(Go)
      db.start(Go)
      let aRef {.cursor.} = da
      let bRef {.cursor.} = db
      da.onStep = proc(ev: FlowTrigger, fired: FlowFired) =
        bRef.post(if bRef.state == PhaseA: Next else: Back)
      db.onStep = proc(ev: FlowTrigger, fired: FlowFired) =
        aRef.post(if aRef.state == PhaseA: Next else: Back)
      var bPauses = 0
      da.onPause = proc(st: FlowState) =
        raiseAssert "boom in da.onPause"
      db.onPause = proc(st: FlowState) =
        inc bPauses
      var caught = false
      try:
        da.post(Next)
      except AssertionDefect:
        caught = true
      check:
        caught
        da.isPaused and db.isPaused
        bPauses == 0
      # Subsequent pause() and resume() on db must not spuriously fire db.onPause.
      waitFor db.pause()
      check bPauses == 0
      db.resume()
      check:
        bPauses == 0
        db.isRunning
      waitFor da.close()
      waitFor db.close()
    run()

suite "Injectable FsmClock":
  test "virtual FsmClock drives Monotonic, Boottime, at/atGroup, handoffGrace, and FsmLiveCircuit close":
    type
      VirtTimer = ref object
        fireAt: int64
        domain: FsmClockDomain
        cancelled: bool
        fut: Future[void].Raising([CancelledError])

      VirtClock = ref object
        monoNs: int64
        bootNs: int64
        timers: seq[VirtTimer]

    proc newVirtClock(): (VirtClock, FsmClock) =
      let vc = VirtClock(monoNs: 1_000_000_000'i64, bootNs: 1_000_000_000'i64)
      let fc = FsmClock(
        now: proc(domain: FsmClockDomain): Moment {.gcsafe, raises: [].} =
          Moment.init(
            if domain == FsmClockDomain.Boottime: vc.bootNs else: vc.monoNs,
            Nanosecond,
          ),
        sleep: proc(
            delay: Duration, domain: FsmClockDomain
        ): Future[void].Raising([CancelledError]) {.gcsafe, raises: [].} =
          let f = Future[void].Raising([CancelledError]).init("virt.sleep")
          let base =
            if domain == FsmClockDomain.Boottime: vc.bootNs else: vc.monoNs
          let t = VirtTimer(
            fireAt: base + delay.nanoseconds, domain: domain, fut: f
          )
          f.cancelCallback = proc(udata: pointer) {.gcsafe, raises: [].} =
            t.cancelled = true
            t.fut = nil
          vc.timers.add(t)
          f,
      )
      (vc, fc)

    proc fireDue(vc: VirtClock) =
      while true:
        var idx = -1
        for i, t in vc.timers:
          if t.cancelled or t.fut.isNil or t.fut.finished():
            continue
          let cur =
            if t.domain == FsmClockDomain.Boottime: vc.bootNs else: vc.monoNs
          if t.fireAt <= cur:
            if idx < 0 or t.fireAt < vc.timers[idx].fireAt:
              idx = i
        if idx < 0:
          break
        let t = vc.timers[idx]
        t.cancelled = true
        let f = move(t.fut)
        if not f.isNil and not f.finished():
          f.cancelCallback = nil
          f.complete()
        poll()

    proc advance(vc: VirtClock, d: Duration) =
      vc.monoNs += d.nanoseconds
      vc.bootNs += d.nanoseconds
      vc.fireDue()

    proc suspendBoot(vc: VirtClock, d: Duration) =
      vc.bootNs += d.nanoseconds
      vc.fireDue()

    proc run() =
      # 1. Monotonic vs Boottime suspend + atGroup on drive-generated constructor.
      let (vc, fc) = newVirtClock()
      let d = newBasinMachine(basin(true), BasinCtx(), clock = fc)
      d.after(Mixing, 10.seconds, Drain, domain = FsmClockDomain.Boottime)
      d.after(Filling, 10.seconds, Stir, domain = FsmClockDomain.Monotonic)
      check d.clock == fc
      d.start()
      vc.suspendBoot(20.seconds) # Monotonic timer in Filling MUST NOT fire during suspend.
      check d.state == Filling
      vc.advance(10.seconds) # Monotonic fires -> Mixing!
      check d.state == Mixing
      vc.suspendBoot(10.seconds) # Boottime timer in Mixing FIRES across Doze suspend!
      check d.state == Drained
      waitFor d.close()

      # 2. Virtual handoffGrace stall + virtual bounded pause/close grace + FsmLiveCircuit.
      let (vc2, fc2) = newVirtClock()
      let s = FsmScheduler.new()
      let da = newFlow(FlowCtx(), s, clock = fc2)
      let db = newFlow(FlowCtx(), s, clock = fc2)
      let stuck = Future[void].Raising([]).init("stuck", {FutureFlag.OwnCancelSchedule})
      stuck.cancelCallback = nil
      da.activity = proc(st: FlowState): Future[FlowTrigger].Raising([CancelledError]) {.gcsafe, raises: [].} =
        proc runAct(): Future[FlowTrigger] {.async: (raises: [CancelledError]).} =
          await noCancel stuck
          FlowTrigger.Next
        runAct()
      db.activity = nil
      var stalls = 0
      da.handoffGrace = 5.seconds
      da.onHandoffStall = proc(st: FlowState, ending: int) =
        inc stalls
      func makeNet(): typeof(initCircuit()) =
        result = initCircuit()
        result.addPart("a", flow)
        result.addPart("b", flow)
      const verifiedFlowNet = verified(makeNet())
      let live = verifiedFlowNet.bindCircuit((a: da, b: db))
      check live.clock == fc2
      live.start()
      da.post(Go)
      da.post(Next) # Leaves PhaseA while stuck activity cleans up -> waitingHandoff!
      check da.snapshot.waitingHandoff and stalls == 0
      vc2.advance(5.seconds)
      check stalls == 1
      let closeFut = live.close(2.seconds)
      check not closeFut.finished()
      vc2.advance(2.seconds) # Virtual close grace expires immediately in 0ms real time!
      waitFor closeFut
      check da.isClosed and db.isClosed and da.snapshot.endingActivities == 1
      stuck.complete()
      waitFor live.close()
      check da.snapshot.endingActivities == 0

      # 3. bindCircuit rejects mixing injected FsmClock and nil (wall-clock) drivers.
      let s3 = FsmScheduler.new()
      let dm1 = newFlow(FlowCtx(), s3, clock = fc2)
      let dm2 = newFlow(FlowCtx(), s3)
      var mixedCaught = false
      try:
        discard verifiedFlowNet.bindCircuit((a: dm1, b: dm2))
      except AssertionDefect:
        mixedCaught = true
      check mixedCaught
      waitFor dm1.close()
      waitFor dm2.close()

      # 4. snapshot().visitOpenedAt / hasVisitOpenedAt tracks state visit entry natively across start, transition, pause, resume.
      let (vc4, fc4) = newVirtClock()
      let gate4 = Future[void].Raising([]).init("visit-age-gate", {FutureFlag.OwnCancelSchedule})
      gate4.cancelCallback = nil
      let d4 = newFlow(FlowCtx(), clock = fc4)
      d4.activity = proc(st: FlowState): Future[FlowTrigger].Raising([CancelledError]) {.gcsafe, raises: [].} =
        if st == PhaseA:
          proc act(): Future[FlowTrigger] {.async: (raises: [CancelledError]).} =
            await noCancel gate4
            FlowTrigger.Next
          return act()
        nil
      check not d4.snapshot.hasVisitOpenedAt
      vc4.advance(10.seconds)
      d4.start()
      check d4.snapshot.hasVisitOpenedAt
      check d4.snapshot.visitOpenedAt.epochNanoSeconds == vc4.monoNs
      vc4.advance(5.seconds)
      d4.post(Go)
      let enteredPhaseA = vc4.monoNs
      check d4.snapshot.hasVisitOpenedAt
      check d4.snapshot.visitOpenedAt.epochNanoSeconds == enteredPhaseA
      vc4.advance(20.seconds)
      # Pause times out while activity is still ending -> visitOpenedAt preserved while endingActivities > 0!
      let pf4 = d4.pause(5.seconds)
      vc4.advance(5.seconds)
      waitFor pf4
      check d4.snapshot.endingActivities == 1
      check d4.snapshot.hasVisitOpenedAt
      check d4.snapshot.visitOpenedAt.epochNanoSeconds == enteredPhaseA
      # Once activity unwinds while cleanly paused -> hasVisitOpenedAt becomes false!
      gate4.complete()
      poll()
      poll()
      check d4.snapshot.endingActivities == 0
      check not d4.snapshot.hasVisitOpenedAt
      # Resume opens a fresh visit at current monotonic time!
      vc4.advance(10.seconds)
      d4.resume()
      check d4.snapshot.hasVisitOpenedAt
      check d4.snapshot.visitOpenedAt.epochNanoSeconds == vc4.monoNs
      waitFor d4.close()

    run()
