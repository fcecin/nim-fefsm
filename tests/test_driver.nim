## Chronos driver tests: lifecycle (`FsmDriverPhase`, `start`, `pause`, `resume`,
## `restore`, `pauseAt`, `waitFinal`, `close`), state and group timers, `FsmHandoffMode`
## (Sequential vs Concurrent), `onInvalidEvent` contract safety, `onAbort`,
## `onDrop`, `onStep`, shared `FsmScheduler` cascades & livelock limits.

import std/[importutils, random, sequtils, strutils, unittest]
import fefsm, fefsm/fsm_driver
from fefsm/fsm_composition import initCircuit, addPart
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

      sched.cascade:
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
          sched.cascade:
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
      sched.cascade:
        d.start()
        check d.phase == Starting and not d.isRunning
        let visit = d.snapshot.visit
        discard d.pause()
        check d.phase == Fresh and d.snapshot.visit == visit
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
      sched.cascade:
        d2.resume()
        discard d2.pause()
        check d2.phase == Paused
        d2.start() # A paused driver has begun, so this does nothing.
        check d2.phase == Paused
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
        sched.cascade:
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
      sched.cascade:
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
      sched1.cascade:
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
        sched6.cascade:
          dFail.resume()
          dLost.start()
      check cLost.log.len == 0
      # Retry inside `cascade:` — must still boot dLost!
      sched6.cascade:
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

      # 3. Re-entrant settle livelock (activity calling d.start() and returning nil) hits jobLimit.
      #    The settle job runs again in the recovery and does the same, so this one raises.
      let sched = FsmScheduler.new(limit = 8)
      let c3 = FlowCtx()
      let d3 = newFlow(c3, sched)
      d3.activity = proc(
          s: FlowState
      ): Future[FlowTrigger].Raising([CancelledError]) {.gcsafe, raises: [].} =
        d3.start()
        nil
      var message = ""
      try:
        d3.start(Go)
      except AssertionDefect as e:
        message = e.msg
      check:
        "(livelock) in the recovery from another livelock" in message
        sched.livelocks == 2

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
      sched.cascade:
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
      s.cascade:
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

  test "an exception in a cascade block takes the batch back":
    proc run(restored, defect: bool) =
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
        s.cascade:
          if restored: d.resume(Next) else: d.start(Go)
          check d.phase == Starting
          if c.log.len == 0:
            if defect:
              raiseAssert "in the block"
            raise newException(ValueError, "in the block")
          other.start()
      except ValueError as e:
        message = e.msg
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
      for defect in [false, true]:
        run(restored, defect)

  test "an exception in a cascade block of asynchronous code takes the batch back":
    proc run() {.async.} =
      let s = FsmScheduler.new()
      let c = FlowCtx()
      let d = newFlow(c, s)
      await sleepAsync(1.milliseconds)
      try:
        s.cascade:
          d.start(Go)
          raise newException(ValueError, "in the block")
      except ValueError as e:
        await sleepAsync(1.milliseconds)
        doAssert e.msg == "in the block" and d.phase == Fresh and c.log.len == 0
        # The handler can use the scheduler again, with this exception current.
        s.cascade:
          d.start(Go)
        doAssert d.isRunning and d.snapshot.activityActive
      await d.close()
    waitFor run()

  test "a return and a break in a cascade block run the batch":
    proc leaveBy(s: FsmScheduler, d: FlowDriver, returns: bool) =
      for _ in 0 .. 0:
        s.cascade:
          d.start()
          if returns: return else: break
    proc run() =
      let s = FsmScheduler.new()
      for returns in [false, true]:
        let d = newFlow(FlowCtx(), s)
        s.leaveBy(d, returns)
        check d.isRunning and d.ctx.log == @["boot"]
        waitFor d.close()
        let inHandler = newFlow(FlowCtx(), s)
        try:
          raise newException(ValueError, "outside")
        except ValueError:
          s.leaveBy(inHandler, returns)
        check inHandler.isRunning
        waitFor inHandler.close()
      check s.lostStartGen == 0
    run()

  test "an exception in an inner cascade block leaves the batch to the outer one":
    proc run() =
      let s = FsmScheduler.new()
      let d = newFlow(FlowCtx(), s)
      let inner = newFlow(FlowCtx(), s)
      s.cascade:
        d.start()
        try:
          s.cascade:
            inner.start()
            raise newException(ValueError, "inner")
        except ValueError:
          check d.phase == Starting and inner.phase == Starting
      check d.isRunning and inner.isRunning and s.lostStartGen == 0
      let missing: FsmScheduler = nil
      expect AssertionDefect:
        missing.cascade:
          discard
      waitFor d.close()
      waitFor inner.close()
    run()

  test "a driver that waits for its start in onLivelock is not a fresh one":
    proc run() =
      let s = FsmScheduler.new(limit = 1)
      let d = newFlow(FlowCtx(), s)
      let target {.cursor.} = d
      var net = initCircuit()
      net.addPart("only", flow)
      var refused: seq[string]
      d.onDrop = proc(ev: FlowTrigger) =
        if target.dropped < 65: target.post(ev) else: target.start(Go)
      s.onLivelock = proc(info: FsmLivelock) =
        doAssert target.phase == Starting and target.snapshot.phase == Starting
        try:
          discard target.restore(PhaseA)
        except AssertionDefect as e:
          refused.add(e.msg)
        try:
          net.bindCircuit((only: target))
        except AssertionDefect as e:
          refused.add(e.msg)
      d.post(Go)
      check:
        refused.len == 2 and "`restore` must be called" in refused[0]
        "has begun" in refused[1]
        d.isRunning and s.livelocks == 1
        s.abortGen == 1 and s.lostStartGen == 0
      s.onLivelock = nil
      d.onDrop = nil
      waitFor d.close()
    run()

  test "a defect in onLivelock loses the queued starts":
    proc run() =
      let s = FsmScheduler.new(limit = 1)
      let d = newFlow(FlowCtx(), s)
      let target {.cursor.} = d
      d.onDrop = proc(ev: FlowTrigger) =
        if target.dropped < 65: target.post(ev) else: target.start()
      s.onLivelock = proc(info: FsmLivelock) = raiseAssert "hook"
      expect AssertionDefect:
        d.post(Go)
      check d.phase == Fresh and s.lostStartGen == 1
      s.onLivelock = nil
      d.onDrop = nil
      d.start()
      check d.isRunning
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
        s.cascade:
          d.start(Go)
          raise newException(ValueError, "lost")
      except ValueError:
        discard
      s.cascade:
        other.start(Go)
        d.post(Go)
        d.start()
      check d.state == PhaseA and d.dropped == 0 and other.state == PhaseA
      waitFor d.close()
      waitFor other.close()
    run()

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
        # The activity posts two events before its first `await`, and each of
        # them leads to the activity again.
        d.activity = proc(state: FlowState): Future[FlowTrigger].Raising([CancelledError]) =
          target.post(if state == PhaseA: Next else: Back)
          nil
      else:
        # A dropped event posts the next one, so no step is counted.
        d.onDrop = proc(ev: FlowTrigger) = target.post(ev)
      s.onLivelock = proc(info: FsmLivelock) =
        inc calls
        doAssert calls < 10, "onLivelock called itself"
        doAssert info.kind == kind
        target.post(if target.state == PhaseA: Next else: Back)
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
        "(livelock) in `onLivelock`" in message
      # The scheduler works again, and the next livelock calls the hook.
      d.activity = nil
      d.onDrop = nil
      s.onLivelock = proc(info: FsmLivelock) = inc calls
      d.onStep = proc(ev: FlowTrigger, fired: FlowFired) = target.post(Reset)
      d.start()
      d.post(Reset)
      check calls == 2 and s.livelocks == 3
      s.onLivelock = nil
      waitFor d.close()
    for kind in FsmLivelockKind:
      checkpoint $kind
      run(kind)

  test "a livelock that comes back in the recovery raises and does not loop":
    proc run() =
      let s = FsmScheduler.new(limit = 4)
      let d = newFlow(FlowCtx(), s)
      let target {.cursor.} = d
      var spins = true
      d.activity = proc(state: FlowState): Future[FlowTrigger].Raising([CancelledError]) =
        if spins:
          target.post(if state == PhaseA: Next else: Back)
        nil
      var calls = 0
      s.onLivelock = proc(info: FsmLivelock) = inc calls
      var message = ""
      try:
        d.start(Go)
      except AssertionDefect as e:
        message = e.msg
      check:
        calls == 1 and s.livelocks == 2
        "(livelock) in the recovery from another livelock" in message
      # The scheduler is clean, and the next livelock is a first one again.
      spins = false
      d.onStep = proc(ev: FlowTrigger, fired: FlowFired) = target.post(Reset)
      d.post(Reset)
      check calls == 2 and s.livelocks == 3 and d.isRunning
      s.onLivelock = nil
      waitFor d.close()
    run()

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

# --- Ways out of a `cascade` block ------------------------------------------------

type
  FlowFuture = Future[FlowTrigger].Raising([CancelledError])
  WayOut = enum
    byReturn, byValue, byName, byBreak, byLabel, byContinue

proc fail(defect = false): int {.discardable.} =
  if defect:
    raiseAssert "in the block"
  raise newException(ValueError, "in the block")

proc raiseAgain() =
  ## Raises the exception that the caller handles, where no caller can see it.
  raise

proc leaveBy(s: FsmScheduler, d: FlowDriver, way: WayOut): int =
  ## Leaves a `cascade` block from a handler inside of it.
  block outer:
    for i in 0 .. 1:
      if i == 1:
        return 10 # Only a `continue` gets here.
      s.cascade:
        d.start(Go)
        try:
          fail()
        except ValueError:
          case way
          of byReturn: return
          of byValue: return d.ctx.log.len + 1 # Evaluated before the batch runs.
          of byName: return i
          of byBreak: break
          of byLabel: break outer
          of byContinue: continue
      return 40 # Nothing gets here.
    return 20
  30

proc stayIn(s: FsmScheduler, d: FlowDriver) =
  ## Each `break`, `continue` and `return` here stays in the block.
  s.cascade:
    d.start(Go)
    for i in 0 .. 2:
      if i == 0: continue
      break
    var laps = 0
    while true:
      inc laps
      block inner:
        for _ in 0 .. 1:
          if laps == 1: break inner
          break
      if laps == 2: break
    let twice = proc(x: int): int = return x * 2
    proc local(x: int): int {.nimcall.} =
      for i in 0 .. x:
        if i == 2: return i
    doAssert twice(laps) == 4 and local(5) == 2
    raiseAgain()

template forEachOf(count: int, body: untyped) =
  for _ in 0 ..< count:
    body

template bail() =
  return

proc quietBatch(s: FsmScheduler, d: FlowDriver): bool {.raises: [].} =
  s.cascade:
    d.start()
    if d.isRunning:
      return d.state == Idle
  d.isRunning

proc parseBatch(s: FsmScheduler, d: FlowDriver, text: string): int {.raises: [ValueError].} =
  s.cascade:
    d.start()
    return parseInt(text)

proc genericBatch[D, T](s: FsmScheduler, d: D, value: T): seq[T] =
  s.cascade:
    d.start()
    if value == default(T):
      return @[]
    return @[value] & value

proc ratio(s: FsmScheduler, d: FlowDriver, whole: bool): float =
  s.cascade:
    d.start()
    return (if whole: 1 else: 0.5) # The literals take the type of the result.

proc inferred(s: FsmScheduler, d: FlowDriver): auto =
  s.cascade:
    d.start()
    return $d.phase

suite "Ways out of a cascade block":
  test "return, break and continue in a handler inside the block run the batch":
    proc run(way: WayOut, handling: bool) =
      let s = FsmScheduler.new()
      let d = newFlow(FlowCtx(), s)
      var got = 0
      if handling:
        try:
          fail()
        except ValueError:
          got = s.leaveBy(d, way)
          check getCurrentExceptionMsg() == "in the block"
      else:
        got = s.leaveBy(d, way)
      check:
        got == [byReturn: 0, byValue: 1, byName: 0, byBreak: 20, byLabel: 30,
          byContinue: 10][way]
        d.isRunning and d.state == PhaseA and d.snapshot.activityActive
        s.lostStartGen == 0 and s.abortGen == 0
      waitFor d.close()
    for way in WayOut:
      for handling in [false, true]:
        checkpoint $way & " " & $handling
        run(way, handling)

  test "a driver that starts its activity in a handler keeps the exception":
    proc run(batched: bool) =
      let s = FsmScheduler.new()
      let d = newFlow(FlowCtx(), s)
      try:
        fail()
      except ValueError:
        if batched:
          s.cascade:
            d.start(Go)
        else:
          d.start(Go)
        check getCurrentExceptionMsg() == "in the block"
      check d.isRunning and d.snapshot.activityActive
      waitFor d.close()
    run(false)
    run(true)

  test "an exception that a handler raises again takes the batch back":
    type Again = enum bareRaise, namedRaise, inCallee, inValue, afterLoops, afterHidden
    proc attempt(s: FsmScheduler, d: FlowDriver, again: Again, defect: bool): int =
      template body(e: untyped) =
        case again
        of bareRaise:
          s.cascade:
            d.start(Go)
            raise
        of namedRaise:
          s.cascade:
            d.start(Go)
            raise e
        of inCallee:
          s.cascade:
            d.start(Go)
            raiseAgain()
        of inValue:
          s.cascade:
            d.start(Go)
            return (raiseAgain(); 1)
        of afterLoops:
          s.stayIn(d)
        of afterHidden:
          # The macro takes this `break` for a way out, and the `raise` corrects it.
          s.cascade:
            d.start(Go)
            forEachOf(2):
              break
            raise
      try:
        fail(defect)
      except ValueError as e:
        body(e)
      except AssertionDefect as e:
        body(e)
    for again in Again:
      for defect in [false, true]:
        checkpoint $again & " " & $defect
        let s = FsmScheduler.new()
        let d = newFlow(FlowCtx(), s)
        var message = ""
        try:
          discard s.attempt(d, again, defect)
        except ValueError as e:
          message = e.msg
        except AssertionDefect as e:
          message = e.msg
        check:
          message.endsWith("in the block")
          d.phase == Fresh and d.ctx.log.len == 0 and d.dropped == 0
          s.lostStartGen == 1
        d.start(Go)
        check d.isRunning and d.snapshot.activityActive
        waitFor d.close()

  test "an exception in the value of a return takes the batch back":
    proc value(s: FsmScheduler, d: FlowDriver, defect: bool): int =
      s.cascade:
        d.start(Go)
        return fail(defect) + 1
    proc run(defect: bool) =
      let s = FsmScheduler.new()
      let d = newFlow(FlowCtx(), s)
      if defect:
        expect AssertionDefect:
          discard s.value(d, defect)
      else:
        expect ValueError:
          discard s.value(d, defect)
      check d.phase == Fresh and d.ctx.log.len == 0 and s.lostStartGen == 1
      expect ValueError:
        discard s.parseBatch(d, "x")
      check d.phase == Fresh
      check s.parseBatch(d, "7") == 7 and d.isRunning
      waitFor d.close()
    for defect in [false, true]:
      run(defect)

  test "an exception on the way out takes the batch back":
    # The way out is marked, and then a `finally` raises.
    proc cleanup(s: FsmScheduler, d: FlowDriver) =
      s.cascade:
        d.start(Go)
        try:
          return
        finally:
          fail()
    # The inner block ends first, and an activity that it starts raises a defect.
    proc nested(outer, inner: FsmScheduler, d, other: FlowDriver) =
      outer.cascade:
        d.start(Go)
        inner.cascade:
          other.start(Go)
          return
    let s = FsmScheduler.new()
    let d = newFlow(FlowCtx(), s)
    expect ValueError:
      s.cleanup(d)
    check d.phase == Fresh and d.ctx.log.len == 0
    let other = newFlow(FlowCtx())
    other.activity = proc(state: FlowState): FlowFuture = raiseAssert "activity"
    expect AssertionDefect:
      nested(s, other.scheduler, d, other)
    check d.phase == Fresh and d.ctx.log.len == 0 and other.isRunning
    # With an exception that it raises two times and catches, all is well.
    other.activity = proc(state: FlowState): FlowFuture =
      try:
        try:
          fail()
        except ValueError as e:
          raise e
      except ValueError:
        discard
    let again = newFlow(FlowCtx(), other.scheduler)
    again.activity = other.activity
    nested(s, other.scheduler, d, again)
    check d.isRunning and again.isRunning and s.lostStartGen == 2
    for each in [d, other, again]:
      waitFor each.close()

  test "a block keeps the exceptions, the types and the results of its body":
    let s = FsmScheduler.new()
    template fresh(): FlowDriver = newFlow(FlowCtx(), s)
    let d = fresh()
    check:
      s.quietBatch(d) and d.isRunning
      s.genericBatch(fresh(), 0).len == 0 and s.genericBatch(fresh(), "a") == @["a", "a"]
      s.ratio(fresh(), true) == 1.0 and s.ratio(fresh(), false) == 0.5
      s.inferred(fresh()) == "Starting"
      s.lostStartGen == 0
      not compiles(
        block:
          proc wide(s: FsmScheduler) {.raises: [].} =
            s.cascade:
              raise newException(ValueError, "x")
      )
      not compiles(
        block:
          proc wide(s: FsmScheduler): int {.raises: [KeyError].} =
            s.cascade:
              return parseInt("1")
      )
      compiles(
        block:
          proc exact(s: FsmScheduler): int {.raises: [ValueError], gcsafe.} =
            for _ in 0 .. 1:
              s.cascade:
                try:
                  return parseInt("1")
                except ValueError as e:
                  if s.isNil: continue
                  raise e
                finally:
                  if s.isNil: break
      )

  test "the ways out of a block in asynchronous code":
    proc leave(s: FsmScheduler, d: FlowDriver, way: WayOut): Future[int] {.
        async: (raises: [CancelledError]).} =
      for i in 0 .. 1:
        await sleepAsync(ZeroDuration)
        if i == 1:
          return 10
        try:
          discard fail()
        except ValueError:
          s.cascade:
            d.start(Go)
            try:
              discard fail()
            except ValueError:
              case way
              of byValue: return d.ctx.log.len + 1
              of byContinue: continue
              of byReturn: return
              else: break
      20
    proc again(s: FsmScheduler, d: FlowDriver) {.async: (raises: [ValueError, CancelledError]).} =
      await sleepAsync(ZeroDuration)
      try:
        discard fail()
      except ValueError as e:
        s.cascade:
          d.start(Go)
          raise e
    proc early(s: FsmScheduler, d: FlowDriver): Future[int] {.async: (raises: []).} =
      s.cascade:
        d.start(Go)
        if d.phase == Starting:
          return d.ctx.log.len + 1
    proc leaveOldException() =
      ## An exception that a handler raises by its name stays the current one of the
      ## thread for good.
      try:
        try:
          discard fail()
        except ValueError as e:
          raise e
      except ValueError:
        discard
    for stale in [false, true]:
      setCurrentException(nil)
      if stale:
        leaveOldException()
      let s = FsmScheduler.new()
      let d = newFlow(FlowCtx(), s)
      check waitFor(s.early(d)) == 1 and d.isRunning
      waitFor d.close()
    for (way, want) in {byReturn: 0, byValue: 1, byBreak: 20, byContinue: 10}:
      checkpoint $way
      # Without it, Nim 2.2.6 crashes at a `return` in a handler of asynchronous code,
      # also where no `cascade` is.
      leaveOldException()
      let s = FsmScheduler.new()
      let d = newFlow(FlowCtx(), s)
      check waitFor(s.leave(d, way)) == want
      check d.isRunning and d.snapshot.activityActive
      waitFor d.close()
      let raised = newFlow(FlowCtx(), s)
      expect ValueError:
        waitFor s.again(raised)
      check raised.phase == Fresh and raised.ctx.log.len == 0
      waitFor raised.close()
    setCurrentException(nil)

  test "a return that a template hides takes the batch back":
    proc hidden(s: FsmScheduler, d: FlowDriver) =
      s.cascade:
        d.start(Go)
        bail()
    proc handling(s: FsmScheduler, d: FlowDriver) =
      try:
        fail()
      except ValueError:
        s.hidden(d)
    let s = FsmScheduler.new()
    let d = newFlow(FlowCtx(), s)
    s.hidden(d)
    check d.phase == Fresh and s.lostStartGen == 1
    s.handling(d)
    check d.phase == Fresh and s.lostStartGen == 2
    d.start()
    check d.isRunning
    waitFor d.close()

  test "the outermost block owns the batch of the blocks in it":
    proc run(leaves: bool) =
      let s = FsmScheduler.new()
      let d = newFlow(FlowCtx(), s)
      let inner = newFlow(FlowCtx(), s)
      try:
        s.cascade:
          d.start()
          try:
            s.cascade:
              inner.start()
              inner.post(Go)
              fail()
          except ValueError:
            check d.phase == Starting and inner.phase == Starting
            if leaves:
              raise
      except ValueError:
        check leaves
      check s.lostStartGen == uint64(ord(leaves))
      if leaves:
        check d.phase == Fresh and inner.phase == Fresh
      else:
        # The start and the event of the inner block ran with the batch.
        check d.isRunning and inner.state == PhaseA
      waitFor d.close()
      waitFor inner.close()
    for leaves in [false, true]:
      run(leaves)

  test "a block with events only loses no start":
    let s = FsmScheduler.new()
    let d = newFlow(FlowCtx(), s)
    d.start()
    expect ValueError:
      s.cascade:
        d.post(Go)
        fail()
    check d.state == Idle and d.dropped == 0 and s.abortGen == 1 and s.lostStartGen == 0
    waitFor d.close()

  test "a loss in onLivelock leaves the starts of the failed cascade alone":
    type Loss = enum eventsOnly, blockRaises, startRaises
    proc run(loss: Loss) =
      let s = FsmScheduler.new(limit = 1)
      let d = newFlow(FlowCtx(), s)
      let other = newFlow(FlowCtx(), s)
      let (target, late) = (d, other)
      var phases: seq[FsmDriverPhase]
      d.onDrop = proc(ev: FlowTrigger) =
        if target.dropped < 65: target.post(ev) else: target.start(Go)
      if loss == startRaises:
        other.wire(Boot, other, proc(): FlowTrigger = raiseAssert "wire")
      s.onLivelock = proc(info: FsmLivelock) =
        phases.add(target.phase)
        try:
          s.cascade:
            if loss != eventsOnly:
              late.start()
              phases.add(late.phase)
            else:
              late.post(Go)
            if loss != startRaises:
              fail()
        except ValueError, AssertionDefect:
          discard
        phases.add([late.phase, target.phase])
      d.post(Go)
      check:
        phases ==
          (case loss
          of eventsOnly: @[Starting, Fresh, Starting]
          of blockRaises: @[Starting, Starting, Fresh, Starting]
          of startRaises: @[Starting, Starting, Running, Starting])
        d.isRunning and s.livelocks == 1 and s.lostStartGen == 0
      if loss == blockRaises:
        # The start that the hook lost is lost for good, and the next one works.
        check other.phase == Fresh
        s.onLivelock = nil
        other.start()
        check other.isRunning
      s.onLivelock = nil
      d.onDrop = nil
      waitFor d.close()
      waitFor other.close()
    for loss in Loss:
      checkpoint $loss
      run(loss)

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
      d.after(Here, 5.milliseconds, Late)
      d.afterGroup("near", 5.milliseconds, Late)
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
        waitFor sleepAsync(15.milliseconds)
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

suite "Livelock recovery":
  # Nothing here raises a defect, so each test runs with `--panics:on` too.
  test "a livelock ends the cascade without a defect and counts it":
    let sched = FsmScheduler.new(limit = 32)
    let c = LoopCtx()
    let d = newFsmDriver(echoLoop, c, EchoLoopTrigger, sched)
    c.d = d
    d.start()
    d.post(Tick)
    check:
      sched.livelocks == 1 and d.dropped == 1
      d.isRunning and d.state == A
    d.post(Tick)
    check sched.livelocks == 2 and d.isRunning
    waitFor d.close()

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
        d.isRunning and d.state == Idle # The lost resume came back by itself.
      waitFor d.close()
    run()

  test "a start popped at the job limit runs after the livelock":
    proc run() =
      let sched = FsmScheduler.new(limit = 8)
      let c = FlowCtx()
      let d = newFlow(c, scheduler = sched)
      let target {.cursor.} = d
      var drops = 0
      d.onDrop = proc(ev: FlowTrigger) {.gcsafe, raises: [].} =
        inc drops
        if drops == 65: # One external event and 64 internal jobs.
          target.start()
        else:
          target.post(ev)
      d.post(Go)
      check:
        drops == 65
        sched.livelocks == 1 and sched.abortGen == 1
        d.isRunning and c.log == @["boot"]
      d.onDrop = nil
      waitFor d.pause()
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
      # Post before the start -> drops and re-posts inside drain(), bounded cleanly.
      d.post(Go)
      check:
        # 1 external + 64 internal jobs, and the refused job, which the scheduler
        # drops. What that last callback posts is counted and dropped at once.
        drops == 66
        d.dropped == 67
        sched.livelocks == 1
    run()

  test "step overflow drops the refused event and queued events before notifying":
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
        doAssert target.state == PhaseA and target.dropped == 2
        reports.add(info)
        target.post(Reset)
      d.start()
      d.post(Go)
      check:
        drops == @[Next, Timeout]
        reports == @[FsmLivelock(kind: FsmLivelockKind.Steps, limit: 1, count: 2, droppedJobs: 2)]
        s.livelocks == 1 and s.abortGen == 1
        d.state == Idle
      s.onLivelock = nil
      waitFor d.close()
    run()

  test "job overflow keeps the start and drops its start event":
    proc run() =
      let s = FsmScheduler.new(limit = 1)
      let d = newFlow(FlowCtx(), s)
      let target {.cursor.} = d
      var reports: seq[FsmLivelock]
      var phases: seq[FsmDriverPhase]
      var drops = 0
      d.onDrop = proc(ev: FlowTrigger) =
        inc drops
        if drops == 65: target.start(Go)
        elif drops < 65: target.post(ev)
      s.onLivelock = proc(info: FsmLivelock) =
        reports.add(info)
        phases.add(target.phase)
      d.post(Go)
      check:
        reports == @[FsmLivelock(kind: FsmLivelockKind.Jobs, limit: 64, count: 65, droppedJobs: 1)]
        phases == @[FsmDriverPhase.Starting] # A livelock keeps the start.
        d.isRunning and d.state == Idle
        drops == 66 and d.dropped == drops
        s.livelocks == 1 and s.abortGen == 1
      # No start event is left over: a post in the next cascade keeps its order.
      s.onLivelock = nil
      d.onDrop = nil
      d.activity = nil
      s.limit = 8
      s.cascade:
        discard d.pause()
        d.resume(Go)
        d.post(Next)
      check d.state == PhaseB
      waitFor d.close()
    run()

  test "the default livelock drops the events and repairs each driver by itself":
    proc run() =
      # No hook, three drivers on one scheduler: `a` spins, `b` stepped in the
      # same cascade, and `late` waits for its start in it.
      let s = FsmScheduler.new(limit = 6)
      let a = newFsmDriver(pump, PumpCtx(), PumpTrigger, s)
      let b = newFsmDriver(pump, PumpCtx(), PumpTrigger, s)
      let late = newFsmDriver(pump, PumpCtx(), PumpTrigger, s)
      for d in [a, b, late]:
        d.activity = idlePump
        d.after(Low, 1.hours, Cut)
        d.after(High, 1.hours, Cut)
        d.afterGroup("wet", 1.hours, Cut)
      let (first, second) = (a, b)
      var drops: array[2, seq[PumpTrigger]]
      a.onDrop = proc(ev: PumpTrigger) = drops[0].add(ev)
      b.onDrop = proc(ev: PumpTrigger) = drops[1].add(ev)
      a.onStep = proc(ev: PumpTrigger, fired: PumpFired) =
        if ev == Rise and first.state == High:
          second.post(Rise)
        first.post(if ev == Rise: Fall else: Rise)
      a.start()
      b.start()
      a.post(Rise)
      check:
        s.livelocks == 1 and s.abortGen == 1
        a.dropped + b.dropped == drops[0].len + drops[1].len
        a.dropped + b.dropped > 0
      for d in [a, b]:
        check d.isRunning and d.snapshot.armedTimers == 1 and d.snapshot.armedGroupTimers == 1
      waitFor sleepAsync(2.milliseconds) # The cancelled activities end.
      for d in [a, b]:
        check d.snapshot.activityActive and not d.snapshot.waitingHandoff

      # A driver that starts in the cascade that fails gets its start back.
      a.onStep = proc(ev: PumpTrigger, fired: PumpFired) =
        first.post(if ev == Rise: Fall else: Rise)
      s.cascade:
        a.post(if a.state == Low: Rise else: Fall)
        late.start(Rise)
      check:
        s.livelocks == 2
        late.isRunning and late.snapshot.armedTimers == 1
        late.snapshot.activityActive
      for d in [a, b, late]:
        waitFor d.close()
    run()

  test "onLivelock can pause a driver before it recovers, and close another one":
    proc run() =
      let s = FsmScheduler.new(limit = 4)
      let d = newFsmDriver(pump, PumpCtx(), PumpTrigger, s)
      let other = newFsmDriver(pump, PumpCtx(), PumpTrigger, s)
      let (target, second) = (d, other)
      for each in [d, other]:
        each.after(Low, 1.hours, Cut)
        each.after(High, 1.hours, Cut)
      d.onStep = proc(ev: PumpTrigger, fired: PumpFired) =
        second.post(if second.state == Low: Rise else: Fall)
        target.post(if ev == Rise: Fall else: Rise)
      s.onLivelock = proc(info: FsmLivelock) =
        discard target.pause()
        discard second.close()
      d.start()
      other.start()
      d.post(Rise)
      check:
        s.livelocks == 1
        d.isPaused and d.snapshot.armedTimers == 0
        other.isClosed and other.snapshot.armedTimers == 0
      d.onStep = nil
      d.resume()
      check d.isRunning and d.snapshot.armedTimers == 1
      s.onLivelock = nil
      waitFor d.close()
      waitFor other.close()
    run()

  test "onLivelock can take back the start of hooks that call each other":
    proc run() =
      # `onResume` pauses and `onPause` resumes, so the cascade never ends. A pause
      # in the hook must reach the resume that waits, or the recovery loops too.
      let s = FsmScheduler.new(limit = 4)
      let d = newFlow(FlowCtx(), s).restore(PhaseA)
      d.activity = nil
      let target {.cursor.} = d
      d.onResume = proc(state: FlowState) = discard target.pause()
      d.onPause = proc(state: FlowState) = target.resume()
      var phases: seq[FsmDriverPhase]
      var kinds: seq[FsmLivelockKind]
      s.onLivelock = proc(info: FsmLivelock) =
        kinds.add(info.kind)
        phases.add(target.phase)
        discard target.pause()
        phases.add(target.phase)
      d.resume()
      check:
        kinds == @[FsmLivelockKind.Jobs] and phases == @[Starting, Paused]
        d.isPaused and s.livelocks == 1 and s.lostStartGen == 0
      d.onPause = nil
      d.onResume = nil
      s.onLivelock = nil
      d.resume()
      check d.isRunning
      waitFor d.close()
    run()

  test "an activity whose event begins a livelock halts and does not spin":
    # The activity gives the event of its state at once, and each step posts the
    # next event. With an even limit the cascade ends in the state where it began,
    # and with an odd one in the other state, whose activity gets one chance.
    proc run(limit: int): tuple[livelocks: int, log: seq[string]] =
      let c = PumpCtx()
      let s = FsmScheduler.new(limit = limit)
      let d = newFsmDriver(pump, c, PumpTrigger, s)
      let target {.cursor.} = d
      let next = proc(state: PumpState): PumpTrigger =
        if state == Low: Rise else: Fall
      var spins = true
      d.activity = proc(state: PumpState): Future[PumpTrigger] {.async: (raises: [CancelledError]).} =
        c.log.add($state)
        if not spins:
          await sleepAsync(1.hours)
        return next(state)
      d.onStep = proc(ev: PumpTrigger, fired: PumpFired) =
        if spins:
          target.post(next(target.state))
      d.after({Low, High}, 1.hours, Cut)
      d.start()
      for _ in 0 ..< 50:
        waitFor sleepAsync(ZeroDuration)
      result = (s.livelocks, c.log)
      let now = d.snapshot
      check:
        # The driver runs with its timers, and an event from outside moves it.
        now.phase == Running and now.activityHalted and not now.activityActive
        now.armedTimers == 1
      spins = false
      d.post(next(d.state))
      check d.snapshot.activityActive and not d.snapshot.activityHalted
      waitFor d.close()
    check:
      run(4) == (1, @["Low"])
      run(5) == (2, @["Low", "High"])

  test "an activity on an internal transition that begins a livelock halts too":
    proc run() =
      let c = GapCtx(script: @[Nudge, Nudge, Nudge])
      let s = FsmScheduler.new(limit = 3)
      let d = newGappedMachine(gapped(fallback = true), c, scheduler = s)
      let target {.cursor.} = d
      d.onStep = proc(ev: GappedTrigger, fired: GappedMachineFired) = target.post(Nudge)
      d.start()
      let visit = d.snapshot.visit
      for _ in 0 ..< 20:
        waitFor sleepAsync(ZeroDuration)
      check:
        s.livelocks == 1 and c.runs == 1 and c.nudges == 3
        d.snapshot.visit == visit and d.snapshot.activityHalted
      waitFor d.close()
    run()

  test "a livelock of other drivers does not halt the activity of the next state":
    proc run(pausing: bool) =
      let s = FsmScheduler.new(limit = 6)
      let d = newFsmDriver(pump, PumpCtx(), PumpTrigger, s)
      let looping = newFsmDriver(pump, PumpCtx(), PumpTrigger, s)
      let (target, second) = (d, looping)
      d.activity = proc(state: PumpState): Future[PumpTrigger] {.async: (raises: [CancelledError]).} =
        if state == Low:
          return Rise
        await sleepAsync(1.hours)
        return Cut
      d.onStep = proc(ev: PumpTrigger, fired: PumpFired) = second.post(Rise)
      looping.onStep = proc(ev: PumpTrigger, fired: PumpFired) =
        second.post(if second.state == Low: Rise else: Fall)
      s.onLivelock = proc(info: FsmLivelock) =
        if pausing:
          discard target.pause()
      s.cascade:
        d.start()
        looping.start()
      waitFor sleepAsync(2.milliseconds)
      check s.livelocks == 1 and d.state == High
      if pausing:
        check d.isPaused
        d.resume()
      check d.snapshot.activityActive and not d.snapshot.activityHalted
      s.onLivelock = nil
      waitFor d.close()
      waitFor looping.close()
    run(false)
    run(true)

  test "random livelocks leave each running driver with the visits of its state":
    proc run(seed: int): int =
      ## Three drivers that post to each other at random, on a scheduler with a
      ## small limit. Gives the number of livelocks.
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
        # Before the first step of the event loop, so no timer and no activity ends.
        if rng.rand(2) == 0:
          s.cascade:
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
    check livelocks > 100 # The runs do go over the limit.

  test "a livelock during a handoff still starts the activity after it":
    proc run() =
      let s = FsmScheduler.new(limit = 1)
      let gate = Future[void].Raising([CancelledError]).init("cleanup")
      let d = newFlow(FlowCtx(cleanupGate: gate), s)
      let target {.cursor.} = d
      d.start(Go)
      d.post(Next)
      check d.state == PhaseB and d.snapshot.waitingHandoff
      d.onStep = proc(ev: FlowTrigger, fired: FlowFired) =
        if ev == Back:
          target.post(Next)
      d.post(Back)
      check:
        d.state == PhaseA and s.livelocks == 1
        not d.snapshot.activityActive and d.snapshot.waitingHandoff
      gate.complete()
      waitFor sleepAsync(5.milliseconds)
      check d.state == PhaseA and d.snapshot.activityActive
      waitFor d.close()
    run()

  test "a driver gets its timers and activity back after onLivelock":
    proc run() =
      let s = FsmScheduler.new(limit = 4)
      let a = newFsmDriver(pump, PumpCtx(), PumpTrigger, s)
      a.activity = idlePump
      a.after(Low, 1.hours, Cut)
      a.after(High, 1.hours, Cut)
      a.afterGroup("wet", 1.hours, Cut)
      let target {.cursor.} = a
      var dropped: seq[PumpTrigger]
      a.onDrop = proc(ev: PumpTrigger) = dropped.add(ev)
      a.onStep = proc(ev: PumpTrigger, fired: PumpFired) =
        target.post(if ev == Rise: Fall else: Rise)
      var before: FsmDriverSnapshot[PumpState]
      s.onLivelock = proc(info: FsmLivelock) =
        before = target.snapshot
      a.start()
      a.post(Rise)
      let after = a.snapshot
      check:
        a.state == Low and dropped == @[Rise] and s.livelocks == 1
        before.phase == Running and before.armedTimers == 0 and not before.activityActive
        after.armedTimers == 1 and after.armedGroupTimers == 1
      waitFor sleepAsync(2.milliseconds) # The first activity ends its cleanup.
      check a.snapshot.activityActive
      waitFor a.close()
    run()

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
      s.cascade:
        src.start(Go)
        one.start()
        two.start()
      check values == @[1, 3]
      waitFor src.close()
      waitFor one.close()
      waitFor two.close()
    run()

  test "direct wires validate the scheduler and the factory before registration":
    let src = newFlow(FlowCtx())
    let other = newClocked(ClockCtx())
    let dst = newClocked(ClockCtx(), src.scheduler)
    let missing: proc(): ClockedTrigger {.gcsafe, raises: [].} = nil
    expect AssertionDefect:
      src.wire(Boot, other, Elapse)
    expect AssertionDefect:
      src.wire(Boot, dst, missing)
    src.wire(Boot, dst, trigger = Elapse)
    src.scheduler.cascade:
      src.start()
      dst.start()
    check dst.isFinal
    waitFor src.close()
    src.wire(Boot, other, Elapse)
    waitFor dst.close()
    waitFor other.close()

  test "close releases both sides of a circuit and a self wire under ARC":
    proc pair(released: ptr int) =
      let s = FsmScheduler.new()
      let a = newFsmDriver(flow, Token(released: released), FlowTrigger, s)
      let b = newFsmDriver(flow, Token(released: released), FlowTrigger, s)
      a.wire(Boot, b, Go)
      b.wire(RegIn, a, Go)
      a.wire(Note, a, Finish)
      s.cascade:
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

  test "startCircuit starts the parts in one cascade and closeCircuit frees them":
    proc run(released: ptr int) =
      let s = FsmScheduler.new()
      let a = newFsmDriver(flow, Token(released: released), FlowTrigger, s)
      let b = newFsmDriver(flow, Token(released: released), FlowTrigger, s)
      a.wire(Boot, b, Go) # Without the cascade `b` is not running for this event.
      b.wire(RegIn, a, Go)
      let parts = (first: a, second: b)
      startCircuit(parts)
      check a.state == PhaseA and b.state == PhaseA and b.dropped == 0
      waitFor closeCircuit(parts)
      check a.isClosed and b.isClosed
      waitFor closeCircuit(parts) # A second close changes nothing.
    var released = 0
    run(addr released)
    waitFor sleepAsync(1.milliseconds)
    check released == 2

  test "startCircuit starts none when a driver is nil or on another scheduler":
    let s = FsmScheduler.new()
    let a = newFlow(FlowCtx(), s)
    let other = newClocked(ClockCtx())
    let missing: ClockedDriver = nil
    template message(code: untyped): string =
      var text = ""
      try:
        code
      except AssertionDefect as e:
        text = e.msg
      text
    check:
      "the driver of the part `second` is nil" in
        message(startCircuit((first: a, second: missing)))
      "the driver of the part `second` has another scheduler" in
        message(startCircuit((first: a, second: other)))
      a.phase == Fresh and other.phase == Fresh
    startCircuit(())
    waitFor closeCircuit(())
    waitFor closeCircuit((first: a, second: missing, third: other))
    check a.isClosed and other.isClosed

  test "closeCircuit waits for all drivers together":
    let gates = [
      Future[void].Raising([CancelledError]).init("first"),
      Future[void].Raising([CancelledError]).init("second"),
    ]
    let a = newFlow(FlowCtx(cleanupGate: gates[0]))
    let b = newFlow(FlowCtx(cleanupGate: gates[1]))
    a.start(Go)
    b.start(Go)
    waitFor closeCircuit((a: a, b: b), 1.milliseconds)
    check a.isClosed and b.isClosed
    check a.snapshot.endingActivities == 1 and b.snapshot.endingActivities == 1
    let ending = closeCircuit((a: a, b: b))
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
      s.cascade:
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
      s.cascade:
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
