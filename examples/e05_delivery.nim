## Message delivery send state machine (modeled after
## https://github.com/logos-messaging/logos-delivery/pull/4791).
## Uses a named `group waiting` so the Store deadline opens once on group
## entry, persists across polling and resends, and pauses/resumes cleanly
## without boolean flags in the context.

import std/strutils
import chronos, fefsm, fefsm/fsm_driver

machine send:
  initial Initial
  final {Stored, Propagated, NotStored, NotPropagated}
  ambient Started

  group waiting = {AwaitingStore, StoreResend}

  const
    plain = {Relay, Lightpush}
    roundStarts = plain + {Initial, Admission, NextRoundRetry}

    admissionRetry = {ProofNotReady, ProofTransient, StepRaised}
    admissionFatal = {EphemeralDropped, ProofPermanent, ProofBudgetExhausted}
    unavailable = {
      ZeroPeers, NoLightpushPeer, ServiceNoRelayPeers, ServiceBusy, ServiceUnavailable,
      ServiceError,
    }
    pushReplies = unavailable + {Published, ProofRejected, Rejected, StepRaised}

  effects MarkAdmitted, ReportQueued, ReportPropagated, RefreshProof,
    ReportStoreTimeout, StartStoreWait, ReportSent, ReportNotStored, ReportFailed,
    Finish

  roundStarts -- Started[NeedsAdmission] --> Admission
  roundStarts -- Started --> Relay
  Admission -- Admitted / {MarkAdmitted} --> Relay
  Admission -- OverBudget / {ReportQueued} --> NextRoundRetry
  Admission -- admissionRetry --> NextRoundRetry
  Admission -- admissionFatal --> NotPropagated

  plain -- Published[Reliable] / {ReportPropagated} --> AwaitingStore
  plain -- Published / {ReportPropagated} --> Propagated
  plain -- ProofRejected[CanRefreshProof] / {RefreshProof} --> NextRoundRetry
  plain -- ProofRejected --> NotPropagated
  plain -- {Rejected, WindowElapsed} --> NotPropagated
  plain -- StepRaised --> NextRoundRetry
  Relay -- {ZeroPeers, NoRelayPeers} --> Lightpush
  Lightpush -- unavailable --> NextRoundRetry

  NextRoundRetry -- RetryTick[NeedsAdmission] --> Admission
  NextRoundRetry -- RetryTick --> Relay
  NextRoundRetry -- {WindowElapsed, ParkedTooLong} --> NotPropagated

  waiting -- Started --> AwaitingStore
  waiting -- StoreReported --> Stored
  waiting -- StoreWindowElapsed / {ReportStoreTimeout} --> NotStored
  AwaitingStore -- StoreMissed[CanResend] --> StoreResend
  AwaitingStore -- StoreMissed --> AwaitingStore
  StoreResend -- (pushReplies + {AttemptTimedOut}) --> AwaitingStore

  waiting.entry / {StartStoreWait}
  Stored.entry / {ReportSent, Finish}
  Propagated.entry / {Finish}
  NotStored.entry / {ReportNotStored, Finish}
  NotPropagated.entry / {ReportFailed, Finish}

  triggers Initial, {Started}
  triggers Admission, admissionRetry + admissionFatal + {Admitted, OverBudget}
  triggers Relay,
    {
      Published, ZeroPeers, NoRelayPeers, ProofRejected, Rejected, StepRaised,
      WindowElapsed,
    }
  triggers Lightpush, pushReplies + {WindowElapsed}
  triggers NextRoundRetry, {RetryTick, WindowElapsed, ParkedTooLong}
  triggers AwaitingStore, {StoreReported, StoreMissed, StoreWindowElapsed}
  triggers StoreResend, pushReplies + {AttemptTimedOut, StoreReported, StoreWindowElapsed}

static:
  # Effects in one set run in the order of the `effects` line; Finish must stay last.
  doAssert SendEffect.high == SendEffect.Finish

type Task = ref object
  peer: TransportAddress
  id: string
  admitted, reliable, ephemeral, hasPeer: bool
  resends, refreshes: int
  deliverBy: Moment
  parkedBy: Moment
  storeBy: Moment
  storeLeft: Duration
  events: seq[string]
  visits: seq[SendState]

proc once(t: Task, name: string) =
  if name notin t.events:
    t.events.add(name)

proc ask(
    t: Task, op: string, state: SendState
): Future[SendTrigger] {.async: (raises: [CancelledError]).} =
  try:
    let c = await connect(t.peer)
    try:
      discard await c.write(op & " " & t.id & "\r\n")
      let reply = parseEnum[SendTrigger](await c.readLine(80), StepRaised)
      return (if reply in send.triggers(state): reply else: StepRaised)
    finally:
      await c.closeWait()
  except TransportError:
    return StepRaised

drive send(t: Task):
  guard NeedsAdmission = not t.admitted
  guard Reliable = t.reliable and not t.ephemeral
  guard CanRefreshProof = t.refreshes < 1
  guard CanResend = t.hasPeer and t.resends < 3

  activity Admission = t.ask("admit", Admission)
  activity Relay = t.ask("relay", Relay)
  activity Lightpush = t.ask("push", Lightpush)

  activity AwaitingStore:
    while true:
      await sleepAsync(5.milliseconds)
      let reply = await t.ask("store", AwaitingStore)
      if reply != StepRaised:
        return reply

  activity StoreResend:
    inc t.resends
    return await t.ask("resend", StoreResend)

  after NextRoundRetry, 5.milliseconds, RetryTick
  # Admission does not take WindowElapsed; bound a silent peer here so
  # NextRoundRetry's deadlines still finish the task.
  after Admission, 1.seconds, StepRaised
  at {Relay, Lightpush, NextRoundRetry}, t.deliverBy, WindowElapsed
  at NextRoundRetry, t.parkedBy, ParkedTooLong
  after StoreResend, 1.seconds, AttemptTimedOut
  # Group timer: survives AwaitingStore <-> StoreResend transitions.
  atGroup waiting, t.storeBy, StoreWindowElapsed

  effect MarkAdmitted:
    t.admitted = true
  effect ReportQueued = t.once("queued")
  effect ReportPropagated = t.once("propagated")
  effect ReportStoreTimeout = t.events.add("store timeout")
  effect ReportSent = t.events.add("sent")
  effect ReportNotStored = t.events.add("not stored")
  effect ReportFailed = t.events.add("failed")
  effect RefreshProof:
    inc t.refreshes
    t.admitted = false
  effect StartStoreWait:
    # Runs once upon entering the group `waiting` — no boolean guard needed.
    t.storeBy = Moment.fromNow(t.storeLeft)
  effect Finish:
    t.events.add("finish")

  onStep fired:
    t.visits.add(fired.target)

  # A pause keeps the rest of the Store deadline, and a resume opens it again.
  onPause st:
    if st in waiting:
      t.storeLeft = max(ZeroDuration, t.storeBy - Moment.now())

  onResume st:
    if st in waiting:
      t.storeBy = Moment.fromNow(t.storeLeft)

proc serve(s: StreamServer) {.async.} =
  for (op, reply) in [
    ("admit", "Admitted"),
    ("relay", "NoRelayPeers"),
    ("push", "ServiceBusy"),
    ("relay", "ProofRejected"),
    ("admit", "Admitted"),
    ("relay", "Published"),
    ("store", "StoreMissed"),
    ("resend", "ProofRejected"),
    ("store", "StoreReported"),
  ]:
    let c = await s.accept()
    try:
      doAssert (await c.readLine(80)) == op & " demo"
      discard await c.write(reply & "\r\n")
    finally:
      await c.closeWait()

proc main() {.async.} =
  let server = createStreamServer(initTAddress("127.0.0.1:0"))
  let peer = serve(server)
  let t = Task(
    peer: server.localAddress,
    id: "demo",
    reliable: true,
    hasPeer: true,
    deliverBy: Moment.fromNow(30.seconds),
    parkedBy: Moment.fromNow(20.seconds),
    storeLeft: 10.seconds,
  )
  let run = newSend(t)
  try:
    let paused = run.pauseAt(AwaitingStore)
    run.start(Started)
    await paused.wait(2.seconds)
    let first = t.storeBy
    doAssert run.isPaused
    await sleepAsync(20.milliseconds)
    run.resume(Started)
    let deadline = t.storeBy
    doAssert deadline - first >= 20.milliseconds
    await run.waitFinal().wait(2.seconds)
    await peer.wait(2.seconds)
    # Group entry ran once; polls and resends kept the single Store deadline.
    doAssert t.storeBy == deadline

    doAssert t.visits ==
      @[
        Admission, Relay, Lightpush, NextRoundRetry, Relay, NextRoundRetry, Admission,
        Relay, AwaitingStore, AwaitingStore, StoreResend, AwaitingStore, Stored,
      ]
    doAssert t.events == @["propagated", "sent", "finish"]
    doAssert t.resends == 1 and t.refreshes == 1
    echo "visits: ", t.visits.join(", ")
    echo "events: ", t.events.join(", ")
  finally:
    await run.close()
    await peer.cancelAndWait()
    await server.closeWait()

when isMainModule:
  waitFor main()
