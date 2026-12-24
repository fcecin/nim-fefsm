## One circuit, checked and then run. `initCircuit`, `addPart` and `addWire`
## describe a client and a worker with the wires between them. `verified(net)`
## composes and verifies the circuit at compile time, returning a
## `FsmVerifiedCircuit` that `bindCircuit` wires onto live Chronos drivers on one
## `FsmScheduler`. `live.start()` starts all parts together in circuit order and
## `live.close()` tears them down and breaks wire cycles.

import fefsm, fefsm/fsm_composition, fefsm/fsm_driver

machine client:
  initial Idle
  final Done
  effects SendReq, RecordReply

  Idle -- Submit / {SendReq} --> Waiting
  Waiting -- Reply / {RecordReply} --> Done

  triggers Idle, Submit
  triggers Waiting, Reply

machine worker:
  initial Ready
  final Done
  guards Cached
  effects StartWork, SendReply

  Ready -- Req[Cached] / {SendReply} --> Done
  Ready -- Req[!Cached] / {StartWork} --> Busy
  Busy -- Complete / {SendReply} --> Done

  triggers Ready, Req
  triggers Busy, Complete

# A circuit with a deadlock, a lost message or an endless cascade does not compile.
const verifiedCircuit = verified(block:
  var net = initCircuit()
  net.addPart("client", client)
  net.addPart("worker", worker)
  net.addWire("client", client, ClientEffect.SendReq, "worker", worker, WorkerTrigger.Req)
  net.addWire("worker", worker, WorkerEffect.SendReply, "client", client, ClientTrigger.Reply)
  net
)

type
  System = ref object
    cached: bool
    log: seq[string]

drive client(s: System):
  effect SendReq = s.log.add("client.SendReq")
  effect RecordReply = s.log.add("client.RecordReply")

drive worker(s: System):
  guard Cached = s.cached
  effect StartWork = s.log.add("worker.StartWork")
  effect SendReply = s.log.add("worker.SendReply")
  activity Busy:
    await sleepAsync(1.milliseconds) # The work that a cached answer saves.
    return Complete

proc runLive(cached: bool): Future[seq[string]] {.async.} =
  let sched = FsmScheduler.new()
  let sys = System(cached: cached)
  let dc = newClient(sys, sched)
  let dw = newWorker(sys, sched)
  # Binds the verified circuit to live drivers and starts all parts in one cascade.
  let live = verifiedCircuit.bindCircuit((client: dc, worker: dw))
  live.start()

  dc.post(Submit)
  await dc.waitFinal()
  doAssert dw.isFinal and sched.livelocks == 0
  await live.close() # Takes the wires off, so nothing holds a driver.
  sys.log

when isMainModule:
  echo "-- composed product"
  echo compose(verifiedCircuit.circuitOf)
  echo "-- live cascade (cached = true)"
  echo waitFor runLive(cached = true)
  echo "-- live cascade (cached = false)"
  echo waitFor runLive(cached = false)
