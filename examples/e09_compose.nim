## Demonstrates multi-machine composition (`FsmCircuit`, `FsmWire`, `compose`),
## verifying the composed `FsmProduct` directly with `verify(toModel(product))`,
## and running the same wired machines live on a shared Chronos `FsmScheduler`.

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

let circuit = FsmCircuit(
  names: @["client", "worker"],
  parts: @[toModel(client), toModel(worker)],
  wires: @[
    FsmWire(
      fromPart: 0,
      effect: effectIndex(client, ClientEffect.SendReq),
      toPart: 1,
      trigger: triggerIndex(worker, WorkerTrigger.Req),
    ),
    FsmWire(
      fromPart: 1,
      effect: effectIndex(worker, WorkerEffect.SendReply),
      toPart: 0,
      trigger: triggerIndex(client, ClientTrigger.Reply),
    ),
  ],
)

type
  System = ref object
    cached: bool
    log: seq[string]
    sendToWorker: proc(t: WorkerTrigger) {.gcsafe, raises: [].}
    sendToClient: proc(t: ClientTrigger) {.gcsafe, raises: [].}

drive client(s: System):
  effect SendReq:
    s.log.add("client.SendReq")
    s.sendToWorker(WorkerTrigger.Req)
  effect RecordReply = s.log.add("client.RecordReply")

drive worker(s: System):
  guard Cached = s.cached
  effect StartWork = s.log.add("worker.StartWork")
  effect SendReply:
    s.log.add("worker.SendReply")
    s.sendToClient(ClientTrigger.Reply)

proc runLive(cached: bool): seq[string] =
  let sched = FsmScheduler.new()
  let sys = System(cached: cached)
  let dc = newClient(sys, sched)
  let dw = newWorker(sys, sched)
  sys.sendToWorker = proc(t: WorkerTrigger) {.gcsafe, raises: [].} = dw.post(t)
  sys.sendToClient = proc(t: ClientTrigger) {.gcsafe, raises: [].} = dc.post(t)

  sched.cascade:
    dc.start()
    dw.start()

  dc.post(ClientTrigger.Submit)
  if not cached:
    doAssert dc.state == ClientState.Waiting and dw.state == WorkerState.Busy
    dw.post(WorkerTrigger.Complete)
  doAssert dc.isFinal and dw.isFinal
  sys.log

when isMainModule:
  let product = compose(circuit)
  doAssert product.findings.len == 0
  doAssert verify(toModel(product)).len == 0
  echo "-- composed product"
  echo product
  echo "-- live cascade (cached = true)"
  echo runLive(cached = true)
  echo "-- live cascade (cached = false)"
  echo runLive(cached = false)
