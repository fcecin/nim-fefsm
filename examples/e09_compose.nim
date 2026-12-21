## One circuit, checked and then run. `initCircuit`, `addPart` and `addWire`
## describe a client and a worker with the wires between them. `compose` explores
## every state that the two can reach together, `verify(product)` checks the
## result while the program compiles, and `bindCircuit` gives the wires of the
## same constant to live Chronos drivers on one `FsmScheduler`. So what runs is
## what was verified. `startCircuit` and `closeCircuit` take the same drivers.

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

const circuit = block:
  var net = initCircuit()
  net.addPart("client", client)
  net.addPart("worker", worker)
  net.addWire("client", client, ClientEffect.SendReq, "worker", worker, WorkerTrigger.Req)
  net.addWire("worker", worker, WorkerEffect.SendReply, "client", client, ClientTrigger.Reply)
  net

# A circuit with a deadlock, a lost message or an endless cascade does not compile.
static:
  let report = verify(compose(circuit))
  doAssert report.ok, $report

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
  # Adds the wires of the circuit, after it has checked that each driver runs the
  # machine of its part.
  let drivers = (client: dc, worker: dw)
  circuit.bindCircuit(drivers)
  startCircuit(drivers) # All starts in one cascade, as `compose` computes them.

  dc.post(Submit)
  await dc.waitFinal()
  doAssert dw.isFinal and sched.livelocks == 0
  await closeCircuit(drivers) # Takes the wires off, so nothing holds a driver.
  sys.log

when isMainModule:
  echo "-- composed product"
  echo compose(circuit)
  echo "-- live cascade (cached = true)"
  echo waitFor runLive(cached = true)
  echo "-- live cascade (cached = false)"
  echo waitFor runLive(cached = false)
