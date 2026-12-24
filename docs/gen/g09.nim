## Generates site data for `examples/e09_compose.nim`
## (client-worker composition, product model, and live FsmScheduler cascade logs).

import ./[extract, dump]

const example = "../../examples/e09_compose.nim"

declarationsOf(example)

proc add(d: Docs) =
  let net = verifiedCircuit.circuitOf
  let product = compose(net)
  let report = verify(product)
  doAssert report.ok, $report
  d.addMachine("compose-client", client)
  d.addMachine("compose-worker", worker)
  d.addModel("compose-product", toModel(product), $product)
  var wires = newJArray()
  for edge in net.wires:
    let source = net.names[edge.fromPart] & "." & net.parts[edge.fromPart].effects[edge.effect]
    let target = net.names[edge.toPart] & "." & net.parts[edge.toPart].triggers[edge.trigger]
    wires.add(%*{"from": source, "to": target})
  d.extra["composeDemo"] = %*{
    "wires": wires,
    "liveCached": waitFor runLive(cached = true),
    "liveUncached": waitFor runLive(cached = false),
  }

when isMainModule:
  let d = newDocs()
  add(d)
  d.write("g09")
