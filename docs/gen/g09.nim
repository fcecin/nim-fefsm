## Generates site data for `examples/e09_compose.nim`
## (client-worker composition, product model, and live FsmScheduler cascade logs).

import ./[extract, dump]

const example = "../../examples/e09_compose.nim"

declarationsOf(example)

proc add(d: Docs) =
  let product = compose(circuit)
  doAssert product.findings.len == 0
  doAssert verify(toModel(product)).len == 0
  d.addMachine("compose-client", client)
  d.addMachine("compose-worker", worker)
  d.addModel("compose-product", toModel(product), $product)
  d.extra["composeDemo"] = %*{
    "wires": [
      {"from": "client.SendReq", "to": "worker.Req"},
      {"from": "worker.SendReply", "to": "client.Reply"},
    ],
    "liveCached": runLive(cached = true),
    "liveUncached": runLive(cached = false),
  }

when isMainModule:
  let d = newDocs()
  add(d)
  d.write("g09")
