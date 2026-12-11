## The data of `examples/e05_delivery.nim`, and the machine of the port of PR
## 4791 for each configuration.

import std/[options, strutils]
import ./[extract, dump]
from ../../tests/delivery/delivery_machine import nil

declarationsOf("../../examples/e05_delivery.nim")

proc add(d: Docs) =
  d.addMachine("send", send)
  var configs = newJArray()
  # The configurations of the tests of the port, so the site shows the
  # machines that the tests verify.
  for (level, transports, resend) in delivery_machine.configurations():
    let found = delivery_machine.deliveryMachine(level, transports, resend)
    if found.isNone():
      continue
    var names: seq[string]
    for t in transports:
      names.add($t)
    let name = "pr/" & $level & "/" & names.join("+") & (if resend: "/resend" else: "")
    d.machines[name] = machineJson(found.get(), full = false)
    d.machines[name]["findings"] = found.get().findingsJson()
    configs.add(
      %*{"name": name, "level": $level, "transports": names, "resend": resend}
    )
  d.extra["prConfigs"] = configs

when isMainModule:
  let d = newDocs()
  add(d)
  d.write("g05")
