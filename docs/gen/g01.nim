## The data of `examples/e01_turnstile.nim`.

import ./[extract, dump]

const example = "../../examples/e01_turnstile.nim"

declarationsOf(example)

proc add(d: Docs) =
  d.addMachine("turnstile", turnstile)
  d.expansions["turnstile-machine"] = %expansionOf(example, "turnstile")

when isMainModule:
  let d = newDocs()
  add(d)
  d.write("g01")
