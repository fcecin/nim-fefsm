## Generates site data for `examples/e08_regions_constraints.nim`
## (nested laminar regions + guard constraints + stack-allocated `var` context).

import ./[extract, dump]

const example = "../../examples/e08_regions_constraints.nim"

declarationsOf(example)

proc add(d: Docs) =
  d.addMachine("checkout", checkout)
  d.machines["checkout"]["mermaidNoAmbient"] = %checkout.toMermaid(showAmbient = false)

when isMainModule:
  let d = newDocs()
  add(d)
  d.write("g08")
