## The data of `examples/e02_door.nim`.

import ./[extract, dump]

declarationsOf("../../examples/e02_door.nim")

proc add(d: Docs) =
  d.addMachine("door", door)
  # No lab shows the door with two bugs. The check of the simulator runs its
  # moves, so it has its table and no print, diagram or finding.
  d.addMachine("door-buggy", buggy, full = false)

when isMainModule:
  let d = newDocs()
  add(d)
  d.write("g02")
