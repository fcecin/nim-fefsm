## The data of `examples/e07_poll.nim`: its machine. The machine has an
## internal transition in a state that has state effects. Thus the check of
## the simulator of the site covers a move that does not exit and does not
## enter its state.

import ./[extract, dump]

declarationsOf("../../examples/e07_poll.nim")

proc add(d: Docs) =
  d.addMachine("poll", poll)

when isMainModule:
  let d = newDocs()
  add(d)
  d.write("g07")
