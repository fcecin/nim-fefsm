## Tests of the rule that one module binds a machine to a context type.

import ./compile_check

const coreCases: seq[Case] = @[
  (
    "two_bindings", -1,
    "a second module cannot bind a machine to the same context type (L22B-01)",
    """
import gates, real_gate, fake_gate
let (real, fake) = (Visit(), Visit())
pushReal(real)
pushFake(fake)
""",
    "one module can bind them",
  ),
  (
    "alias_binding", -1,
    "a non-distinct type alias in a second module still triggers duplicate binding refusal (L22B-01)",
    """
import gates, real_gate, alias_gate
let (real, alias) = (Visit(), Visit())
pushReal(real)
pushAlias(alias)
""",
    "one module can bind them",
  ),
  (
    "own_context", 0,
    "a second module can bind the machine to a context type of its own (L22B-01)",
    """
import gates, real_gate, own_gate
let (real, own) = (Visit(), OwnVisit())
pushReal(real)
pushOwn(own)
doAssert real.log == @["real bell"] and own.log == @["own bell"]
""",
    "",
  ),
  (
    "distinct_context", 0,
    "a second module can bind the machine to a distinct context type (L22B-01)",
    """
import gates, real_gate, distinct_gate
let real = Visit()
let dist = DistinctVisit(Visit())
pushReal(real)
pushDistinct(dist)
doAssert real.log == @["real bell"] and Visit(dist).log == @["distinct bell"]
""",
    "",
  ),
  (
    "same_file_name", 0,
    "two modules with one file name each bind a machine and a context of one name (L24B-02)",
    """
import client/peer as client_peer
import server/peer as server_peer
doAssert client_peer.greet() == @["client"]
doAssert server_peer.greet() == @["server"]
""",
    "",
  ),
  (
    "same_file_name_shared_machine", 0,
    "two modules with one file name each bind a shared machine to their own context of one name (L24B-02)",
    """
import client/side as client_side
import server/side as server_side
doAssert client_side.ring() == @["client"]
doAssert server_side.ring() == @["server"]
""",
    "",
  ),
  (
    "same_file_name_shared_both", -1,
    "two modules with one file name still refuse binding the same shared machine and context (L24B-02)",
    """
import gates
import client/dup as client_dup
import server/dup as server_dup
let v = Visit()
client_dup.ring(v)
server_dup.ring(v)
""",
    "one module can bind them",
  ),
  (
    "tuple_binding", -1,
    "two equal tuple types are one context type for the binding rule (L28B-01)",
    """
import gates, real_room, fake_room
var real: RealRoom
var fake: FakeRoom
pushRealRoom(real)
pushFakeRoom(fake)
""",
    "one module can bind them",
  ),
  (
    "qualified_alias_binding", -1,
    "an alias of a qualified type name still triggers duplicate binding refusal (L28B-01)",
    """
import gates, real_gate, named_gate
let (real, named) = (gates.Visit(), gates.Visit())
pushReal(real)
pushNamed(named)
""",
    "one module can bind them",
  ),
  (
    "generic_alias_binding", -1,
    "a generic alias in a second module still triggers duplicate binding refusal (L28B-01)",
    """
import gates, holders, holder_gate, slot_gate
let (real, slot) = (Holder[int](), Holder[int]())
pushHolder(real)
pushSlot(slot)
""",
    "one module can bind them",
  ),
  (
    "own_tuple", 0,
    "two modules can bind the machine to tuple types with different fields (L28B-01)",
    """
import gates, real_room, other_room
var real: RealRoom
var other: OtherRoom
pushRealRoom(real)
pushOtherRoom(other)
doAssert real.bell == "real bell" and other.sound == "other bell"
""",
    "",
  ),
]

checkMessages(
  "bindings", "One binding for each context type", "", coreCases,
  modules = {
    "gates": """
import fefsm
machine gate:
  initial Shut
  final Open
  effects Ring
  Shut -- Push / {Ring} --> Open
  triggers Shut, Push
type Visit* = ref object
  at*: GateState
  log*: seq[string]
""",
    "real_gate": """
import fefsm, gates
implement gate(v: Visit):
  effect Ring = v.log.add("real bell")
proc pushReal*(v: Visit) = discard gate.step(v, v.at, GateTrigger.Push)
""",
    "fake_gate": """
import fefsm, gates
implement gate(v: Visit):
  effect Ring = v.log.add("fake bell")
proc pushFake*(v: Visit) = discard gate.step(v, v.at, GateTrigger.Push)
""",
    "alias_gate": """
import fefsm, gates
type VisitAlias* = Visit
implement gate(v: VisitAlias):
  effect Ring = v.log.add("alias bell")
proc pushAlias*(v: VisitAlias) = discard gate.step(v, v.at, GateTrigger.Push)
""",
    "own_gate": """
import fefsm, gates
type OwnVisit* = ref object
  at*: GateState
  log*: seq[string]
implement gate(v: OwnVisit):
  effect Ring = v.log.add("own bell")
proc pushOwn*(v: OwnVisit) = discard gate.step(v, v.at, GateTrigger.Push)
""",
    "distinct_gate": """
import fefsm, gates
type DistinctVisit* = distinct Visit
implement gate(v: DistinctVisit):
  effect Ring = Visit(v).log.add("distinct bell")
proc pushDistinct*(v: DistinctVisit) = discard gate.step(v, Visit(v).at, GateTrigger.Push)
""",
    "client/peer": """
import fefsm
machine handshake:
  initial Idle
  final Done
  effects Greet
  Idle -- Go / {Greet} --> Done
  triggers Idle, Go
type Peer = ref object
  at: HandshakeState
  log: seq[string]
implement handshake(p: Peer):
  effect Greet = p.log.add("client")
proc greet*(): seq[string] =
  let p = Peer()
  discard handshake.step(p, p.at, HandshakeTrigger.Go)
  p.log
""",
    "server/peer": """
import fefsm
machine handshake:
  initial Idle
  final Done
  effects Greet
  Idle -- Go / {Greet} --> Done
  triggers Idle, Go
type Peer = ref object
  at: HandshakeState
  log: seq[string]
implement handshake(p: Peer):
  effect Greet = p.log.add("server")
proc greet*(): seq[string] =
  let p = Peer()
  discard handshake.step(p, p.at, HandshakeTrigger.Go)
  p.log
""",
    "client/side": """
import fefsm, ../gates
type Peer = ref object
  at: GateState
  log: seq[string]
implement gate(p: Peer):
  effect Ring = p.log.add("client")
proc ring*(): seq[string] =
  let p = Peer()
  discard gate.step(p, p.at, GateTrigger.Push)
  p.log
""",
    "server/side": """
import fefsm, ../gates
type Peer = ref object
  at: GateState
  log: seq[string]
implement gate(p: Peer):
  effect Ring = p.log.add("server")
proc ring*(): seq[string] =
  let p = Peer()
  discard gate.step(p, p.at, GateTrigger.Push)
  p.log
""",
    "client/dup": """
import fefsm, ../gates
implement gate(v: Visit):
  effect Ring = v.log.add("client")
proc ring*(v: Visit) = discard gate.step(v, v.at, GateTrigger.Push)
""",
    "server/dup": """
import fefsm, ../gates
implement gate(v: Visit):
  effect Ring = v.log.add("server")
proc ring*(v: Visit) = discard gate.step(v, v.at, GateTrigger.Push)
""",
    "real_room": """
import fefsm, gates
type RealRoom* = tuple[at: GateState, bell: string]
implement gate(v: var RealRoom):
  effect Ring:
    v.bell = "real bell"
proc pushRealRoom*(v: var RealRoom) = discard gate.step(v, v.at, GateTrigger.Push)
""",
    "fake_room": """
import fefsm, gates
type FakeRoom* = tuple[at: GateState, bell: string]
implement gate(v: var FakeRoom):
  effect Ring:
    v.bell = "fake bell"
proc pushFakeRoom*(v: var FakeRoom) = discard gate.step(v, v.at, GateTrigger.Push)
""",
    "other_room": """
import fefsm, gates
type OtherRoom* = tuple[at: GateState, sound: string]
implement gate(v: var OtherRoom):
  effect Ring:
    v.sound = "other bell"
proc pushOtherRoom*(v: var OtherRoom) = discard gate.step(v, v.at, GateTrigger.Push)
""",
    "named_gate": """
import fefsm, gates
type Visit* = gates.Visit
implement gate(v: Visit):
  effect Ring = v.log.add("named bell")
proc pushNamed*(v: Visit) = discard gate.step(v, v.at, GateTrigger.Push)
""",
    "holders": """
import gates
type Holder*[T] = ref object
  at*: GateState
  log*: seq[string]
  extra*: T
""",
    "holder_gate": """
import fefsm, gates, holders
implement gate(v: Holder[int]):
  effect Ring = v.log.add("holder bell")
proc pushHolder*(v: Holder[int]) = discard gate.step(v, v.at, GateTrigger.Push)
""",
    "slot_gate": """
import fefsm, gates, holders
type Slot*[T] = Holder[T]
implement gate(v: Slot[int]):
  effect Ring = v.log.add("slot bell")
proc pushSlot*(v: Slot[int]) = discard gate.step(v, v.at, GateTrigger.Push)
""",
  },
)

when not defined(fefsmNoChronos):
  const driverCases: seq[Case] = @[
    (
      "two_drive_bindings", -1,
      "a second module cannot drive a machine on the same context type without hooks external (L22B-01)",
      """
import fefsm/fsm_driver, gates
from drive_real import nil
from drive_fake import nil
let (real, fake) = (Visit(), Visit())
drive_real.newGate(real).start(GateTrigger.Push)
drive_fake.newGate(fake).start(GateTrigger.Push)
""",
      "one module can bind them",
    ),
    (
      "drive_hooks_external", 0,
      "a second module can drive a machine on the same context type using hooks external (L22B-01)",
      """
import fefsm/fsm_driver, gates
from drive_real import nil
from drive_ext import nil
let (real, ext) = (Visit(), Visit())
drive_real.newGate(real).start(GateTrigger.Push)
drive_ext.newGate(ext).start(GateTrigger.Push)
doAssert real.log == @["real bell"] and ext.log == @["real bell"]
""",
      "",
    ),
    (
      "drive_hook_after_hookless", -1,
      "a drive with `unhandled` below a drive without hooks for the same types is refused (L23B-01)",
      """
import fefsm, fefsm/fsm_driver, turns
drive turn(v: Visit):
  discard
drive TurnMachine(v: Visit):
  unhandled = inc v.misses
let v = Visit()
let d = newTurnMachine(turn, v)
d.start()
d.post(TurnTrigger.Pull)
doAssert d.unhandledEvents == 1 and v.misses == 1
""",
      "would never run",
    ),
    (
      "drive_hook_before_hookless", 0,
      "a drive with `unhandled` above a drive without hooks serves both constructors (L23B-01)",
      """
import fefsm, fefsm/fsm_driver, turns
drive TurnMachine(v: Visit):
  unhandled = inc v.misses
drive turn(v: Visit):
  discard
let v = Visit()
for d in [newTurnMachine(turn, v), newTurn(v)]:
  d.start()
  d.post(TurnTrigger.Pull)
doAssert v.misses == 2
""",
      "",
    ),
    (
      "drive_hook_after_hookless_module", -1,
      "a drive with `unhandled` is refused when an earlier module drives the types without hooks (L23B-01)",
      """
import fefsm/fsm_driver, turns
from quiet_turn import nil
from counting_turn import nil
let v = Visit()
let d = counting_turn.newTurn(v)
d.start()
d.post(TurnTrigger.Pull)
doAssert v.misses == 1
""",
      "would never run",
    ),
    (
      "drive_hook_after_external", -1,
      "a drive with hooks below a `hooks external` drive for the same types is refused (L24B-03)",
      """
import fefsm/fsm_driver, gates
from drive_manual import nil
from drive_fake import nil
let v = Visit()
drive_fake.newGate(v).start(GateTrigger.Push)
doAssert v.log == @["fake bell"]
""",
      "would never run",
    ),
    (
      "impl_hook_after_external", -1,
      "an `implement` below a `hooks external` drive for the same types is refused (L24B-03)",
      """
import fefsm/fsm_driver, gates
from drive_manual import nil
from impl_fake import nil
var v = Visit()
impl_fake.pushVar(v)
doAssert v.log == @["fake bell"]
""",
      "would never run",
    ),
    (
      "same_file_name_hookless_drive", 0,
      "two modules with one file name do not collide on hookless vs hooked `drive` (L24B-02)",
      """
import client/quiet as client_quiet
import server/quiet as server_quiet
doAssert client_quiet.run() == 0
doAssert server_quiet.run() == 1
""",
      "",
    ),
  ]

  checkMessages(
    "bindings_drive", "One driver binding per context type", "", driverCases,
    modules = {
      "gates": """
import fefsm
machine gate:
  initial Shut
  final Open
  effects Ring
  Shut -- Push / {Ring} --> Open
  triggers Shut, Push
type Visit* = ref object
  at*: GateState
  log*: seq[string]
""",
      "drive_real": """
import fefsm, fefsm/fsm_driver, gates
drive gate(v: Visit):
  effect Ring = v.log.add("real bell")
""",
      "drive_fake": """
import fefsm, fefsm/fsm_driver, gates
drive gate(v: Visit):
  effect Ring = v.log.add("fake bell")
""",
      "drive_ext": """
import fefsm, fefsm/fsm_driver, gates, drive_real
drive gate(v: Visit):
  hooks external
""",
      "turns": """
import fefsm
machine turn:
  initial Shut
  final Open
  Shut -- Push --> Ajar
  Ajar -- Pull --> Open
  triggers Shut, Push
  triggers Ajar, Pull
type Visit* = ref object
  misses*: int
""",
      "quiet_turn": """
import fefsm, fefsm/fsm_driver, turns
drive turn(v: Visit):
  discard
""",
      "counting_turn": """
import fefsm, fefsm/fsm_driver, turns
drive turn(v: Visit):
  unhandled = inc v.misses
""",
      "drive_manual": """
import fefsm, fefsm/fsm_driver, gates
proc runEffect*(v: Visit, e: GateEffect) {.gcsafe, raises: [].} =
  v.log.add("manual bell")
drive gate(v: Visit):
  hooks external
""",
      "impl_fake": """
import fefsm, gates
implement gate(v: Visit):
  effect Ring = v.log.add("fake bell")
proc pushVar*(v: var Visit) = discard gate.step(v, v.at, GateTrigger.Push)
""",
      "client/quiet": """
import fefsm, fefsm/fsm_driver
machine turn:
  initial Shut
  final Open
  Shut -- Push --> Open
  triggers Shut, Push
type Visit = ref object
  misses: int
drive turn(v: Visit):
  discard
proc run*(): int =
  let v = Visit()
  let d = newTurn(v)
  d.start()
  d.post(TurnTrigger.Push)
  v.misses
""",
      "server/quiet": """
import fefsm, fefsm/fsm_driver
machine turn:
  initial Shut
  final Open
  Shut -- Push --> Ajar
  Ajar -- Pull --> Open
  triggers Shut, Push
  triggers Ajar, Pull
type Visit = ref object
  misses: int
drive turn(v: Visit):
  unhandled = inc v.misses
proc run*(): int =
  let v = Visit()
  let d = newTurn(v)
  d.start()
  d.post(TurnTrigger.Pull)
  v.misses
""",
    },
  )
