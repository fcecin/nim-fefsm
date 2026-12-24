## The specification of a circuit: the parts, the wires between them, the checks of
## both, and the diagrams of the parts with their wires. `fefsm/fsm_composition`
## computes the product of a circuit and re-exports this module, and a driver can
## bind the wires with no import of the composition engine.
##
## Invariants:
## * A `FsmCircuit` is a plain value with public fields, so nothing holds for it
##   until `checkCircuit` finds no error. Each function that reads a circuit from
##   outside runs `validateCircuit` first.
## * The checks run in a fixed order, because the first error is the message of
##   `validateCircuit`.
## * This module knows no cascade and no product state.

{.push raises: [].}

import std/[sets, strutils]
import ../[fsm_core, fsm_erasure]
import ./[constraints, modelops, texts]

const FsmMaxProductStates* = 65_536
  ## Default upper bound on reachable product states explored by `compose` when
  ## `FsmCircuit.maxStates` is `0`.

const FsmMaxProductTransitions* = 4_194_304
  ## Default upper bound on total product transitions explored by `compose` when
  ## `FsmCircuit.maxTransitions` is `0`. Prevents `states * branches` OOM blowups.

type
  FsmWire* = object
    ## Connects `effect` of `fromPart` to `trigger` of `toPart`.
    fromPart*, effect*, toPart*, trigger*: int

  FsmCircuit* = object
    ## Specification of multiple `FsmModel` parts wired together via `FsmWire`s.
    names*: seq[string]
    parts*: seq[FsmModel]
    wires*: seq[FsmWire]
    occurrences*: int ## Guard occurrences per part in a cascade (0 defaults to 1).
    open*: bool
      ## When true, wired triggers remain externally triggerable as inputs of
      ## the product (e.g., pub/sub broker events).
    maxStates*: int
      ## Upper bound on reachable product states explored by `compose`
      ## (`0` defaults to `FsmMaxProductStates`).
    maxTransitions*: int
      ## Upper bound on total product transitions explored by `compose`
      ## (`0` defaults to `FsmMaxProductTransitions`). Guard branches that yield
      ## no transition (e.g., ended by a finding or capped by `maxStates`), each
      ## stored `Incompatible` finding, heavy guard-fact retention (>32 facts per
      ## branch), and each full 32 effects of a transition count too.

  FsmVerifiedCircuit* = object
    ## Proof-carrying wrapper around a `FsmCircuit` that passed `verify(compose(net))`.
    ## Construct at compile time with `verified(net)` or at runtime with
    ## `verifyCircuit(net)`, then bind live drivers with `bindCircuit`.
    verified: bool
    spec: FsmCircuit

func makeVerifiedCircuit*(net: FsmCircuit): FsmVerifiedCircuit =
  ## Internal constructor used by `fefsm/fsm_composition` after `verify(compose(net)).ok`.
  FsmVerifiedCircuit(verified: true, spec: net)

func isVerified*(v: FsmVerifiedCircuit): bool {.inline.} =
  ## True when `v` was constructed by `verified(net)` or `verifyCircuit(net)`
  ## (false for a default-initialized zero value).
  v.verified

func circuitOf*(v: FsmVerifiedCircuit): lent FsmCircuit {.inline.} =
  ## Read-only view of the underlying verified `FsmCircuit`.
  if not v.verified:
    raiseAssert "FsmVerifiedCircuit is uninitialized; construct it with `verified(net)` or `verifyCircuit(net)`"
  v.spec

func initCircuit*(
    open = false, occurrences = 1, maxStates = FsmMaxProductStates
): FsmCircuit =
  ## Creates a circuit with no parts. The parameters set the fields of
  ## `FsmCircuit` with the same names.
  FsmCircuit(open: open, occurrences: occurrences, maxStates: maxStates)

func addPart*(net: var FsmCircuit, name: string, m: FsmModel): int {.discardable.} =
  ## Adds `m` as the part `name`, and returns the index of the part.
  net.names.add(name)
  net.parts.add(m)
  net.parts.high

func addPart*[S, T, G, E](
    net: var FsmCircuit, name: string, m: FsmMachine[S, T, G, E]
): int {.discardable.} =
  ## Adds the typed machine `m` as the part `name`, and returns the index of
  ## the part.
  circuit.addPart(net, name, fsm_erasure.toModel(m))

func partIndex*(net: FsmCircuit, name: string): int =
  ## Index of the part `name`, or `-1`.
  net.names.find(name)

func knownPart(net: FsmCircuit, name: string): int =
  result = net.partIndex(name)
  if result notin 0 ..< net.parts.len:
    raiseAssert "circuit has no part named `" & name & "` (parts: " &
      net.names.join(", ") & ")"

func checkElement(what, partName, name: string, id: int, table: openArray[string]) =
  ## The part `partName` must have the element `name` at `id`. If not, the
  ## machine of the caller is not the machine of the part, and the wire would
  ## go to a wrong place.
  if id notin 0 ..< table.len or table[id] != name:
    raiseAssert "circuit part `" & partName & "` has no " & what & " `" & name &
      "`; pass the machine that was added as `" & partName & "`"

func wire*[S1, T1, G1, E1, S2, T2, G2, E2](
    net: FsmCircuit,
    fromPart: string,
    fromMachine: FsmMachine[S1, T1, G1, E1],
    effect: E1,
    toPart: string,
    toMachine: FsmMachine[S2, T2, G2, E2],
    trigger: T2,
): FsmWire =
  ## The wire from `effect` of the part `fromPart` to `trigger` of the part
  ## `toPart`. The machines are the ones of the two parts. Raises
  ## `AssertionDefect` when `net` has no such part, or when a part does not have the
  ## name of `effect` or `trigger` at the same position. Another machine with that
  ## name there passes, and the wire is the same.
  result = FsmWire(
    fromPart: circuit.knownPart(net, fromPart),
    effect: fsm_erasure.effectIndex(fromMachine, effect),
    toPart: circuit.knownPart(net, toPart),
    trigger: fsm_erasure.triggerIndex(toMachine, trigger),
  )
  checkElement(
    "effect", fromPart, texts.nameOf(effect), result.effect,
    net.parts[result.fromPart].effects,
  )
  checkElement(
    "trigger", toPart, texts.nameOf(trigger), result.trigger,
    net.parts[result.toPart].triggers,
  )

func addWire*[S1, T1, G1, E1, S2, T2, G2, E2](
    net: var FsmCircuit,
    fromPart: string,
    fromMachine: FsmMachine[S1, T1, G1, E1],
    effect: E1,
    toPart: string,
    toMachine: FsmMachine[S2, T2, G2, E2],
    trigger: T2,
) =
  ## Adds the typed `wire` to `net.wires`.
  system.add(
    net.wires,
    circuit.wire(net, fromPart, fromMachine, effect, toPart, toMachine, trigger),
  )

func partLabel(net: FsmCircuit, part: int): string =
  ## The name of `part`, or its index when the circuit has too few names.
  if part < net.names.len: net.names[part] else: "#" & $part

func checkParts(errors: var seq[string], net: FsmCircuit) =
  for p, part in net.parts:
    let partErrors = checkModel(part)
    errors.add(partErrors)
    # The solver reads the guard ids, so it needs a model with no error.
    if partErrors.len == 0 and part.hasConstraints:
      case part.constraintOutcome
      of satPossible:
        discard
      of satImpossible:
        errors.add(
          "circuit part `" & net.partLabel(p) & "` has contradictory guard constraints"
        )
      of satTooLarge:
        errors.add(satLimitText)

func checkPartNames(errors: var seq[string], net: FsmCircuit) =
  var seenNames: HashSet[string]
  for name in net.names:
    if name.len == 0:
      errors.add("circuit part names must be non-empty")
    if '.' in name:
      errors.add("circuit part name `" & name & "` must not contain `.`")
    if seenNames.containsOrIncl(name):
      errors.add("duplicate circuit part name `" & name & "`")

func checkWires(errors: var seq[string], net: FsmCircuit) =
  var seenWires: HashSet[(int, int, int, int)]
  for wire in net.wires:
    if wire.fromPart notin 0 ..< net.parts.len or wire.toPart notin 0 ..< net.parts.len:
      errors.add(
        "wire part index out of range (" & $wire.fromPart & " -> " & $wire.toPart &
          " for " & $net.parts.len & " parts)"
      )
      continue
    template effects(): untyped =
      net.parts[wire.fromPart].effects

    template triggers(): untyped =
      net.parts[wire.toPart].triggers

    if wire.effect notin 0 ..< effects.len:
      errors.add(
        "wire effect " & $wire.effect & " out of range for part " &
          net.partLabel(wire.fromPart)
      )
    if wire.trigger notin 0 ..< triggers.len:
      errors.add(
        "wire trigger " & $wire.trigger & " out of range for part " &
          net.partLabel(wire.toPart)
      )
    let key = (wire.fromPart, wire.effect, wire.toPart, wire.trigger)
    if wire.effect in 0 ..< effects.len and wire.trigger in 0 ..< triggers.len and
        seenWires.containsOrIncl(key):
      errors.add(
        "duplicate wire from " & net.partLabel(wire.fromPart) & "." &
          effects[wire.effect] & " to " & net.partLabel(wire.toPart) & "." &
          triggers[wire.trigger]
      )

func checkCircuit*(net: FsmCircuit): seq[string] =
  ## Returns every error for which `compose` refuses `net`: a part that is no
  ## valid model, a wrong name or bound, and a wire that goes nowhere or is
  ## there two times. An empty result means that `compose` can read `net`.
  # The checks run in a fixed order, because the first error is the message of
  # `compose`.
  if net.parts.len == 0:
    result.add("circuit has no parts")
  if net.names.len != net.parts.len:
    result.add(
      "circuit has " & $net.names.len & " names but " & $net.parts.len & " parts"
    )
  result.checkParts(net)
  result.checkPartNames(net)
  if net.occurrences < 0:
    result.add("circuit occurrences must be >= 0")
  if net.occurrences > FsmMaxCascadeSteps:
    result.add(
      "circuit occurrences (" & $net.occurrences & ") exceeds FsmMaxCascadeSteps (" &
        $FsmMaxCascadeSteps & ")"
    )
  if net.maxStates < 0:
    result.add("circuit maxStates must be >= 0")
  if net.maxTransitions < 0:
    result.add("circuit maxTransitions must be >= 0")
  result.checkWires(net)

func validateCircuit*(net: FsmCircuit) =
  ## Raises `AssertionDefect` with the first error of `checkCircuit`.
  let errors = checkCircuit(net)
  if errors.len > 0:
    raiseAssert errors[0]

# --- Diagrams -------------------------------------------------------------------

func wireText(net: FsmCircuit, wire: FsmWire): string =
  ## The label of a wire: `Effect -> Trigger`.
  net.parts[wire.fromPart].effects[wire.effect] & " -> " &
    net.parts[wire.toPart].triggers[wire.trigger]

func flowchartQuoted(text: string): string =
  ## `text` as a quoted label of a Mermaid flowchart. Mermaid reads such a label as
  ## HTML, and as Markdown when it begins with a backtick. Escapes `direction`
  ## before `LR`/`RL`/`TB`/`BT`/`TD` because Mermaid's flowchart lexer matches
  ## `.*direction\s+(?:LR|RL|TB|BT|TD)` even inside quotes.
  "\"" &
    escapeMermaidDirection(
      text.multiReplace(
        ("#", "#35;"), ("&", "#amp;"), ("\"", "#quot;"), ("<", "#lt;"), ("`", "#96;"),
        ("\r\n", "<br>"), ("\r", "<br>"), ("\n", "<br>"),
      ),
      stateDiagram = false,
    ) & "\""

func toMermaid*(net: FsmCircuit): string =
  ## Renders the parts and the wires of `net` as a Mermaid `flowchart LR`, with one
  ## arrow `Effect -> Trigger` for each wire. It computes no product, so it also
  ## draws a circuit that is too large for `compose`. Raises `AssertionDefect` with
  ## the first error of `checkCircuit`.
  validateCircuit(net)
  var lines = @["flowchart LR"]
  # The id of a part is its index, because a name can be a word of Mermaid.
  for i, name in net.names:
    lines.add("  p" & $i & "[" & flowchartQuoted(name) & "]")
  for wire in net.wires:
    lines.add(
      "  p" & $wire.fromPart & " -- " & flowchartQuoted(net.wireText(wire)) & " --> p" &
        $wire.toPart
    )
  lines.join("\n")

func toDot*(net: FsmCircuit): string =
  ## Renders the parts and the wires of `net` as a Graphviz DOT `digraph`. The same
  ## as `toMermaid` in all else.
  validateCircuit(net)
  var lines =
    @["digraph \"circuit\" {", "  rankdir=LR;", "  node [shape=box, style=rounded];"]
  for name in net.names:
    lines.add("  " & dotQuoted(name) & ";")
  for wire in net.wires:
    lines.add(
      "  " & dotQuoted(net.names[wire.fromPart]) & " -> " &
        dotQuoted(net.names[wire.toPart]) & " [label=" & dotQuoted(net.wireText(wire)) &
        "];"
    )
  lines.add("}")
  lines.join("\n")
