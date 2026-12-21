## Printing, diffing, and diagram generation (Mermaid and Graphviz DOT).
##
## * `$` renders a transition or machine in round-trippable arrow notation
##   (which `addText` can parse back into a machine).
## * `lines` gives the canonical lines of a machine or of a model. With
##   `full = false` they leave out the initial and final states and the trigger
##   contracts.
## * `diff` computes an LCS line diff between two machines or two models.
## * `toMermaid` generates a `stateDiagram-v2` diagram (with composite boxes
##   for groups).
## * `toDot` generates a Graphviz `digraph` (with cluster subgraphs for
##   groups).

{.push raises: [].}

import std/[sets, strutils]
import ./[fsm_core, fsm_erasure]
import ./private/[modelops, texts]

func labelText[S, T, G, E](arrow: FsmTransition[S, T, G, E]): string =
  arrowLabel(
    setNames(arrow.triggers),
    setNames(arrow.guards),
    setNames(arrow.negated),
    setNames(arrow.effects),
  )

func `$`*[S, T, G, E](arrow: FsmTransition[S, T, G, E]): string =
  ## Formats `arrow` in UML arrow notation (`From -- Triggers[Guards] / {Effects} --> To`,
  ## or without `--> To` for internal transitions).
  if arrow.internal:
    $arrow.source & " -- " & labelText(arrow)
  else:
    $arrow.source & " -- " & labelText(arrow) & " --> " & $arrow.target

func `$`*[S, T, G, E](fired: FsmFiredTransition[S, T, G, E]): string =
  ## Formats the fired transition, prefixed with `unhandled ` when `not handled`.
  if fired.handled:
    fsm_render.`$`(fired.transition)
  else:
    "unhandled " & fsm_render.`$`(fired.transition)

func effectLine(subject, boundary: string, effects: openArray[string]): string =
  ## Entry or exit effects of a state or of a group: `Idle.entry / {Setup}` or
  ## `group busy.entry / {Setup}`.
  subject & "." & boundary & " / " & braced(effects)

func constraintClauses[SetT](
    exclusives, exhaustives: openArray[SetT]
): seq[tuple[directive: string, clause: SetT]] =
  ## The clauses of guards with their directives. An `exclusive` clause that is
  ## `exhaustive` too gives one `oneOf`.
  var matched = newSeq[bool](exhaustives.len)
  for clause in exclusives:
    var directive = "exclusive "
    for j, exhaustive in exhaustives:
      if not matched[j] and exhaustive == clause:
        matched[j] = true
        directive = "oneOf "
        break
    result.add((directive, clause))
  for j, clause in exhaustives:
    if not matched[j]:
      result.add(("exhaustive ", clause))

func contractLines[S, T, G, E](m: FsmMachine[S, T, G, E]): seq[string] =
  ## The final states, the ambient triggers, and each explicit declaration of
  ## `setTriggers` and `setAmbient`, in the order of the states.
  if m.final != {}:
    result.add("final " & bracedSet(m.final))
  if m.ambient != {}:
    result.add("ambient " & bracedSet(m.ambient))
  for state in S:
    if m.isDeclared(state):
      result.add("triggers " & $state & ", " & bracedSet(m.triggers(state)))
  for state in S:
    if m.isAmbientDeclared(state):
      result.add("ambient " & $state & ", " & bracedSet(m.declaredAmbient(state)))

func lines*[S, T, G, E](m: FsmMachine[S, T, G, E], full = true): seq[string] =
  ## Canonical line representation of `m` in arrow syntax: groups, guard
  ## constraints, the initial state with the start effects, final states, ambient
  ## triggers, each explicit `triggers` and per-state `ambient` declaration,
  ## transitions (by source state), group effects, and state effects.
  ##
  ## So two machines with equal lines have the same structure, and `addText` reads
  ## the lines back. Source locations are no part of it, and elements are told
  ## apart by their names.
  ##
  ## With `full = false`, the lines leave out `final`, `ambient`, `triggers`, and an
  ## `initial` with no start effects: what is left is what a step does.
  for group in m.groups:
    result.add("group " & group.name & " = " & bracedSet(group.states))
  when G isnot FsmNoGuard:
    for (directive, clause) in constraintClauses(m.exclusives, m.exhaustives):
      result.add(directive & bracedSet(clause))
    for (a, b) in m.implications:
      result.add("implies " & $a & ", " & $b)
  if m.startEffects != {}:
    result.add(startLine($m.initial, setNames(m.startEffects)))
  elif full:
    result.add("initial " & $m.initial)
  if full:
    result.add(contractLines(m))
  for arrow in fsm_core.transitions(m):
    result.add(fsm_render.`$`(arrow))
  for group in m.groups:
    let subject = "group " & group.name
    if group.entries != {}:
      result.add(effectLine(subject, "entry", setNames(group.entries)))
    if group.exits != {}:
      result.add(effectLine(subject, "exit", setNames(group.exits)))
  for state in S:
    if m.entryEffects(state) != {}:
      result.add(effectLine($state, "entry", setNames(m.entryEffects(state))))
  for state in S:
    if m.exitEffects(state) != {}:
      result.add(effectLine($state, "exit", setNames(m.exitEffects(state))))

func modelContractLines(m: FsmModel): seq[string] =
  ## The final states and the triggers of each state. A model has no
  ## machine-wide `ambient`, so each state has a line of its own. `# inferred`
  ## marks triggers that no `setTriggers` or `setAmbient` declared.
  if m.expectFinal or not m.final.isEmpty:
    result.add("final " & texts.braced(m.states.names(m.final)))
  template addTriggers(directive: string, table: seq[FsmBits], declared: FsmBits) =
    for state, triggers in table:
      if state in declared or not triggers.isEmpty:
        result.add(
          directive & m.states[state] & ", " & texts.braced(m.triggers.names(triggers)) &
            (if state in declared: "" else: " # inferred")
        )

  addTriggers("triggers ", m.stateTriggers, m.declared)
  addTriggers("ambient ", m.ambient, m.ambientDeclared)

func lines*(m: FsmModel, full = true): seq[string] =
  ## Canonical line representation of a type-erased model.
  ##
  ## With `full = false`, the lines of `toModel(machine)` are the lines of
  ## `machine`. The full lines of the two differ: a model has no machine-wide
  ## `ambient`, so each state has a line of its own, and `# inferred` marks the
  ## triggers that come from the transitions or from the machine-wide `ambient` and
  ## not from `setTriggers` or `setAmbient`. So compare a model with a model. Source
  ## locations and the part provenance of a composed product are left out.
  validateModel(m)
  for group in m.groups:
    result.add(
      "group " & group.name & " = " & texts.braced(m.states.names(group.states))
    )
  for (directive, clause) in constraintClauses(m.exclusives, m.exhaustives):
    result.add(directive & texts.braced(m.guards.names(clause)))
  for (a, b) in m.implications:
    result.add("implies " & m.guards[a] & ", " & m.guards[b])
  if m.startEffects.len > 0:
    result.add(startLine(m.states[m.initial], m.effects.names(m.startEffects)))
  elif full:
    result.add("initial " & m.states[m.initial])
  if full:
    result.add(modelContractLines(m))
  for state, list in m.transitions:
    for tr in list:
      result.add(m.arrowText(state, tr))
  for group in m.groups:
    let subject = "group " & group.name
    if group.entries.len > 0:
      result.add(effectLine(subject, "entry", m.effects.names(group.entries)))
    if group.exits.len > 0:
      result.add(effectLine(subject, "exit", m.effects.names(group.exits)))
  for state, effects in m.entries:
    if effects.len > 0:
      result.add(effectLine(m.states[state], "entry", m.effects.names(effects)))
  for state, effects in m.exits:
    if effects.len > 0:
      result.add(effectLine(m.states[state], "exit", m.effects.names(effects)))

func `$`*[S, T, G, E](m: FsmMachine[S, T, G, E]): string =
  ## The full `lines` of `m` as one text: its whole structure in canonical arrow
  ## notation. Round-trips via `addText` when the names of the enum values and of
  ## the groups are plain Nim identifiers (custom enum string values and keyword
  ## names cannot be re-parsed as bare identifiers).
  strutils.join(fsm_render.lines(m), "\n")

func lineDiff(before, after: openArray[string]): seq[string] =
  ## Longest-common-subsequence line diff prefixed with `"- "` and `"+ "`.
  let n = before.len
  let k = after.len
  var common = newSeq[seq[int]](n + 1)
  for i in 0 .. n:
    common[i] = newSeq[int](k + 1)
  for i in countdown(n - 1, 0):
    for j in countdown(k - 1, 0):
      common[i][j] =
        if before[i] == after[j]:
          common[i + 1][j + 1] + 1
        else:
          max(common[i + 1][j], common[i][j + 1])
  var i = 0
  var j = 0
  while i < n and j < k:
    if before[i] == after[j]:
      inc i
      inc j
    elif common[i + 1][j] >= common[i][j + 1]:
      result.add("- " & before[i])
      inc i
    else:
      result.add("+ " & after[j])
      inc j
  while i < n:
    result.add("- " & before[i])
    inc i
  while j < k:
    result.add("+ " & after[j])
    inc j

func diff*[S, T, G, E](
    before, after: FsmMachine[S, T, G, E], full = true
): seq[string] =
  ## Line diff between the `lines` of two machines, so an empty diff means the
  ## same structure. With `full = false` it leaves out the initial and final states
  ## and the trigger contracts.
  lineDiff(fsm_render.lines(before, full), fsm_render.lines(after, full))

func diff*(before, after: FsmModel, full = true): seq[string] =
  ## Line diff between the `lines` of two type-erased models.
  lineDiff(before.lines(full), after.lines(full))

func modelDrawn(
    m: FsmModel, state: int, tr: FsmModelTransition, showAmbient: bool
): FsmBits =
  ## The triggers of `tr` that a diagram draws.
  if showAmbient or state in m.final:
    # A final state accepts no event, so no trigger is ambient there. Its
    # `ambient` entry holds only what the machine declares on it.
    tr.triggers
  else:
    tr.triggers - (m.ambient[state] - m.stateTriggers[state])

func modelShown(m: FsmModel, showAmbient: bool): FsmBits =
  ## The states that a diagram draws: the initial one, both ends of a drawn
  ## transition, and each state that runs an entry or an exit effect.
  result.incl(m.initial)
  for state, list in m.transitions:
    for tr in list:
      if not modelDrawn(m, state, tr, showAmbient).isEmpty:
        result.incl(state)
        result.incl(tr.target)
    if m.entries[state].len > 0 or m.exits[state].len > 0:
      result.incl(state)
  for group in m.groups:
    if group.entries.len > 0 or group.exits.len > 0:
      result = result + group.states

# The compiler infers the effects of `toMermaid` and `toDot`, and they are a part
# of the public signatures. This forward declaration keeps them as they are.
func modelLabel(m: FsmModel, tr: FsmModelTransition, triggers: FsmBits): string

func effectLines(m: FsmModel, entries, exits: openArray[int]): seq[string] =
  ## The `entry / A, B` and `exit / C` lines of a state box or a group label.
  if entries.len > 0:
    result.add("entry / " & m.effects.names(entries).join(", "))
  if exits.len > 0:
    result.add("exit / " & m.effects.names(exits).join(", "))

func modelBoxLines(m: FsmModel, state: int, showAmbient: bool): seq[string] =
  result = effectLines(m, m.entries[state], m.exits[state])
  for tr in m.transitions[state]:
    if tr.internal:
      let triggers = modelDrawn(m, state, tr, showAmbient)
      if not triggers.isEmpty:
        result.add(modelLabel(m, tr, triggers))

func modelLabel(m: FsmModel, tr: FsmModelTransition, triggers: FsmBits): string =
  ## The label of the arrow of `tr` in a diagram, for the drawn `triggers`.
  result = m.triggers.names(triggers).join(", ")
  let terms = guardLabels(m.guards.names(tr.guards), m.guards.names(tr.negated))
  if terms.len > 0:
    result &= " [" & terms.join(", ") & "]"
  if tr.effects.len > 0:
    result &= " / " & m.effects.names(tr.effects).join(", ")

func modelStartLabel(m: FsmModel): string =
  if m.startEffects.len > 0:
    result = "/ " & m.effects.names(m.startEffects).join(", ")

func mermaidId(text: string): string =
  for c in text:
    result.add(if c.isAlphaNumeric: c else: '_')

const mermaidWords = [
  "state", "note", "class", "classdef", "style", "scale", "end", "direction",
  "click", "acctitle", "accdescr", "as", "fork", "join", "choice", "concurrency",
  "default", "href", "root", "statediagram",
]

func plainName(name: string): bool =
  name.len > 0 and name[0].isAlphaAscii and mermaidId(name) == name and
    name.toLowerAscii notin mermaidWords

func mermaidIds(names: openArray[string]): seq[string] =
  var taken: HashSet[string]
  for name in names:
    if plainName(name):
      taken.incl(name)
  for name in names:
    if plainName(name):
      result.add(name)
    else:
      let base = "s_" & mermaidId(name)
      var id = base
      var n = 1
      while id in taken:
        inc n
        id = base & "_" & $n
      taken.incl(id)
      result.add(id)

type GroupForest = object
  roots: seq[int]
  children: seq[seq[int]]
  childStates: seq[FsmBits]

func groupForest(m: FsmModel): GroupForest =
  ## Keep the input order among siblings. An invalid forest has no roots,
  ## so both renderers fall back to drawing the states without groups.
  for i in 0 ..< m.groups.len:
    if m.groups[i].states.isEmpty:
      return
  for i in 0 ..< m.groups.len:
    for j in (i + 1) ..< m.groups.len:
      let a = m.groups[i].states
      let b = m.groups[j].states
      let overlap = a * b
      if not overlap.isEmpty:
        if a == b or (not (a <= b) and not (b <= a)):
          return
  result.children.setLen(m.groups.len)
  result.childStates.setLen(m.groups.len)
  for i in 0 ..< m.groups.len:
    var bestParent = -1
    var bestCard = high(int)
    for j in 0 ..< m.groups.len:
      if i != j:
        let outer = m.groups[j].states
        if m.groups[i].states <= outer and outer.card < bestCard:
          bestParent = j
          bestCard = outer.card
    if bestParent < 0:
      result.roots.add(i)
    else:
      result.children[bestParent].add(i)
      result.childStates[bestParent] = result.childStates[bestParent] + m.groups[i].states

func mermaidEscaped(text: string): string =
  text.multiReplace(("\"", "#quot;"), ("\n", "<br>"), (":", "#58;"), (";", "#59;"))

func mermaidGroupIds(m: FsmModel, stateIds: openArray[string]): seq[string] =
  ## An id for each group that no state and no earlier group has.
  var taken: HashSet[string]
  for id in stateIds:
    taken.incl(id)
  for group in m.groups:
    let base =
      if plainName(group.name) and group.name notin taken:
        group.name
      else:
        "g_" & mermaidId(group.name)
    var id = base
    var suffix = 1
    while id in taken:
      inc suffix
      id = base & "_" & $suffix
    taken.incl(id)
    result.add(id)

func mermaidStateBox(m: FsmModel, state: int, id: string, showAmbient: bool): string =
  ## The declaration of a state that needs a label, because its box has lines
  ## or its id is not its name. `""` for each other state.
  let box = modelBoxLines(m, state, showAmbient)
  if box.len > 0 or not plainName(m.states[state]):
    let label = (@[m.states[state]] & box).join("<br>")
    result = "state \"" & mermaidEscaped(label) & "\" as " & id

func mermaidBody(m: FsmModel, showAmbient: bool): seq[string] =
  ## The lines of the diagram: the group boxes with their states, the states
  ## outside of a group that need a label, and the arrows.
  let shown = modelShown(m, showAmbient)
  let ids = mermaidIds(m.states)
  let forest = groupForest(m)
  var inGroup: FsmBits
  if forest.roots.len > 0:
    let groupIds = mermaidGroupIds(m, ids)

    proc emitGroup(idx: int, indent: string, output: var seq[string]) =
      let group = m.groups[idx]
      let members = group.states * shown
      if members.isEmpty:
        return
      inGroup = inGroup + members
      let label = (@[group.name] & effectLines(m, group.entries, group.exits)).join("<br>")
      if label == groupIds[idx]:
        output.add(indent & "state " & label & " {")
      else:
        output.add(
          indent & "state \"" & mermaidEscaped(label) & "\" as " & groupIds[idx] & " {"
        )
      for state in members - forest.childStates[idx]:
        let box = mermaidStateBox(m, state, ids[state], showAmbient)
        output.add(indent & "  " & (if box.len > 0: box else: ids[state]))
      for child in forest.children[idx]:
        emitGroup(child, indent & "  ", output)
      output.add(indent & "}")

    for idx in forest.roots:
      emitGroup(idx, "  ", result)
  for state in 0 ..< m.states.len:
    if state in inGroup or state notin shown:
      continue
    let box = mermaidStateBox(m, state, ids[state], showAmbient)
    if box.len > 0:
      result.add("  " & box)
  let start = modelStartLabel(m)
  result.add(
    "  [*] --> " & ids[m.initial] &
      (if start.len > 0: " : " & mermaidEscaped(start) else: "")
  )
  for state, list in m.transitions:
    for tr in list:
      let triggers = modelDrawn(m, state, tr, showAmbient)
      if not triggers.isEmpty and not tr.internal:
        result.add(
          "  " & ids[state] & " --> " & ids[tr.target] & " : " &
            mermaidEscaped(modelLabel(m, tr, triggers))
        )
  for state in 0 ..< m.states.len:
    if state in m.final and state in shown:
      result.add("  " & ids[state] & " --> [*]")

func toMermaid*(m: FsmModel, showAmbient = true): string =
  ## Renders `m` as a Mermaid `stateDiagram-v2`.
  validateModel(m)
  (@["stateDiagram-v2"] & mermaidBody(m, showAmbient)).join("\n")

func toMermaid*[S, T, G, E](m: FsmMachine[S, T, G, E], showAmbient = true): string =
  ## Renders `m` as a Mermaid `stateDiagram-v2`.
  fsm_render.toMermaid(toModel(m), showAmbient)

func toDot*(m: FsmModel, name = "machine", showAmbient = true): string =
  ## Renders `m` as a Graphviz DOT `digraph`.
  validateModel(m)
  let start = modelStartLabel(m)
  let startLabel =
    if start.len > 0:
      " [label=" & dotQuoted(start) & "]"
    else:
      ""
  var lines = @[
    "digraph " & dotQuoted(name) & " {",
    "  rankdir=LR;",
    "  node [shape=box, style=rounded];",
    "  \"__initial\" [shape=point];",
    "  \"__initial\" -> " & dotQuoted(m.states[m.initial]) & startLabel & ";",
  ]
  let shown = modelShown(m, showAmbient)
  let forest = groupForest(m)
  var inGroup: FsmBits
  func stateDecl(state: int, indent: string): string =
    var attrs =
      "label=" &
      dotQuoted((@[m.states[state]] & modelBoxLines(m, state, showAmbient)).join("\n"))
    if state in m.final:
      attrs &= ", peripheries=2"
    indent & dotQuoted(m.states[state]) & " [" & attrs & "];"

  if forest.roots.len > 0:
    proc emitDotGroup(idx: int, indent: string, output: var seq[string]) =
      let group = m.groups[idx]
      let members = group.states * shown
      if members.isEmpty:
        return
      inGroup = inGroup + members
      let label = (@[group.name] & effectLines(m, group.entries, group.exits)).join("\n")
      output.add(indent & "subgraph " & dotQuoted("cluster_" & group.name) & " {")
      output.add(indent & "  style=dashed;")
      output.add(indent & "  label=" & dotQuoted(label) & ";")
      for state in members - forest.childStates[idx]:
        output.add(stateDecl(state, indent & "  "))
      for child in forest.children[idx]:
        emitDotGroup(child, indent & "  ", output)
      output.add(indent & "}")

    for idx in forest.roots:
      emitDotGroup(idx, "  ", lines)
  for state in shown:
    if state notin inGroup:
      lines.add(stateDecl(state, "  "))
  for state, list in m.transitions:
    for tr in list:
      let triggers = modelDrawn(m, state, tr, showAmbient)
      if not triggers.isEmpty and not tr.internal:
        lines.add(
          "  " & dotQuoted(m.states[state]) & " -> " & dotQuoted(m.states[tr.target]) &
            " [label=" & dotQuoted(modelLabel(m, tr, triggers)) & "];"
        )
  lines.add("}")
  lines.join("\n")

func toDot*[S, T, G, E](
    m: FsmMachine[S, T, G, E], name = "machine", showAmbient = true
): string =
  ## Renders `m` as a Graphviz DOT `digraph`.
  fsm_render.toDot(toModel(m), name, showAmbient)
