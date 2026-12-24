## Printing, diffing, and diagram generation (Mermaid and Graphviz DOT).
##
## * `$` renders a transition or machine in round-trippable arrow notation
##   (which `addText` can parse back into a machine).
## * `lines` gives the canonical lines of a machine or of a model. With
##   `full = false` they leave out `final`, trigger contracts, and an `initial`
##   with no start effects.
## * `diff` computes an LCS line diff between two machines or two models.
## * `toMermaid` generates a `stateDiagram-v2` diagram (with composite boxes
##   for groups).
## * `toDot` generates a Graphviz `digraph` (with cluster subgraphs for
##   groups).

{.push raises: [].}

import std/[sets, strutils]
import ./[fsm_core, fsm_erasure]
import ./private/[modelops, subsets, texts]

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
    texts.nameOf(arrow.source) & " -- " & labelText(arrow)
  else:
    texts.nameOf(arrow.source) & " -- " & labelText(arrow) & " --> " &
      texts.nameOf(arrow.target)

func `$`*[S, T, G, E](fired: FsmFiredTransition[S, T, G, E]): string =
  ## Formats the fired transition, prefixed with `unhandled ` when `not handled`.
  if fsm_core.handled(fired):
    fsm_render.`$`(fired.transition)
  else:
    "unhandled " & texts.nameOf(fired.transition.source) & " -- " &
      texts.nameOf(fired.trigger)

func effectLine(subject, boundary: string, effects: openArray[string]): string =
  ## Entry or exit effects of a state or of a group: `Idle.entry / {Setup}` or
  ## `group busy.entry / {Setup}`.
  subject & "." & boundary & " / " & braced(effects)

func constraintClauses[SetT](
    exclusives, exhaustives: openArray[SetT]
): seq[tuple[directive: string, clause: SetT]] =
  ## The clauses of guards with their directives. An `exclusive` clause that is
  ## `exhaustive` too gives one `oneOf`.
  var matched = system.newSeq[bool](system.len(exhaustives))
  for clause in system.items(exclusives):
    var directive = "exclusive "
    for j, exhaustive in system.pairs(exhaustives):
      let same =
        when SetT is set:
          setEqual(exhaustive, clause)
        else:
          exhaustive == clause
      if not matched[j] and same:
        matched[j] = true
        directive = "oneOf "
        break
    system.add(result, (directive, clause))
  for j, clause in system.pairs(exhaustives):
    if not matched[j]:
      system.add(result, ("exhaustive ", clause))

func contractLines[S, T, G, E](m: FsmMachine[S, T, G, E]): seq[string] =
  ## The final states, the ambient triggers, and each explicit declaration of
  ## `setTriggers` and `setAmbient`, in the order of the states.
  if not setEmpty(m.final):
    system.add(result, "final " & texts.bracedSet(m.final))
  if not setEmpty(m.ambient):
    system.add(result, "ambient " & texts.bracedSet(m.ambient))
  for state in enumValues(S):
    if fsm_core.isDeclared(m, state):
      system.add(
        result,
        "triggers " & texts.nameOf(state) & ", " &
          texts.bracedSet(fsm_core.triggers(m, state)),
      )
  for state in enumValues(S):
    if fsm_core.isAmbientDeclared(m, state):
      system.add(
        result,
        "ambient " & texts.nameOf(state) & ", " &
          texts.bracedSet(fsm_core.declaredAmbient(m, state)),
      )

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
  ## `initial` with no start effects. For a machine with no finding of `verify`, what
  ## is left is what a step does. In another machine, a row out of a final state, or a
  ## row on a trigger that its state does not accept, is in the lines but never fires.
  for group in system.items(fsm_core.groups(m)):
    system.add(result, "group " & group.name & " = " & texts.bracedSet(group.states))
  when G isnot FsmNoGuard:
    for (directive, clause) in system.items(
      fsm_render.constraintClauses(m.exclusives, m.exhaustives)
    ):
      system.add(result, directive & texts.bracedSet(clause))
    for (a, b) in system.items(m.implications):
      system.add(result, "implies " & texts.nameOf(a) & ", " & texts.nameOf(b))
  if not setEmpty(m.startEffects):
    system.add(
      result, texts.startLine(texts.nameOf(m.initial), texts.setNames(m.startEffects))
    )
  elif full:
    system.add(result, "initial " & texts.nameOf(m.initial))
  if full:
    system.add(result, fsm_render.contractLines(m))
  for arrow in fsm_core.transitions(m):
    system.add(result, fsm_render.`$`(arrow))
  for group in system.items(fsm_core.groups(m)):
    let subject = "group " & group.name
    if not setEmpty(group.entries):
      system.add(
        result, fsm_render.effectLine(subject, "entry", texts.setNames(group.entries))
      )
    if not setEmpty(group.exits):
      system.add(
        result, fsm_render.effectLine(subject, "exit", texts.setNames(group.exits))
      )
  for state in enumValues(S):
    let entries = fsm_core.entryEffects(m, state)
    if not setEmpty(entries):
      system.add(
        result,
        fsm_render.effectLine(texts.nameOf(state), "entry", texts.setNames(entries)),
      )
  for state in enumValues(S):
    let exits = fsm_core.exitEffects(m, state)
    if not setEmpty(exits):
      system.add(
        result,
        fsm_render.effectLine(texts.nameOf(state), "exit", texts.setNames(exits)),
      )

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
  ## locations and the `laterGuards` of a composed product are left out.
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

const maxDiffCells = 1 shl 30
  ## The largest table of `lineDiff`, in pairs of lines: 128 MiB at 1 bit for each.

func lineDiff(before, after: openArray[string]): seq[string] =
  ## Longest-common-subsequence line diff prefixed with `"- "` and `"+ "`.
  ## Skips equal prefix lines and packs tie-break choices at 1 bit per cell
  ## over a 2-row DP table (`P03-09`). Above `maxDiffCells` it skips equal suffix
  ## lines too. If the rest is still too large, it gives the lines of `before` as
  ## removed and then the lines of `after` as added.
  var first = 0
  let prefixMax = min(before.len, after.len)
  while first < prefixMax and before[first] == after[first]:
    inc first
  var n = before.len - first
  var k = after.len - first
  if n > 0 and k > maxDiffCells div n:
    while n > 0 and k > 0 and before[first + n - 1] == after[first + k - 1]:
      dec n
      dec k
  if n == 0 or k == 0 or k > maxDiffCells div n:
    for i in first ..< first + n:
      result.add("- " & before[i])
    for j in first ..< first + k:
      result.add("+ " & after[j])
    return
  var dropFirst = newSeq[uint64]((n * k + 63) div 64)
  var below = newSeq[int](k + 1)
  var row = newSeq[int](k + 1)
  for i in countdown(n - 1, 0):
    row[k] = 0
    for j in countdown(k - 1, 0):
      if before[first + i] == after[first + j]:
        row[j] = below[j + 1] + 1
      else:
        let takeBefore = below[j]
        let takeAfter = row[j + 1]
        if takeBefore >= takeAfter:
          row[j] = takeBefore
          let cell = i * k + j
          dropFirst[cell shr 6] = dropFirst[cell shr 6] or (1'u64 shl (cell and 63))
        else:
          row[j] = takeAfter
    swap(below, row)
  var i = 0
  var j = 0
  while i < n and j < k:
    if before[first + i] == after[first + j]:
      inc i
      inc j
    else:
      let cell = i * k + j
      if (dropFirst[cell shr 6] and (1'u64 shl (cell and 63))) != 0'u64:
        result.add("- " & before[first + i])
        inc i
      else:
        result.add("+ " & after[j + first])
        inc j
  while i < n:
    result.add("- " & before[first + i])
    inc i
  while j < k:
    result.add("+ " & after[first + j])
    inc j

func diff*[S, T, G, E](
    before, after: FsmMachine[S, T, G, E], full = true
): seq[string] =
  ## Line diff between the `lines` of two machines, so an empty diff means the
  ## same structure. With `full = false` it leaves out `final`, trigger contracts,
  ## and an `initial` with no start effects.
  lineDiff(fsm_render.lines(before, full), fsm_render.lines(after, full))

func diff*(before, after: FsmModel, full = true): seq[string] =
  ## Line diff between the `lines` of two type-erased models. Uses an exact
  ## longest-common-subsequence table up to `2^30` remaining line pairs (128 MiB
  ## at 1 bit per cell); above that bound it trims equal suffix lines and, if the
  ## middle still exceeds the bound, lists removed lines followed by added lines.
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
  "default", "href", "root", "root_start", "root_end", "statediagram",
]

func plainName(name: string): bool =
  name.len > 0 and name[0].isAlphaAscii and mermaidId(name) == name and
    name.toLowerAscii notin mermaidWords

func plainState(name: string): bool =
  ## True when the name of a state can be its id, which can be the end of a line.
  plainName(name) and not name.toLowerAscii.endsWith(directionWord)

func mermaidIds(names: openArray[string]): seq[string] =
  var taken: HashSet[string]
  for name in names:
    if plainState(name):
      taken.incl(name)
  var drawn: HashSet[string]
  for name in names:
    # Two values of an enum can have one string. The first state keeps the name
    # as its id, and each later one gets an id of its own.
    if plainState(name) and not drawn.containsOrIncl(name):
      result.add(name)
    else:
      var base = "s_" & mermaidId(name)
      if base.toLowerAscii.endsWith(directionWord):
        base &= "_"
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
  ## `text` as a label of a state diagram. Mermaid reads a label as HTML, so `&` and
  ## `<` of a name are entities. A new line gives the only `<br>`.
  ##
  ## The last letter of `direction` is an entity where the word can begin a statement
  ## of Mermaid (see `directionWord`).
  escapeMermaidDirection(
    text.multiReplace(
      ("&", "#amp;"), ("<", "#lt;"), ("\"", "#quot;"), ("\r\n", "<br>"),
      ("\r", "<br>"), ("\n", "<br>"), (":", "#58;"), (";", "#59;"),
    ),
    stateDiagram = true,
  )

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
  if box.len > 0 or id != m.states[state]:
    let label = (@[m.states[state]] & box).join("\n")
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
      let label = (@[group.name] & effectLines(m, group.entries, group.exits)).join("\n")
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
  fsm_render.toMermaid(fsm_erasure.toModel(m), showAmbient)

func dotClusterIds(m: FsmModel): seq[string] =
  ## Unique DOT `cluster_*` subgraph ids for each group, deduplicating groups
  ## with equal names via `_2`, `_3`, ... suffixes.
  var known: HashSet[string]
  for group in m.groups:
    known.incl("cluster_" & group.name)
  var drawn: HashSet[string]
  for group in m.groups:
    let base = "cluster_" & group.name
    var id = base
    var n = 1
    while id in drawn or (n > 1 and id in known):
      inc n
      id = base & "_" & $n
    drawn.incl(id)
    result.add(id)

func dotIds(names: openArray[string]): seq[string] =
  ## The node id of each state. It is the name, or the name with a number when
  ## an earlier state has that name (or collides with the `__initial` point).
  var known = toHashSet(names)
  known.incl("__initial")
  var drawn: HashSet[string]
  for name in names:
    var id = name
    var n = 1
    while id in drawn or (n > 1 and id in known) or id == "__initial":
      inc n
      id = name & "_" & $n
    drawn.incl(id)
    result.add(id)

func toDot*(m: FsmModel, name = "machine", showAmbient = true): string =
  ## Renders `m` as a Graphviz DOT `digraph`.
  validateModel(m)
  let ids = dotIds(m.states)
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
    "  \"__initial\" -> " & dotQuoted(ids[m.initial]) & startLabel & ";",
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
    indent & dotQuoted(ids[state]) & " [" & attrs & "];"

  if forest.roots.len > 0:
    let clusterIds = dotClusterIds(m)

    proc emitDotGroup(idx: int, indent: string, output: var seq[string]) =
      let group = m.groups[idx]
      let members = group.states * shown
      if members.isEmpty:
        return
      inGroup = inGroup + members
      let label = (@[group.name] & effectLines(m, group.entries, group.exits)).join("\n")
      output.add(indent & "subgraph " & dotQuoted(clusterIds[idx]) & " {")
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
          "  " & dotQuoted(ids[state]) & " -> " & dotQuoted(ids[tr.target]) &
            " [label=" & dotQuoted(modelLabel(m, tr, triggers)) & "];"
        )
  lines.add("}")
  lines.join("\n")

func toDot*[S, T, G, E](
    m: FsmMachine[S, T, G, E], name = "machine", showAmbient = true
): string =
  ## Renders `m` as a Graphviz DOT `digraph`.
  fsm_render.toDot(fsm_erasure.toModel(m), name, showAmbient)
