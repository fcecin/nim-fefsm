## Printing, diffing, and diagram generation (Mermaid and Graphviz DOT).
##
## * `$` renders a transition or machine in round-trippable arrow notation
##   (which `addText` can parse back into a machine).
## * `diff` computes an LCS line diff between two machines.
## * `toMermaid` generates a `stateDiagram-v2` diagram (with composite boxes
##   for regions).
## * `toDot` generates a Graphviz `digraph` (with cluster subgraphs for
##   regions).

{.push raises: [].}

import std/[sets, strutils]
import ./[fsm_core, fsm_erasure]
import ./private/texts

func names[T](values: set[T]): seq[string] =
  for value in values:
    result.add($value)

func braced[T](values: set[T]): string =
  "{" & names(values).join(", ") & "}"

func labelText[S, T, G, E](arrow: FsmTransition[S, T, G, E]): string =
  arrowLabel(
    names(arrow.triggers),
    names(arrow.guards),
    names(arrow.negated),
    names(arrow.effects),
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
    $fired.transition
  else:
    "unhandled " & $fired.transition

func lines*[S, T, G, E](m: FsmMachine[S, T, G, E]): seq[string] =
  ## Canonical line representation of `m` in arrow syntax: regions, guard
  ## constraints, start effects, transitions (grouped by source state), region
  ## effects, and state effects. Explicit `setTriggers`/`setAmbient` overrides
  ## are inspected via `triggers`, `ambientOf`, or `toModel`.
  for region in m.regions:
    result.add("region " & region.name & " = " & braced(region.states))
  when G isnot FsmNoGuard:
    var matchedExhaustive = newSeq[bool](m.exhaustives.len)
    for group in m.exclusives:
      var foundExhaustive = -1
      for j, ex in m.exhaustives:
        if not matchedExhaustive[j] and ex == group:
          foundExhaustive = j
          break
      if foundExhaustive >= 0:
        matchedExhaustive[foundExhaustive] = true
        result.add("oneOf " & braced(group))
      else:
        result.add("exclusive " & braced(group))
    for j, group in m.exhaustives:
      if not matchedExhaustive[j]:
        result.add("exhaustive " & braced(group))
    for (a, b) in m.implications:
      result.add("implies " & $a & ", " & $b)
  if m.startEffects != {}:
    result.add(startLine($m.initial, names(m.startEffects)))
  for arrow in m.transitions:
    result.add($arrow)
  for region in m.regions:
    if region.entries != {}:
      result.add(region.name & ".entry / " & braced(region.entries))
    if region.exits != {}:
      result.add(region.name & ".exit / " & braced(region.exits))
  for state in S:
    if m.entryEffects(state) != {}:
      result.add($state & ".entry / " & braced(m.entryEffects(state)))
  for state in S:
    if m.exitEffects(state) != {}:
      result.add($state & ".exit / " & braced(m.exitEffects(state)))

func `$`*[S, T, G, E](m: FsmMachine[S, T, G, E]): string =
  ## Renders `m`'s regions, guard constraints, start effects, transitions, and
  ## entry/exit effects in canonical arrow notation. Round-trips via `addText`
  ## into a machine initialized with the same `initial`, `final`, `ambient`,
  ## and explicit `triggers` contracts when enum/region names are plain distinct
  ## Nim identifiers (custom enum string values and keyword names cannot be
  ## re-parsed as bare identifiers).
  m.lines.join("\n")

func diff*(before, after: openArray[string]): seq[string] =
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

func diff*[S, T, G, E](before, after: FsmMachine[S, T, G, E]): seq[string] =
  ## Line diff between `before.lines` and `after.lines` (compares regions,
  ## constraints, start effects, transitions, and entry/exit effects).
  diff(before.lines, after.lines)

func modelDrawn(
    m: FsmModel, state: int, tr: FsmModelTransition, showAmbient: bool
): FsmBits =
  if showAmbient:
    tr.triggers
  else:
    tr.triggers - (m.ambient[state] - m.stateTriggers[state])

func modelShown(m: FsmModel, showAmbient: bool): FsmBits =
  result.incl(m.initial)
  for state, list in m.transitions:
    for tr in list:
      if not modelDrawn(m, state, tr, showAmbient).isEmpty:
        result.incl(state)
        result.incl(tr.target)
    if m.entries[state].len > 0 or m.exits[state].len > 0:
      result.incl(state)
  for region in m.regions:
    if region.entries.len > 0 or region.exits.len > 0:
      result = result + region.states

func modelLabel(m: FsmModel, tr: FsmModelTransition, triggers: FsmBits): string

func modelBoxLines(m: FsmModel, state: int, showAmbient: bool): seq[string] =
  var list: seq[string]
  for effect in m.entries[state]:
    list.add(m.effects[effect])
  if list.len > 0:
    result.add("entry / " & list.join(", "))
  list.setLen(0)
  for effect in m.exits[state]:
    list.add(m.effects[effect])
  if list.len > 0:
    result.add("exit / " & list.join(", "))
  for tr in m.transitions[state]:
    if tr.internal:
      let triggers = modelDrawn(m, state, tr, showAmbient)
      if not triggers.isEmpty:
        result.add(modelLabel(m, tr, triggers))

func regionEffectLines(m: FsmModel, region: FsmModelRegion): seq[string] =
  var list: seq[string]
  for effect in region.entries:
    list.add(m.effects[effect])
  if list.len > 0:
    result.add("entry / " & list.join(", "))
  list.setLen(0)
  for effect in region.exits:
    list.add(m.effects[effect])
  if list.len > 0:
    result.add("exit / " & list.join(", "))

func modelLabel(m: FsmModel, tr: FsmModelTransition, triggers: FsmBits): string =
  var list: seq[string]
  for trigger in triggers:
    list.add(m.triggers[trigger])
  result = list.join(", ")
  var pos, neg: seq[string]
  for guard in tr.guards:
    pos.add(m.guards[guard])
  for guard in tr.negated:
    neg.add(m.guards[guard])
  let gterms = guardLabels(pos, neg)
  if gterms.len > 0:
    result &= " [" & gterms.join(", ") & "]"
  if tr.effects.len > 0:
    list.setLen(0)
    for effect in tr.effects:
      list.add(m.effects[effect])
    result &= " / " & list.join(", ")

func modelStartLabel(m: FsmModel): string =
  var list: seq[string]
  for effect in m.startEffects:
    list.add(m.effects[effect])
  if list.len > 0:
    result = "/ " & list.join(", ")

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

func regionForest(m: FsmModel): tuple[ok: bool, parents: seq[int]] =
  ## Validates that `m.regions` forms a laminar containment forest (pairwise
  ## disjoint or strictly nested) and returns each region's immediate enclosing
  ## parent index (`-1` for top-level regions).
  result.parents = newSeq[int](m.regions.len)
  for i in 0 ..< m.regions.len:
    if m.regions[i].states.isEmpty:
      return (false, @[])
    result.parents[i] = -1
  for i in 0 ..< m.regions.len:
    for j in (i + 1) ..< m.regions.len:
      let a = m.regions[i].states
      let b = m.regions[j].states
      let overlap = a * b
      if not overlap.isEmpty:
        if a == b or (not (a <= b) and not (b <= a)):
          return (false, @[])
  for i in 0 ..< m.regions.len:
    var bestParent = -1
    var bestCard = high(int)
    let ri = m.regions[i].states
    for j in 0 ..< m.regions.len:
      if i != j:
        let rj = m.regions[j].states
        if ri <= rj and rj.card < bestCard:
          bestParent = j
          bestCard = rj.card
    result.parents[i] = bestParent
  result.ok = true

func mermaidEscaped(text: string): string =
  text.multiReplace(("\"", "#quot;"), ("\n", "<br>"), (":", "#58;"), (";", "#59;"))

func mermaidBody(m: FsmModel, showAmbient: bool): seq[string] =
  let shown = modelShown(m, showAmbient)
  let ids = mermaidIds(m.states)
  let forest = regionForest(m)
  let drawRegions = m.regions.len > 0 and forest.ok
  var inRegion: FsmBits
  if drawRegions:
    var takenIds: HashSet[string]
    for id in ids:
      takenIds.incl(id)
    var rIds = newSeq[string](m.regions.len)
    for idx, region in m.regions:
      let baseId =
        if plainName(region.name) and region.name notin takenIds:
          region.name
        else:
          "r_" & mermaidId(region.name)
      var rId = baseId
      var suffix = 1
      while rId in takenIds:
        inc suffix
        rId = baseId & "_" & $suffix
      takenIds.incl(rId)
      rIds[idx] = rId

    proc emitRegion(idx: int, indent: string, output: var seq[string]) =
      let region = m.regions[idx]
      let members = region.states * shown
      if members.isEmpty:
        return
      inRegion = inRegion + members
      let rId = rIds[idx]
      let rEffects = regionEffectLines(m, region)
      let rLabel =
        if rEffects.len > 0:
          (@[region.name] & rEffects).join("<br>")
        else:
          region.name
      if rLabel == rId:
        output.add(indent & "state " & rId & " {")
      else:
        output.add(indent & "state \"" & mermaidEscaped(rLabel) & "\" as " & rId & " {")
      var coveredByChild: FsmBits
      for child in 0 ..< m.regions.len:
        if forest.parents[child] == idx:
          coveredByChild = coveredByChild + m.regions[child].states
      for state in members - coveredByChild:
        let box = modelBoxLines(m, state, showAmbient)
        let labelled = not plainName(m.states[state])
        if box.len > 0 or labelled:
          let label = (@[m.states[state]] & box).join("<br>")
          output.add(indent & "  state \"" & mermaidEscaped(label) & "\" as " & ids[state])
        else:
          output.add(indent & "  " & ids[state])
      for child in 0 ..< m.regions.len:
        if forest.parents[child] == idx:
          emitRegion(child, indent & "  ", output)
      output.add(indent & "}")

    for idx in 0 ..< m.regions.len:
      if forest.parents[idx] == -1:
        emitRegion(idx, "  ", result)
  for state in 0 ..< m.states.len:
    if state in inRegion or state notin shown:
      continue
    let box = modelBoxLines(m, state, showAmbient)
    let labelled = not plainName(m.states[state])
    if box.len > 0 or labelled:
      let label = (@[m.states[state]] & box).join("<br>")
      result.add("  state \"" & mermaidEscaped(label) & "\" as " & ids[state])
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
  toMermaid(toModel(m), showAmbient)

func escaped(text: string): string =
  text.multiReplace(("\\", "\\\\"), ("\"", "\\\""), ("\n", "\\n"))

func quoted(text: string): string =
  "\"" & escaped(text) & "\""

func toDot*(m: FsmModel, name = "machine", showAmbient = true): string =
  ## Renders `m` as a Graphviz DOT `digraph`.
  validateModel(m)
  let start = modelStartLabel(m)
  let startLabel =
    if start.len > 0:
      " [label=" & quoted(start) & "]"
    else:
      ""
  var lines = @[
    "digraph " & quoted(name) & " {",
    "  rankdir=LR;",
    "  node [shape=box, style=rounded];",
    "  \"__initial\" [shape=point];",
    "  \"__initial\" -> " & quoted(m.states[m.initial]) & startLabel & ";",
  ]
  let shown = modelShown(m, showAmbient)
  let forest = regionForest(m)
  let drawRegions = m.regions.len > 0 and forest.ok
  var inRegion: FsmBits
  func stateDecl(state: int, indent: string): string =
    var attrs =
      "label=" &
      quoted((@[m.states[state]] & modelBoxLines(m, state, showAmbient)).join("\n"))
    if state in m.final:
      attrs &= ", peripheries=2"
    indent & quoted(m.states[state]) & " [" & attrs & "];"

  if drawRegions:
    proc emitDotRegion(idx: int, indent: string, output: var seq[string]) =
      let region = m.regions[idx]
      let members = region.states * shown
      if members.isEmpty:
        return
      inRegion = inRegion + members
      let rLabel = (@[region.name] & regionEffectLines(m, region)).join("\n")
      output.add(indent & "subgraph " & quoted("cluster_" & region.name) & " {")
      output.add(indent & "  style=dashed;")
      output.add(indent & "  label=" & quoted(rLabel) & ";")
      var coveredByChild: FsmBits
      for child in 0 ..< m.regions.len:
        if forest.parents[child] == idx:
          coveredByChild = coveredByChild + m.regions[child].states
      for state in members - coveredByChild:
        output.add(stateDecl(state, indent & "  "))
      for child in 0 ..< m.regions.len:
        if forest.parents[child] == idx:
          emitDotRegion(child, indent & "  ", output)
      output.add(indent & "}")

    for idx in 0 ..< m.regions.len:
      if forest.parents[idx] == -1:
        emitDotRegion(idx, "  ", lines)
  for state in shown:
    if state notin inRegion:
      lines.add(stateDecl(state, "  "))
  for state, list in m.transitions:
    for tr in list:
      let triggers = modelDrawn(m, state, tr, showAmbient)
      if not triggers.isEmpty and not tr.internal:
        lines.add(
          "  " & quoted(m.states[state]) & " -> " & quoted(m.states[tr.target]) &
            " [label=" & quoted(modelLabel(m, tr, triggers)) & "];"
        )
  lines.add("}")
  lines.join("\n")

func toDot*[S, T, G, E](
    m: FsmMachine[S, T, G, E], name = "machine", showAmbient = true
): string =
  ## Renders `m` as a Graphviz DOT `digraph`.
  toDot(toModel(m), name, showAmbient)
