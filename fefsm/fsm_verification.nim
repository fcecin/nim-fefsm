## Static verification of a `FsmMachine` without a context.
##
## `verify` checks all structural invariants (at compile time via `verified` or
## at runtime):
##
## * `Unhandled` — a reachable non-final state accepts a trigger that fires no
##   transition under some valid guard assignment.
## * `Impossible` — a transition's guard conjunction can never be satisfied
##   (e.g., `[A, !A]` or violating `exclusive`/`implies` constraints).
## * `Shadowed` — a transition can never fire on one or more of its triggers
##   because earlier transitions already cover every valid guard assignment
##   where it would match (including multi-transition coverage such as `[A]`
##   followed by `[!A]`).
## * `Empty` — a transition has an empty trigger set.
## * `Undeclared` — a transition fires on a trigger not accepted by its source.
## * `Unreachable` — a state referenced by the machine cannot be reached from
##   `initial`.
## * `FinalExit` — a final state has an outgoing transition.
## * `FinalTriggers` — a final state has declared triggers.
## * `Trap` — in a machine with final states, a reachable non-final state has
##   no path to any final state using only local (non-ambient) triggers.
## * `DeadEnd` — in a machine without final states, a reachable state has no
##   transition on its local triggers.

{.push raises: [].}

import std/[bitops, macros, strutils]
import ./[fsm_core, fsm_erasure, fsm_render]
import ./private/[subsets, texts]

type
  FsmFindingKind* {.pure.} = enum
    ## Structural defect class reported by `verify`.
    Unhandled
    Impossible
    Shadowed
    Empty
    Undeclared
    Unreachable
    FinalExit
    FinalTriggers
    Trap
    DeadEnd

  FsmPathHop*[S, T, G, E] = object
    ## One step along a shortest witness path produced by `path` or `verify`.
    transition*: FsmTransition[S, T, G, E]
    rank*: int
    trigger*: T
    facts*: set[G]

  FsmFinding*[S, T, G, E] = object
    ## Concrete structural defect found by `verify(m: FsmMachine)` with source
    ## location and shortest reproducing path.
    kind*: FsmFindingKind
    state*: S
    triggers*: set[T]
    facts*: set[G] ## For `Unhandled`, a valid fact assignment with no matching transition.
    rank*: int
    transition*: FsmTransition[S, T, G, E]
    origin*: FsmCodeOrigin
    earlier*: FsmCodeOrigin ## For `Shadowed`, the origin of a covering earlier transition (if single).
    origins*: seq[FsmCodeOrigin] ## For `Unreachable`, origins of transitions out of `state`.
    path*: seq[FsmPathHop[S, T, G, E]]

  FsmModelPathHop* = object
    ## Type-erased witness hop inside `FsmModelFinding.path`.
    source*, target*, rank*, trigger*: int
    facts*: FsmBits

  FsmModelFinding* = object
    ## Type-erased finding produced by `verify(m: FsmModel)` (works on any
    ## `FsmModel` or `toModel(product)`).
    kind*: FsmFindingKind
    state*: int
    triggers*: FsmBits
    facts*: FsmBits
    rank*: int
    origin*: FsmCodeOrigin
    earlier*: FsmCodeOrigin
    origins*: seq[FsmCodeOrigin]
    path*: seq[FsmModelPathHop]
    text*: string

func guardLimitText[S, T](source: S, trigger: T, count: int): string =
  "state " & $source & " has " & $count & " distinct guards on trigger " & $trigger &
    " (verification limit is " & $FsmMaxCandidateGuards & ")"

iterator outcomes*[S, T, G, E](
    m: FsmMachine[S, T, G, E], source: S, trigger: T
): tuple[facts: set[G], rank: int] =
  ## Yields `(facts, rank)` for every satisfiable subset of candidate guards on
  ## `(source, trigger)`, filtering out assignments forbidden by guard constraints.
  ## `rank == -1` indicates no transition fires.
  let guards = m.guardsOf(source, trigger)
  if guards.card > FsmMaxCandidateGuards:
    raiseAssert guardLimitText(source, trigger, guards.card)
  for facts in subsets(guards, FsmMaxCandidateGuards):
    if m.isValidFacts(guards, facts):
      yield (facts, m.select(source, trigger, facts))

func targets*[S, T, G, E](m: FsmMachine[S, T, G, E], source: S, trigger: T): set[S] =
  ## Target states reachable from `source` on `trigger` under valid guard assignments.
  for (_, rank) in m.outcomes(source, trigger):
    if rank >= 0:
      result.incl(m.transitions(source)[rank].target)

func fixedTarget*[S, T, G, E](
    m: FsmMachine[S, T, G, E], source: S, trigger: T
): Option[S] =
  ## Returns the unique target state for `(source, trigger)` if every valid
  ## guard assignment fires a transition to that same target; otherwise `none`.
  var found = none(S)
  for (_, rank) in m.outcomes(source, trigger):
    if rank < 0:
      return none(S)
    let target = m.transitions(source)[rank].target
    if found.isSome() and found.get() != target:
      return none(S)
    found = some(target)
  found

type Reach[S, T, G, E] = object
  seen: bool
  parent: S
  hop: FsmPathHop[S, T, G, E]

func search[S, T, G, E](
    m: FsmMachine[S, T, G, E], start: S, includeAmbient: bool
): array[S, Reach[S, T, G, E]] =
  var visits: array[S, Reach[S, T, G, E]]
  visits[start].seen = true
  var queue = @[start]
  var head = 0
  while head < queue.len:
    let state = queue[head]
    inc head
    if m.isFinal(state):
      continue
    let trigSet =
      if includeAmbient:
        m.accepts(state)
      else:
        m.triggers(state)
    for trigger in trigSet:
      var freshTargets: set[S]
      for (facts, rank) in m.outcomes(state, trigger):
        if rank < 0:
          continue
        let arrow = m.transitions(state)[rank]
        if not visits[arrow.target].seen:
          visits[arrow.target] = Reach[S, T, G, E](
            seen: true,
            parent: state,
            hop: FsmPathHop[S, T, G, E](
              transition: arrow, rank: rank, trigger: trigger, facts: facts
            ),
          )
          freshTargets.incl(arrow.target)
          queue.add(arrow.target)
        elif arrow.target in freshTargets and
            card(facts) < card(visits[arrow.target].hop.facts):
          visits[arrow.target].hop = FsmPathHop[S, T, G, E](
            transition: arrow, rank: rank, trigger: trigger, facts: facts
          )
  visits

func reachable*[S, T, G, E](
    m: FsmMachine[S, T, G, E], start: S, includeAmbient = true
): set[S] =
  ## All states reachable from `start`.
  let visits = m.search(start, includeAmbient)
  for state in S:
    if visits[state].seen:
      result.incl(state)

func reachable*[S, T, G, E](m: FsmMachine[S, T, G, E]): set[S] =
  ## All states reachable from `m.initial`.
  m.reachable(m.initial)

func pathTo[S, T, G, E](
    visits: array[S, Reach[S, T, G, E]], start, state: S
): seq[FsmPathHop[S, T, G, E]] =
  var at = state
  while at != start and visits[at].seen:
    result.add(visits[at].hop)
    at = visits[at].parent
  for i in 0 ..< result.len div 2:
    swap(result[i], result[result.high - i])

func path*[S, T, G, E](
    m: FsmMachine[S, T, G, E], start, target: S
): Option[seq[FsmPathHop[S, T, G, E]]] =
  ## Shortest path from `start` to `target`, or `none` if unreachable.
  let visits = m.search(start, includeAmbient = true)
  if not visits[target].seen:
    return none(seq[FsmPathHop[S, T, G, E]])
  some(visits.pathTo(start, target))

func path*[S, T, G, E](
    m: FsmMachine[S, T, G, E], target: S
): Option[seq[FsmPathHop[S, T, G, E]]] =
  ## Shortest path from `m.initial` to `target`.
  m.path(m.initial, target)

func finishers[S, T, G, E](m: FsmMachine[S, T, G, E]): set[S] =
  result = m.final
  var changed = true
  while changed:
    changed = false
    for state in S:
      if state in result:
        continue
      block probe:
        for trigger in m.triggers(state):
          for (_, rank) in m.outcomes(state, trigger):
            if rank >= 0 and m.transitions(state)[rank].target in result:
              result.incl(state)
              changed = true
              break probe

func takesLocalTrigger[S, T, G, E](m: FsmMachine[S, T, G, E], state: S): bool =
  for trigger in m.triggers(state):
    for (_, rank) in m.outcomes(state, trigger):
      if rank >= 0:
        return true
  false

func isPossible[S, T, G, E](
    m: FsmMachine[S, T, G, E], arrow: FsmTransition[S, T, G, E]
): bool =
  when G is FsmNoGuard:
    true
  else:
    if (arrow.guards * arrow.negated) != {}:
      return false
    let cand = arrow.guards + arrow.negated
    m.isValidFacts(cand, arrow.guards)

func verify*[S, T, G, E](m: FsmMachine[S, T, G, E]): seq[FsmFinding[S, T, G, E]] =
  ## Checks `m` against all structural rules and returns any findings.
  let visits = m.search(m.initial, includeAmbient = true)
  var reached: set[S]
  for state in S:
    if visits[state].seen:
      reached.incl(state)
  template found(k: FsmFindingKind, at: S): FsmFinding[S, T, G, E] =
    FsmFinding[S, T, G, E](
      kind: k, state: at, rank: -1, path: visits.pathTo(m.initial, at)
    )

  let named = m.states
  when G isnot FsmNoGuard:
    if m.hasConstraints and not m.isValidFacts({}, {}):
      result.add(found(FsmFindingKind.Impossible, m.initial))
  for state in S:
    if state in named and state notin reached:
      var finding = found(FsmFindingKind.Unreachable, state)
      for rank in 0 ..< m.transitions(state).len:
        finding.origins.add(m.origin(state, rank))
      result.add(finding)
    if m.isFinal(state) and m.isDeclared(state) and m.triggers(state) != {}:
      var finding = found(FsmFindingKind.FinalTriggers, state)
      finding.triggers = m.triggers(state)
      result.add(finding)
    if state in reached and not m.isFinal(state):
      for trigger in m.accepts(state):
        var gap = -1
        var widest: set[G]
        for (facts, rank) in m.outcomes(state, trigger):
          if rank < 0 and facts.card > gap:
            gap = facts.card
            widest = facts
        if gap >= 0:
          var finding = found(FsmFindingKind.Unhandled, state)
          finding.triggers = {trigger}
          finding.facts = widest
          result.add(finding)

    let arrows = m.transitions(state)
    # Precompute for each transition which triggers actually ever win.
    var wonTriggers = newSeq[set[T]](arrows.len)
    var seenTriggers: set[T]
    for arrow in arrows:
      seenTriggers = seenTriggers + arrow.triggers
    for trigger in seenTriggers:
      for (_, winRank) in m.outcomes(state, trigger):
        if winRank >= 0:
          wonTriggers[winRank].incl(trigger)

    for rank, arrow in arrows:
      template about(k: FsmFindingKind): FsmFinding[S, T, G, E] =
        var finding = found(k, state)
        finding.rank = rank
        finding.transition = arrow
        finding.origin = m.origin(state, rank)
        finding

      if arrow.triggers == {}:
        result.add(about(FsmFindingKind.Empty))
      elif not m.isPossible(arrow):
        result.add(about(FsmFindingKind.Impossible))
      else:
        let hiddenAll = arrow.triggers - wonTriggers[rank]
        if hiddenAll != {}:
          # First report single earlier transitions that directly cover triggers
          # (matches intuition cleanly), then report any remaining triggers
          # shadowed by a combination of earlier transitions / constraints.
          var reported: set[T]
          for before in 0 ..< rank:
            if arrows[before].guards <= arrow.guards and
                arrows[before].negated <= arrow.negated:
              let hidden = (hiddenAll * arrows[before].triggers) - reported
              if hidden != {}:
                reported = reported + hidden
                var finding = about(FsmFindingKind.Shadowed)
                finding.triggers = hidden
                finding.earlier = m.origin(state, before)
                result.add(finding)
          let combined = hiddenAll - reported
          if combined != {}:
            var finding = about(FsmFindingKind.Shadowed)
            finding.triggers = combined
            result.add(finding)
      if m.isDeclared(state):
        let undeclared = arrow.triggers - m.accepts(state)
        if undeclared != {}:
          var finding = about(FsmFindingKind.Undeclared)
          finding.triggers = undeclared
          result.add(finding)
      if m.isFinal(state):
        result.add(about(FsmFindingKind.FinalExit))

  let finishing = m.finishers()
  for state in S:
    if state notin reached or m.isFinal(state):
      continue
    if m.final == {}:
      if not m.takesLocalTrigger(state):
        result.add(found(FsmFindingKind.DeadEnd, state))
    elif state notin finishing:
      result.add(found(FsmFindingKind.Trap, state))

func factsText[G](facts: set[G]): string =
  if facts == {}:
    return ""
  var list: seq[string]
  for guard in facts:
    list.add($guard)
  "[" & list.join(", ") & "]"

func `$`*[S, T, G, E](hop: FsmPathHop[S, T, G, E]): string =
  $hop.transition.source & " -- " & $hop.trigger & factsText(hop.facts) & " --> " &
    $hop.transition.target

func pathText[S, T, G, E](start: S, path: seq[FsmPathHop[S, T, G, E]]): string =
  result = $start
  for hop in path:
    result &=
      " -- " & $hop.trigger & factsText(hop.facts) & " --> " & $hop.transition.target

func pathOf[S, T, G, E](finding: FsmFinding[S, T, G, E]): string =
  if finding.path.len == 0:
    return $finding.state
  pathText(finding.path[0].transition.source, finding.path)

func `$`*[S, T, G, E](finding: FsmFinding[S, T, G, E]): string =
  ## Human-readable one-line description of `finding`.
  let arrow = "`" & $finding.transition & "`"
  let loc = originPrefix(finding.origin)
  case finding.kind
  of FsmFindingKind.Unhandled:
    var trigger = ""
    for it in finding.triggers:
      trigger = $it
    "unhandled: state " & $finding.state & " accepts " & trigger &
      ", but no transition fires when guards " & $finding.facts & " hold (path: " &
      pathOf(finding) & ")"
  of FsmFindingKind.Impossible:
    if finding.rank < 0:
      "impossible: guard constraints are contradictory (no guard assignment can satisfy them)."
    else:
      loc & "impossible: " & arrow &
        " can never fire because its guards are unsatisfiable."
  of FsmFindingKind.Shadowed:
    let earlierLoc = originText(finding.earlier)
    if earlierLoc.len > 0:
      loc & "shadowed: " & arrow & " never fires on " &
        $finding.triggers & " (covered by " & earlierLoc & ")."
    else:
      loc & "shadowed: " & arrow & " never fires on " &
        $finding.triggers & " (covered by earlier transitions and guard constraints)."
  of FsmFindingKind.Empty:
    loc & "empty: " & arrow & " has no triggers."
  of FsmFindingKind.Undeclared:
    loc & "undeclared: " & arrow & " fires on " &
      $finding.triggers & ", which " & $finding.state & " does not accept."
  of FsmFindingKind.Unreachable:
    let text = "unreachable: state " & $finding.state & " cannot be reached from initial."
    var places: seq[string]
    for origin in finding.origins:
      let pText = originText(origin)
      if pText.len > 0:
        places.add(pText)
    if places.len == 0:
      text
    elif places.len == 1:
      text & " Transition out of " & $finding.state & " at " & places[0] & "."
    else:
      text & " Transitions out of " & $finding.state & " at " &
        places[0 ..^ 2].join(", ") & " and " & places[^1] & "."
  of FsmFindingKind.FinalExit:
    loc & "final exit: " & arrow & " leaves final state " &
      $finding.state & "."
  of FsmFindingKind.FinalTriggers:
    "final triggers: final state " & $finding.state & " declares triggers " &
      $finding.triggers & ", but final states do not accept events."
  of FsmFindingKind.Trap:
    "trap: state " & $finding.state & " has no path to a final state (path: " &
      pathOf(finding) & ")"
  of FsmFindingKind.DeadEnd:
    "dead end: state " & $finding.state & " has no transition on its local triggers (path: " &
      pathOf(finding) & ")"

func `$`*[S, T, G, E](findings: seq[FsmFinding[S, T, G, E]]): string =
  var lines: seq[string]
  for finding in findings:
    lines.add($finding)
  lines.join("\n")

func `$`*(finding: FsmModelFinding): string =
  finding.text

func `$`*(findings: seq[FsmModelFinding]): string =
  var lines: seq[string]
  for finding in findings:
    lines.add($finding)
  lines.join("\n")

func modelGuardsOf(m: FsmModel, state, trigger: int): seq[int] =
  var seen: FsmBits
  for tr in m.transitions[state]:
    if trigger in tr.triggers:
      for g in tr.guards:
        seen.incl(g)
      for g in tr.negated:
        seen.incl(g)
  seen.members()

func modelSelect(m: FsmModel, state, trigger: int, facts: FsmBits): int =
  for rank, tr in m.transitions[state]:
    if trigger notin tr.triggers:
      continue
    var ok = true
    for g in tr.guards:
      if g notin facts:
        ok = false
        break
    if ok:
      for g in tr.negated:
        if g in facts:
          ok = false
          break
    if ok:
      return rank
  -1

iterator modelOutcomes(
    m: FsmModel, state, trigger: int
): tuple[facts: FsmBits, rank: int] =
  let guards = modelGuardsOf(m, state, trigger)
  if guards.len > FsmMaxCandidateGuards:
    raiseAssert "state " & m.states[state] & " has " & $guards.len &
      " distinct guards on trigger " & m.triggers[trigger] &
      " (verification limit is " & $FsmMaxCandidateGuards & ")"
  var tBits, fBits: FsmBits
  for g in guards:
    fBits.incl(g)
  if m.isSatisfiable(tBits, fBits):
    yield (tBits, modelSelect(m, state, trigger, tBits))
  let total = 1 shl guards.len
  for step in 1 ..< total:
    let g = guards[countTrailingZeroBits(step)]
    if g in tBits:
      tBits.excl(g)
      fBits.incl(g)
    else:
      fBits.excl(g)
      tBits.incl(g)
    if m.isSatisfiable(tBits, fBits):
      yield (tBits, modelSelect(m, state, trigger, tBits))

func modelStates(m: FsmModel): FsmBits =
  result.incl(m.initial)
  result = result + m.final + m.declared + m.ambientDeclared
  for r in m.regions:
    result = result + r.states
  for s in 0 ..< m.states.len:
    if m.transitions[s].len > 0 or m.entries[s].len > 0 or m.exits[s].len > 0 or
        not m.ambient[s].isEmpty:
      result.incl(s)
    for tr in m.transitions[s]:
      result.incl(tr.target)

func modelArrowText(m: FsmModel, state: int, tr: FsmModelTransition): string =
  var trigs, pos, neg, fxs: seq[string]
  for t in tr.triggers:
    trigs.add(m.triggers[t])
  for g in tr.guards:
    pos.add(m.guards[g])
  for g in tr.negated:
    neg.add(m.guards[g])
  for e in tr.effects:
    fxs.add(m.effects[e])
  let lbl = arrowLabel(trigs, pos, neg, fxs)
  if tr.internal:
    m.states[state] & " -- " & lbl
  else:
    m.states[state] & " -- " & lbl & " --> " & m.states[tr.target]

func modelTriggerNames(m: FsmModel, bits: FsmBits): string =
  var list: seq[string]
  for t in bits:
    list.add(m.triggers[t])
  "{" & list.join(", ") & "}"

func modelGuardNames(m: FsmModel, bits: FsmBits): string =
  var list: seq[string]
  for g in bits:
    list.add(m.guards[g])
  "{" & list.join(", ") & "}"

func modelPathText(m: FsmModel, state: int, path: seq[FsmModelPathHop]): string =
  if path.len == 0:
    return m.states[state]
  result = m.states[path[0].source]
  for hop in path:
    var gs: seq[string]
    for g in hop.facts:
      gs.add(m.guards[g])
    let gtxt = if gs.len > 0: "[" & gs.join(", ") & "]" else: ""
    result &= " -- " & m.triggers[hop.trigger] & gtxt & " --> " & m.states[hop.target]

func verify*(m: FsmModel): seq[FsmModelFinding] =
  ## Runs all 10 structural verification checks directly on a type-erased
  ## `FsmModel` (including any composed `toModel(product)`).
  validateModel(m)
  let n = m.states.len
  if m.hasConstraints and not m.isSatisfiable(FsmBits(), FsmBits()):
    result.add(
      FsmModelFinding(
        kind: FsmFindingKind.Impossible,
        state: m.initial,
        rank: -1,
        text: "impossible: guard constraints are contradictory (no guard assignment can satisfy them).",
      )
    )
  var seen = newSeq[bool](n)
  var parent = newSeq[int](n)
  var hops = newSeq[FsmModelPathHop](n)
  seen[m.initial] = true
  var queue = @[m.initial]
  var head = 0
  while head < queue.len:
    let st = queue[head]
    inc head
    if st in m.final:
      continue
    let acc = m.stateTriggers[st] + m.ambient[st]
    for trig in acc:
      var freshTargets: FsmBits
      for (facts, rank) in modelOutcomes(m, st, trig):
        if rank < 0:
          continue
        let target = m.transitions[st][rank].target
        if not seen[target]:
          seen[target] = true
          parent[target] = st
          hops[target] = FsmModelPathHop(
            source: st, target: target, rank: rank, trigger: trig, facts: facts
          )
          freshTargets.incl(target)
          queue.add(target)
        elif target in freshTargets and facts.card < hops[target].facts.card:
          hops[target] = FsmModelPathHop(
            source: st, target: target, rank: rank, trigger: trig, facts: facts
          )

  proc pathTo(st: int): seq[FsmModelPathHop] =
    var at = st
    while at != m.initial and seen[at]:
      result.add(hops[at])
      at = parent[at]
    for i in 0 ..< result.len div 2:
      swap(result[i], result[result.high - i])

  let named = modelStates(m)
  for st in 0 ..< n:
    let p = pathTo(st)
    if st in named and not seen[st]:
      var origs: seq[FsmCodeOrigin]
      var places: seq[string]
      for tr in m.transitions[st]:
        origs.add(tr.origin)
        let pText = originText(tr.origin)
        if pText.len > 0:
          places.add(pText)
      let baseText =
        "unreachable: state " & m.states[st] & " cannot be reached from initial."
      let unreachText =
        if places.len == 0:
          baseText
        elif places.len == 1:
          baseText & " Transition out of " & m.states[st] & " at " & places[0] & "."
        else:
          baseText & " Transitions out of " & m.states[st] & " at " &
            places[0 ..^ 2].join(", ") & " and " & places[^1] & "."
      result.add(
        FsmModelFinding(
          kind: FsmFindingKind.Unreachable,
          state: st,
          rank: -1,
          origins: origs,
          path: p,
          text: unreachText,
        )
      )
    if st in m.final and st in m.declared and not m.stateTriggers[st].isEmpty:
      let ts = m.stateTriggers[st]
      result.add(
        FsmModelFinding(
          kind: FsmFindingKind.FinalTriggers,
          state: st,
          triggers: ts,
          rank: -1,
          path: p,
          text: "final triggers: final state " & m.states[st] & " declares triggers " &
            modelTriggerNames(m, ts) & ", but final states do not accept events.",
        )
      )
    if seen[st] and st notin m.final:
      let acc = m.stateTriggers[st] + m.ambient[st]
      for trig in acc:
        var gap = -1
        var widest: FsmBits
        for (facts, rank) in modelOutcomes(m, st, trig):
          if rank < 0 and facts.card > gap:
            gap = facts.card
            widest = facts
        if gap >= 0:
          result.add(
            FsmModelFinding(
              kind: FsmFindingKind.Unhandled,
              state: st,
              triggers: toBits([trig]),
              facts: widest,
              rank: -1,
              path: p,
              text: "unhandled: state " & m.states[st] & " accepts " & m.triggers[trig] &
                ", but no transition fires when guards " & modelGuardNames(m, widest) &
                " hold (path: " & modelPathText(m, st, p) & ")",
            )
          )

    let arrows = m.transitions[st]
    var wonTriggers = newSeq[FsmBits](arrows.len)
    var seenTrigs: FsmBits
    for tr in arrows:
      seenTrigs = seenTrigs + tr.triggers
    for trig in seenTrigs:
      for (_, winRank) in modelOutcomes(m, st, trig):
        if winRank >= 0:
          wonTriggers[winRank].incl(trig)

    for rank, tr in arrows:
      let arrowStr = "`" & modelArrowText(m, st, tr) & "`"
      let orig = tr.origin
      let locPrefix = originPrefix(orig)
      if tr.triggers.isEmpty:
        result.add(
          FsmModelFinding(
            kind: FsmFindingKind.Empty,
            state: st,
            rank: rank,
            origin: orig,
            path: p,
            text: locPrefix & "empty: " & arrowStr & " has no triggers.",
          )
        )
      elif not m.isSatisfiable(toBits(tr.guards), toBits(tr.negated)):
        result.add(
          FsmModelFinding(
            kind: FsmFindingKind.Impossible,
            state: st,
            rank: rank,
            origin: orig,
            path: p,
            text: locPrefix & "impossible: " & arrowStr &
              " can never fire because its guards are unsatisfiable.",
          )
        )
      else:
        let hiddenAll = tr.triggers - wonTriggers[rank]
        if not hiddenAll.isEmpty:
          let trPos = toBits(tr.guards)
          let trNeg = toBits(tr.negated)
          var reported: FsmBits
          for before in 0 ..< rank:
            let bPos = toBits(arrows[before].guards)
            let bNeg = toBits(arrows[before].negated)
            if bPos <= trPos and bNeg <= trNeg:
              let hidden = (hiddenAll * arrows[before].triggers) - reported
              if not hidden.isEmpty:
                reported = reported + hidden
                let earlierLoc = originText(arrows[before].origin)
                let cause =
                  if earlierLoc.len > 0:
                    " (covered by " & earlierLoc & ")."
                  else:
                    " (covered by earlier transitions and guard constraints)."
                result.add(
                  FsmModelFinding(
                    kind: FsmFindingKind.Shadowed,
                    state: st,
                    triggers: hidden,
                    rank: rank,
                    origin: orig,
                    earlier: arrows[before].origin,
                    path: p,
                    text: locPrefix & "shadowed: " & arrowStr & " never fires on " &
                      modelTriggerNames(m, hidden) & cause,
                  )
                )
          let combined = hiddenAll - reported
          if not combined.isEmpty:
            result.add(
              FsmModelFinding(
                kind: FsmFindingKind.Shadowed,
                state: st,
                triggers: combined,
                rank: rank,
                origin: orig,
                path: p,
                text: locPrefix & "shadowed: " & arrowStr & " never fires on " &
                  modelTriggerNames(m, combined) &
                  " (covered by earlier transitions and guard constraints).",
              )
            )
      if st in m.declared:
        let undecl = tr.triggers - (m.stateTriggers[st] + m.ambient[st])
        if not undecl.isEmpty:
          result.add(
            FsmModelFinding(
              kind: FsmFindingKind.Undeclared,
              state: st,
              triggers: undecl,
              rank: rank,
              origin: orig,
              path: p,
              text: locPrefix & "undeclared: " & arrowStr & " fires on " &
                modelTriggerNames(m, undecl) & ", which " & m.states[st] &
                " does not accept.",
            )
          )
      if st in m.final:
        result.add(
          FsmModelFinding(
            kind: FsmFindingKind.FinalExit,
            state: st,
            rank: rank,
            origin: orig,
            path: p,
            text: locPrefix & "final exit: " & arrowStr & " leaves final state " &
              m.states[st] & ".",
          )
        )

  var finishing = m.final
  var changed = true
  while changed:
    changed = false
    for st in 0 ..< n:
      if st in finishing:
        continue
      block probe:
        for trig in m.stateTriggers[st]:
          for (_, rank) in modelOutcomes(m, st, trig):
            if rank >= 0 and m.transitions[st][rank].target in finishing:
              finishing.incl(st)
              changed = true
              break probe

  for st in 0 ..< n:
    if not seen[st] or st in m.final:
      continue
    let p = pathTo(st)
    if m.final.isEmpty and not m.expectFinal:
      var moves = false
      for trig in m.stateTriggers[st]:
        for (_, rank) in modelOutcomes(m, st, trig):
          if rank >= 0:
            moves = true
            break
        if moves:
          break
      if not moves:
        result.add(
          FsmModelFinding(
            kind: FsmFindingKind.DeadEnd,
            state: st,
            rank: -1,
            path: p,
            text: "dead end: state " & m.states[st] &
              " has no transition on its local triggers (path: " &
              modelPathText(m, st, p) & ")",
          )
        )
    elif st notin finishing:
      result.add(
        FsmModelFinding(
          kind: FsmFindingKind.Trap,
          state: st,
          rank: -1,
          path: p,
          text: "trap: state " & m.states[st] & " has no path to a final state (path: " &
            modelPathText(m, st, p) & ")",
        )
      )

macro stopCompile(message: static string, place: untyped) =
  error(message, place)

func guardLimitProblem*[S, T, G, E](m: FsmMachine[S, T, G, E]): string =
  ## Returns `""` if every `(state, trigger)` pair in `m` stays within
  ## `FsmMaxCandidateGuards`, or an error message naming the first pair that exceeds it.
  for state in S:
    for arrow in m.transitions(state):
      for trigger in arrow.triggers:
        let count = m.guardsOf(state, trigger).card
        if count > FsmMaxCandidateGuards:
          return guardLimitText(state, trigger, count)
  ""

func guardLimitProblem*(m: FsmModel): string =
  ## Returns `""` if every `(state, trigger)` pair in `m` stays within
  ## `FsmMaxCandidateGuards`, or an error message naming the first pair that exceeds it.
  ## Use before calling `verify(toModel(product))` when dynamically verifying large products.
  for st in 0 ..< m.states.len:
    var seenTrigs: FsmBits
    for tr in m.transitions[st]:
      seenTrigs = seenTrigs + tr.triggers
    for trig in seenTrigs:
      let count = modelGuardsOf(m, st, trig).len
      if count > FsmMaxCandidateGuards:
        return "state " & m.states[st] & " has " & $count &
          " distinct guards on trigger " & m.triggers[trig] &
          " (verification limit is " & $FsmMaxCandidateGuards & ")"
  ""

template verified*(m: typed): untyped =
  ## Verifies constant machine `m` at compile time, failing compilation with
  ## all findings if any rule is violated.
  const machine = m
  const tooMany = guardLimitProblem(machine)
  when tooMany.len > 0:
    stopCompile(tooMany, m)
  else:
    const findings = verify(machine)
    when findings.len == 1:
      stopCompile("machine verification failed (1 finding):\n" & $findings, m)
    elif findings.len > 1:
      stopCompile(
        "machine verification failed (" & $findings.len & " findings):\n" & $findings, m
      )
  machine
