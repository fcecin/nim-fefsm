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
## * `FinalTriggers` — a final state has declared triggers, local ones
##   (`triggers Done, {...}`) or ambient ones (`ambient Done, {...}`).
## * `Trap` — in a machine with final states, a reachable non-final state has
##   no path to any final state using only local (non-ambient) triggers.
## * `DeadEnd` — in a machine without final states, a reachable state has no
##   transition on its local triggers.

{.push raises: [].}

import std/[macros, options, strutils]
import ./[fsm_core, fsm_erasure, fsm_render]
import ./private/[modelops, subsets, texts]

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

iterator outcomes*[S, T, G, E](
    m: FsmMachine[S, T, G, E], source: S, trigger: T
): tuple[facts: set[G], rank: int] =
  ## Yields `(facts, rank)` for every satisfiable subset of candidate guards on
  ## `(source, trigger)`, filtering out assignments forbidden by guard constraints.
  ## `rank == -1` indicates no transition fires.
  let guards = m.guardsOf(source, trigger)
  if system.card(guards) > FsmMaxCandidateGuards:
    raiseAssert guardLimitText($source, $trigger, system.card(guards))
  for facts in subsets(guards, FsmMaxCandidateGuards):
    if fsm_core.isValidFacts(m, guards, facts):
      yield (facts, m.select(source, trigger, facts))

func targets*[S, T, G, E](m: FsmMachine[S, T, G, E], source: S, trigger: T): set[S] =
  ## Target states reachable from `source` on `trigger` under valid guard assignments.
  for (_, rank) in m.outcomes(source, trigger):
    if rank >= 0:
      result.incl(fsm_core.transitions(m, source)[rank].target)

func fixedTarget*[S, T, G, E](
    m: FsmMachine[S, T, G, E], source: S, trigger: T
): Option[S] =
  ## Returns the unique target state for `(source, trigger)` if every valid
  ## guard assignment fires a transition to that same target; otherwise `none`.
  var found = options.none(S)
  for (_, rank) in m.outcomes(source, trigger):
    if rank < 0:
      return options.none(S)
    let target = fsm_core.transitions(m, source)[rank].target
    if options.isSome(found) and options.get(found) != target:
      return options.none(S)
    found = options.some(target)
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
        let arrow = fsm_core.transitions(m, state)[rank]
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
            system.card(facts) < system.card(visits[arrow.target].hop.facts):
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
  fsm_verification.reachable(m, m.initial)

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
    return options.none(seq[FsmPathHop[S, T, G, E]])
  options.some(visits.pathTo(start, target))

func path*[S, T, G, E](
    m: FsmMachine[S, T, G, E], target: S
): Option[seq[FsmPathHop[S, T, G, E]]] =
  ## Shortest path from `m.initial` to `target`.
  fsm_verification.path(m, m.initial, target)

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
            if rank >= 0 and fsm_core.transitions(m, state)[rank].target in result:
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
    fsm_core.isValidFacts(m, cand, arrow.guards)

func wonTriggers[S, T, G, E](m: FsmMachine[S, T, G, E], state: S): seq[set[T]] =
  ## For each transition out of `state`, the triggers on which it fires for
  ## some valid guard assignment.
  let arrows = fsm_core.transitions(m, state)
  result = newSeq[set[T]](arrows.len)
  var seenTriggers: set[T]
  for arrow in arrows:
    seenTriggers = seenTriggers + arrow.triggers
  for trigger in seenTriggers:
    for (_, winRank) in m.outcomes(state, trigger):
      if winRank >= 0:
        result[winRank].incl(trigger)

func shadowCauses[S, T, G, E](
    arrows: seq[FsmTransition[S, T, G, E]], rank: int, hidden: set[T]
): seq[tuple[triggers: set[T], earlier: int]] =
  ## Splits `hidden`, the triggers on which transition `rank` never fires, by
  ## what covers them. First each single earlier transition whose guards are a
  ## part of the guards of the transition takes the triggers that it covers
  ## (`earlier` is its rank), which matches intuition. A combination of earlier
  ## transitions and guard constraints covers what is left (`earlier` is `-1`).
  if hidden == {}:
    return
  let arrow = arrows[rank]
  var reported: set[T]
  for before in 0 ..< rank:
    if arrows[before].guards <= arrow.guards and arrows[before].negated <= arrow.negated:
      let covered = (hidden * arrows[before].triggers) - reported
      if covered != {}:
        reported = reported + covered
        result.add((covered, before))
  let combined = hidden - reported
  if combined != {}:
    result.add((combined, -1))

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
    if fsm_core.hasConstraints(m) and not fsm_core.isValidFacts(m, {}, {}):
      result.add(found(FsmFindingKind.Impossible, m.initial))
  for state in S:
    if state in named and state notin reached:
      var finding = found(FsmFindingKind.Unreachable, state)
      for rank in 0 ..< fsm_core.transitions(m, state).len:
        finding.origins.add(m.origin(state, rank))
      result.add(finding)
    if m.isFinal(state):
      # A final state accepts no event, so a trigger that `triggers` or a
      # per-state `ambient` declares on it has no effect.
      var declaredOnFinal = m.declaredAmbient(state)
      if m.isDeclared(state):
        declaredOnFinal = declaredOnFinal + m.triggers(state)
      if declaredOnFinal != {}:
        var finding = found(FsmFindingKind.FinalTriggers, state)
        finding.triggers = declaredOnFinal
        result.add(finding)
    if state in reached and not m.isFinal(state):
      for trigger in m.accepts(state):
        var gap = -1
        var widest: set[G]
        for (facts, rank) in m.outcomes(state, trigger):
          if rank < 0 and system.card(facts) > gap:
            gap = system.card(facts)
            widest = facts
        if gap >= 0:
          var finding = found(FsmFindingKind.Unhandled, state)
          finding.triggers = {trigger}
          finding.facts = widest
          result.add(finding)

    let arrows = fsm_core.transitions(m, state)
    let won = m.wonTriggers(state)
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
        for (triggers, earlier) in shadowCauses(arrows, rank, arrow.triggers - won[rank]):
          var finding = about(FsmFindingKind.Shadowed)
          finding.triggers = triggers
          if earlier >= 0:
            finding.earlier = m.origin(state, earlier)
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

func `$`*[S, T, G, E](hop: FsmPathHop[S, T, G, E]): string =
  $hop.transition.source &
    hopText($hop.trigger, setNames(hop.facts), $hop.transition.target)

func pathOf[S, T, G, E](finding: FsmFinding[S, T, G, E]): string =
  ## The witness path of `finding` as text, or its state when the path is empty.
  if finding.path.len == 0:
    return $finding.state
  result = $finding.path[0].transition.source
  for hop in finding.path:
    result &= hopText($hop.trigger, setNames(hop.facts), $hop.transition.target)

func `$`*[S, T, G, E](finding: FsmFinding[S, T, G, E]): string =
  ## Human-readable one-line description of `finding`.
  let arrow = "`" & fsm_render.`$`(finding.transition) & "`"
  let place = originPrefix(finding.origin)
  case finding.kind
  of FsmFindingKind.Unhandled:
    var trigger = ""
    for it in finding.triggers:
      trigger = $it
    unhandledText($finding.state, trigger, bracedSet(finding.facts), pathOf(finding))
  of FsmFindingKind.Impossible:
    if finding.rank < 0:
      contradictionText
    else:
      impossibleText(place, arrow)
  of FsmFindingKind.Shadowed:
    shadowedText(place, arrow, bracedSet(finding.triggers), originText(finding.earlier))
  of FsmFindingKind.Empty:
    emptyText(place, arrow)
  of FsmFindingKind.Undeclared:
    undeclaredText(place, arrow, bracedSet(finding.triggers), $finding.state)
  of FsmFindingKind.Unreachable:
    unreachableText($finding.state, finding.origins)
  of FsmFindingKind.FinalExit:
    finalExitText(place, arrow, $finding.state)
  of FsmFindingKind.FinalTriggers:
    finalTriggersText($finding.state, bracedSet(finding.triggers))
  of FsmFindingKind.Trap:
    trapText($finding.state, pathOf(finding))
  of FsmFindingKind.DeadEnd:
    deadEndText($finding.state, pathOf(finding))

func `$`*[S, T, G, E](findings: seq[FsmFinding[S, T, G, E]]): string =
  var lines: seq[string]
  for finding in findings:
    lines.add(fsm_verification.`$`(finding))
  strutils.join(lines, "\n")

func `$`*(finding: FsmModelFinding): string =
  finding.text

func `$`*(findings: seq[FsmModelFinding]): string =
  var lines: seq[string]
  for finding in findings:
    lines.add($finding)
  lines.join("\n")

# --- The erased engine ----------------------------------------------------------
#
# `verify(FsmModel)` is the twin of the typed `verify` above: the same rules in
# the same order, on ids in place of enum values. Each `model*` routine below
# has the typed routine of the same name as its twin, and both engines take the
# text of a finding from `private/texts`.

iterator modelOutcomes(
    m: FsmModel, state, trigger: int
): tuple[facts: FsmBits, rank: int] =
  ## The twin of `outcomes`: `(facts, rank)` for every subset of the candidate
  ## guards of `(state, trigger)` that the guard constraints allow.
  let guards = guardsOn(m, state, trigger).members()
  if guards.len > FsmMaxCandidateGuards:
    raiseAssert guardLimitText(m.states[state], m.triggers[trigger], guards.len)
  # `holding` and `failing` split the candidate guards. One guard changes its
  # side in each step.
  var holding, failing: FsmBits
  for g in guards:
    failing.incl(g)
  if m.isSatisfiable(holding, failing):
    yield (holding, selectTransition(m, state, trigger, holding))
  for flip in grayFlips(guards.len):
    let g = guards[flip]
    if g in holding:
      holding.excl(g)
      failing.incl(g)
    else:
      failing.excl(g)
      holding.incl(g)
    if m.isSatisfiable(holding, failing):
      yield (holding, selectTransition(m, state, trigger, holding))

func modelStates(m: FsmModel): FsmBits =
  result.incl(m.initial)
  result = result + m.final + m.declared + m.ambientDeclared
  for group in m.groups:
    result = result + group.states
  for s in 0 ..< m.states.len:
    if m.transitions[s].len > 0 or m.entries[s].len > 0 or m.exits[s].len > 0 or
        not m.ambient[s].isEmpty:
      result.incl(s)
    for tr in m.transitions[s]:
      result.incl(tr.target)

func modelAccepts(m: FsmModel, state: int): FsmBits =
  ## The triggers that `state` accepts, as `accepts` of a typed machine gives
  ## them. A final state has no ambient trigger: its `ambient` entry holds only
  ## what the machine declares on it, for the `FinalTriggers` rule.
  if state in m.final:
    m.stateTriggers[state]
  else:
    m.stateTriggers[state] + m.ambient[state]

func modelPathText(m: FsmModel, state: int, path: seq[FsmModelPathHop]): string =
  if path.len == 0:
    return m.states[state]
  result = m.states[path[0].source]
  for hop in path:
    result &=
      hopText(m.triggers[hop.trigger], m.guards.names(hop.facts), m.states[hop.target])

type ModelReach = object
  ## What a breadth-first search from the initial state reached. `parent` and
  ## `hops` hold a value only for a seen state other than the initial one.
  seen: seq[bool]
  parent: seq[int]
  hops: seq[FsmModelPathHop]

func modelSearch(m: FsmModel): ModelReach =
  ## The twin of `search` with ambient triggers. The hop into a state is the
  ## first one found, or one of the same trigger with fewer facts.
  let n = m.states.len
  result.seen = newSeq[bool](n)
  result.parent = newSeq[int](n)
  result.hops = newSeq[FsmModelPathHop](n)
  result.seen[m.initial] = true
  var queue = @[m.initial]
  var head = 0
  while head < queue.len:
    let state = queue[head]
    inc head
    if state in m.final:
      continue
    for trigger in modelAccepts(m, state):
      var freshTargets: FsmBits
      for (facts, rank) in modelOutcomes(m, state, trigger):
        if rank < 0:
          continue
        let target = m.transitions[state][rank].target
        let hop = FsmModelPathHop(
          source: state, target: target, rank: rank, trigger: trigger, facts: facts
        )
        if not result.seen[target]:
          result.seen[target] = true
          result.parent[target] = state
          result.hops[target] = hop
          freshTargets.incl(target)
          queue.add(target)
        elif target in freshTargets and facts.card < result.hops[target].facts.card:
          result.hops[target] = hop

func modelPathTo(reach: ModelReach, start, state: int): seq[FsmModelPathHop] =
  var at = state
  while at != start and reach.seen[at]:
    result.add(reach.hops[at])
    at = reach.parent[at]
  for i in 0 ..< result.len div 2:
    swap(result[i], result[result.high - i])

func modelFinishers(m: FsmModel): FsmBits =
  ## The twin of `finishers`: the states with a path to a final state on local
  ## triggers.
  result = m.final
  var changed = true
  while changed:
    changed = false
    for state in 0 ..< m.states.len:
      if state in result:
        continue
      block probe:
        for trigger in m.stateTriggers[state]:
          for (_, rank) in modelOutcomes(m, state, trigger):
            if rank >= 0 and m.transitions[state][rank].target in result:
              result.incl(state)
              changed = true
              break probe

func modelTakesLocalTrigger(m: FsmModel, state: int): bool =
  for trigger in m.stateTriggers[state]:
    for (_, rank) in modelOutcomes(m, state, trigger):
      if rank >= 0:
        return true
  false

func modelWonTriggers(m: FsmModel, state: int): seq[FsmBits] =
  ## The twin of `wonTriggers`.
  result = newSeq[FsmBits](m.transitions[state].len)
  var seenTriggers: FsmBits
  for tr in m.transitions[state]:
    seenTriggers = seenTriggers + tr.triggers
  for trigger in seenTriggers:
    for (_, winRank) in modelOutcomes(m, state, trigger):
      if winRank >= 0:
        result[winRank].incl(trigger)

func modelShadowCauses(
    arrows: seq[FsmModelTransition], rank: int, hidden: FsmBits
): seq[tuple[triggers: FsmBits, earlier: int]] =
  ## The twin of `shadowCauses`.
  if hidden.isEmpty:
    return
  let guards = toBits(arrows[rank].guards)
  let negated = toBits(arrows[rank].negated)
  var reported: FsmBits
  for before in 0 ..< rank:
    let guardsBefore = toBits(arrows[before].guards)
    let negatedBefore = toBits(arrows[before].negated)
    if guardsBefore <= guards and negatedBefore <= negated:
      let covered = (hidden * arrows[before].triggers) - reported
      if not covered.isEmpty:
        reported = reported + covered
        result.add((covered, before))
  let combined = hidden - reported
  if not combined.isEmpty:
    result.add((combined, -1))

func addStateFindings(
    findings: var seq[FsmModelFinding],
    m: FsmModel,
    state: int,
    named, reached: bool,
    path: seq[FsmModelPathHop],
) =
  ## The findings on `state` itself: `Unreachable`, `FinalTriggers` and one
  ## `Unhandled` for each trigger that some valid facts leave with no
  ## transition.
  template found(k: FsmFindingKind, message: string): FsmModelFinding =
    FsmModelFinding(kind: k, state: state, rank: -1, path: path, text: message)

  let name = m.states[state]
  if named and not reached:
    var origins: seq[FsmCodeOrigin]
    for tr in m.transitions[state]:
      origins.add(tr.origin)
    var finding = found(FsmFindingKind.Unreachable, unreachableText(name, origins))
    finding.origins = origins
    findings.add(finding)
  var declaredOnFinal: FsmBits
  if state in m.final:
    # The same rule as the typed `verify`: local triggers that `declared`
    # marks, and ambient triggers that `ambientDeclared` marks.
    if state in m.declared:
      declaredOnFinal = m.stateTriggers[state]
    if state in m.ambientDeclared:
      declaredOnFinal = declaredOnFinal + m.ambient[state]
  if not declaredOnFinal.isEmpty:
    var finding = found(
      FsmFindingKind.FinalTriggers,
      finalTriggersText(name, braced(m.triggers.names(declaredOnFinal))),
    )
    finding.triggers = declaredOnFinal
    findings.add(finding)
  if reached and state notin m.final:
    for trigger in modelAccepts(m, state):
      var gap = -1
      var widest: FsmBits
      for (facts, rank) in modelOutcomes(m, state, trigger):
        if rank < 0 and facts.card > gap:
          gap = facts.card
          widest = facts
      if gap >= 0:
        var finding = found(
          FsmFindingKind.Unhandled,
          unhandledText(
            name,
            m.triggers[trigger],
            braced(m.guards.names(widest)),
            modelPathText(m, state, path),
          ),
        )
        finding.triggers = toBits([trigger])
        finding.facts = widest
        findings.add(finding)

func addTransitionFindings(
    findings: var seq[FsmModelFinding],
    m: FsmModel,
    state: int,
    path: seq[FsmModelPathHop],
) =
  ## The findings on each transition out of `state`: `Empty`, `Impossible`,
  ## `Shadowed`, `Undeclared` and `FinalExit`.
  let arrows = m.transitions[state]
  let won = modelWonTriggers(m, state)
  for rank, tr in arrows:
    let arrow = "`" & m.arrowText(state, tr) & "`"
    let place = originPrefix(tr.origin)
    template about(k: FsmFindingKind, message: string): FsmModelFinding =
      FsmModelFinding(
        kind: k, state: state, rank: rank, origin: tr.origin, path: path, text: message
      )

    if tr.triggers.isEmpty:
      findings.add(about(FsmFindingKind.Empty, emptyText(place, arrow)))
    elif not m.isSatisfiable(toBits(tr.guards), toBits(tr.negated)):
      findings.add(about(FsmFindingKind.Impossible, impossibleText(place, arrow)))
    else:
      for (triggers, earlier) in modelShadowCauses(arrows, rank, tr.triggers - won[rank]):
        let earlierOrigin =
          if earlier >= 0:
            arrows[earlier].origin
          else:
            FsmCodeOrigin()
        var finding = about(
          FsmFindingKind.Shadowed,
          shadowedText(
            place, arrow, braced(m.triggers.names(triggers)), originText(earlierOrigin)
          ),
        )
        finding.triggers = triggers
        finding.earlier = earlierOrigin
        findings.add(finding)
    if state in m.declared:
      let undeclared = tr.triggers - modelAccepts(m, state)
      if not undeclared.isEmpty:
        var finding = about(
          FsmFindingKind.Undeclared,
          undeclaredText(place, arrow, braced(m.triggers.names(undeclared)), m.states[state]),
        )
        finding.triggers = undeclared
        findings.add(finding)
    if state in m.final:
      findings.add(
        about(FsmFindingKind.FinalExit, finalExitText(place, arrow, m.states[state]))
      )

func verify*(m: FsmModel): seq[FsmModelFinding] =
  ## Runs all 10 structural verification checks directly on a type-erased
  ## `FsmModel` (including any composed `toModel(product)`).
  validateModel(m)
  if m.isContradictory:
    result.add(
      FsmModelFinding(
        kind: FsmFindingKind.Impossible,
        state: m.initial,
        rank: -1,
        text: contradictionText,
      )
    )
  let reach = modelSearch(m)
  let named = modelStates(m)
  for state in 0 ..< m.states.len:
    let path = reach.modelPathTo(m.initial, state)
    result.addStateFindings(m, state, state in named, reach.seen[state], path)
    result.addTransitionFindings(m, state, path)

  let finishing = modelFinishers(m)
  for state in 0 ..< m.states.len:
    if not reach.seen[state] or state in m.final:
      continue
    let path = reach.modelPathTo(m.initial, state)
    template found(k: FsmFindingKind, textOf: untyped): FsmModelFinding =
      FsmModelFinding(
        kind: k,
        state: state,
        rank: -1,
        path: path,
        text: textOf(m.states[state], modelPathText(m, state, path)),
      )

    if m.final.isEmpty and not m.expectFinal:
      if not modelTakesLocalTrigger(m, state):
        result.add(found(FsmFindingKind.DeadEnd, deadEndText))
    elif state notin finishing:
      result.add(found(FsmFindingKind.Trap, trapText))

macro stopCompile(message: static string, place: untyped) =
  error(message, place)

func guardLimitProblem*[S, T, G, E](m: FsmMachine[S, T, G, E]): string =
  ## Returns `""` if every `(state, trigger)` pair in `m` stays within
  ## `FsmMaxCandidateGuards`, or an error message naming the first pair that exceeds it.
  for state in S:
    for arrow in fsm_core.transitions(m, state):
      for trigger in arrow.triggers:
        let count = system.card(m.guardsOf(state, trigger))
        if count > FsmMaxCandidateGuards:
          return guardLimitText($state, $trigger, count)
  ""

func guardLimitProblem*(m: FsmModel): string =
  ## Returns `""` if every `(state, trigger)` pair in `m` stays within
  ## `FsmMaxCandidateGuards`, or an error message naming the first pair that exceeds it.
  ## Use before calling `verify(toModel(product))` when dynamically verifying large products.
  for state in 0 ..< m.states.len:
    var seenTriggers: FsmBits
    for tr in m.transitions[state]:
      seenTriggers = seenTriggers + tr.triggers
    for trigger in seenTriggers:
      let count = guardsOn(m, state, trigger).card
      if count > FsmMaxCandidateGuards:
        return guardLimitText(m.states[state], m.triggers[trigger], count)
  ""

template verified*(m: typed): untyped =
  ## Verifies constant machine `m` at compile time, failing compilation with
  ## all findings if any rule is violated.
  const machine = m
  const tooMany = fsm_verification.guardLimitProblem(machine)
  when tooMany.len > 0:
    stopCompile(tooMany, m)
  else:
    const findings = fsm_verification.verify(machine)
    when findings.len == 1:
      stopCompile(
        "machine verification failed (1 finding):\n" & fsm_verification.`$`(findings), m
      )
    elif findings.len > 1:
      stopCompile(
        "machine verification failed (" & $findings.len & " findings):\n" &
          fsm_verification.`$`(findings),
        m,
      )
  machine
