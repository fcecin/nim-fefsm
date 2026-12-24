## Static verification of a `FsmMachine` without a context.
##
## `verify` is total over valid machines and models: it checks all structural
## invariants (at compile time via `verified` or at runtime) and reports limit
## violations as findings rather than raising:
##
## * `Unhandled` — a reachable non-final state accepts a trigger that fires no
##   transition under some valid guard assignment.
## * `Impossible` — a transition's guard conjunction can never be satisfied
##   (e.g., `[A, !A]` or violating `exclusive`/`implies` constraints), or the
##   machine's guard constraints are globally contradictory.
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
## * `TooManyGuards` — a `(state, trigger)` pair references more than
##   `FsmMaxCandidateGuards` distinct guards and was not enumerated.
## * `SatLimitExceeded` — guard constraint solving hit `FsmMaxSatNodes`.
##
## When `TooManyGuards` or `SatLimitExceeded` occurs, `Unreachable`, `Trap`,
## and `DeadEnd` findings are omitted because un-explored pairs may reach
## states or escape traps.

{.push raises: [].}

import std/[bitops, macros, options, strutils]
import ./[fsm_core, fsm_erasure, fsm_render]
import ./private/[constraints, modelops, subsets, texts]

export fsm_core.FsmCodeOrigin, fsm_core.`==`, fsm_core.hash, fsm_core.`$`

type
  FsmFindingKind* {.pure.} = enum
    ## Structural defect or analysis-limit class reported by `verify`.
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
    TooManyGuards
    SatLimitExceeded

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
      ## Shortest witness path from `m.initial` to `state`. Empty at `m.initial`,
      ## for an unreachable state, and when `pathOmitted` is true.
    pathOmitted*: bool
      ## True when the report's shared `FsmMaxReportHops` budget had no room for
      ## this finding's witness path (keeping `verify` bounded in memory).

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
    path*: seq[FsmModelPathHop] ## As `FsmFinding.path`.
    pathOmitted*: bool ## As `FsmFinding.pathOmitted`.
    text*: string

const FsmMaxReportHops* = 1_048_576
  ## Maximum total weight of witness path hops stored across all findings of a
  ## single `verify` call (1 per hop, plus 1 per 64 bytes of its text and its
  ## facts: trigger, holding guards, target state, and bitset width of the
  ## highest holding guard id). For a single `compose` call, the maximum total
  ## weight of path hops (1 per hop, plus 1 per 64 characters of transition
  ## label and target state name) and cascade steps written into its finding texts.
  ## Prevents `O(S^2)` memory blowup on long chains with many findings (e.g. a
  ## 43,200-state product chain with an unreachable final state).

func tryValidFacts[S, T, G, E](
    m: FsmMachine[S, T, G, E], candidate, facts: set[G]
): SatOutcome =
  when G is FsmNoGuard:
    satPossible
  else:
    constraints.trySolveGuardConstraints(
      m.exclusives, m.exhaustives, m.implications, facts, setDiff(candidate, facts)
    )

iterator outcomes*[S, T, G, E](
    m: FsmMachine[S, T, G, E], source: S, trigger: T
): tuple[facts: set[G], rank: int] =
  ## Yields `(facts, rank)` for every satisfiable subset of candidate guards on
  ## `(source, trigger)`, filtering out assignments forbidden by guard constraints.
  ## `rank == -1` indicates no transition fires.
  ##
  ## Unlike `verify`, this is not total: it raises `AssertionDefect` when the pair
  ## has more than `FsmMaxCandidateGuards` distinct guards, or when the constraint
  ## solver reaches `FsmMaxSatNodes`.
  when G is FsmNoGuard:
    yield (
      system.default(set[G]),
      fsm_core.select(m, source, trigger, system.default(set[G])),
    )
  else:
    let guards = fsm_core.guardsOf(m, source, trigger)
    if system.card(guards) > FsmMaxCandidateGuards:
      raiseAssert guardLimitText(
        texts.nameOf(source), texts.nameOf(trigger), system.card(guards)
      )
    if not fsm_core.hasConstraints(m):
      for facts in subsets.subsets(guards, FsmMaxCandidateGuards):
        yield (facts, fsm_core.select(m, source, trigger, facts))
    else:
      let rc = constraints.restrictedClauses(
        m.exclusives, m.exhaustives, m.implications, guards
      )
      let ok =
        if system.len(rc.exclusives) < system.len(m.exclusives) or
            system.len(rc.exhaustives) < system.len(m.exhaustives) or
            system.len(rc.implications) < system.len(m.implications):
          fsm_core.isValidFacts(m, system.default(set[G]), system.default(set[G]))
        else:
          true
      if ok:
        if constraints.isEmpty(rc):
          for facts in subsets.subsets(guards, FsmMaxCandidateGuards):
            yield (facts, fsm_core.select(m, source, trigger, facts))
        else:
          var list: seq[G]
          for g in setMembers(guards):
            system.add(list, g)
          let n = system.len(list)
          let total = 1 shl n
          var i = 0
          while i < total:
            let code = i xor (i shr 1)
            var size = if i == 0: n else: bitops.countTrailingZeroBits(i)
            var tBits, fBits: set[G]
            for b in size ..< n:
              if ((code shr b) and 1) != 0:
                system.incl(tBits, list[b])
              else:
                system.incl(fBits, list[b])
            var outcome = constraints.trySolveClauseSet(rc, tBits, fBits)
            if outcome == satTooLarge:
              raiseAssert satLimitText
            while outcome == satPossible and size > 0:
              dec size
              if ((code shr size) and 1) != 0:
                system.incl(tBits, list[size])
              else:
                system.incl(fBits, list[size])
              outcome = constraints.trySolveClauseSet(rc, tBits, fBits)
              if outcome == satTooLarge:
                raiseAssert satLimitText
            if outcome == satPossible:
              yield (tBits, fsm_core.select(m, source, trigger, tBits))
              inc i
            else:
              i += 1 shl size

iterator tryOutcomes[S, T, G, E](
    m: FsmMachine[S, T, G, E],
    source: S,
    trigger: T,
    globalValid: bool,
    satExceeded: var bool,
): tuple[facts: set[G], rank: int] =
  ## Total internal version of `outcomes`: sets `satExceeded` and stops early
  ## instead of raising when constraint solving hits `FsmMaxSatNodes`. Assumes
  ## `card(m.guardsOf(source, trigger)) <= FsmMaxCandidateGuards` and that
  ## `globalValid` reflects global constraint satisfiability.
  when G is FsmNoGuard:
    yield (
      system.default(set[G]),
      fsm_core.select(m, source, trigger, system.default(set[G])),
    )
  else:
    if globalValid:
      let guards = fsm_core.guardsOf(m, source, trigger)
      if setEmpty(guards):
        yield (
          system.default(set[G]),
          fsm_core.select(m, source, trigger, system.default(set[G])),
        )
      elif not fsm_core.hasConstraints(m):
        for facts in subsets.subsets(guards, FsmMaxCandidateGuards):
          yield (facts, fsm_core.select(m, source, trigger, facts))
      else:
        let rc = constraints.restrictedClauses(
          m.exclusives, m.exhaustives, m.implications, guards
        )
        if constraints.isEmpty(rc):
          for facts in subsets.subsets(guards, FsmMaxCandidateGuards):
            yield (facts, fsm_core.select(m, source, trigger, facts))
        else:
          var list: seq[G]
          for g in setMembers(guards):
            system.add(list, g)
          let n = system.len(list)
          let total = 1 shl n
          var i = 0
          while i < total:
            let code = i xor (i shr 1)
            var size = if i == 0: n else: bitops.countTrailingZeroBits(i)
            var tBits, fBits: set[G]
            for b in size ..< n:
              if ((code shr b) and 1) != 0:
                system.incl(tBits, list[b])
              else:
                system.incl(fBits, list[b])
            var outcome =
              if size == n: satPossible
              else: constraints.trySolveClauseSet(rc, tBits, fBits)
            if outcome == satTooLarge:
              satExceeded = true
              break
            while outcome == satPossible and size > 0:
              dec size
              if ((code shr size) and 1) != 0:
                system.incl(tBits, list[size])
              else:
                system.incl(fBits, list[size])
              outcome = constraints.trySolveClauseSet(rc, tBits, fBits)
              if outcome == satTooLarge:
                satExceeded = true
                break
            if satExceeded:
              break
            if outcome == satPossible:
              yield (tBits, fsm_core.select(m, source, trigger, tBits))
              inc i
            else:
              i += 1 shl size

type Reach[S, T, G, E] = object
  seen: bool
  parent: S
  depth: int ## Total `hopWeight` of the path from `start`.
  hop: FsmPathHop[S, T, G, E]

func hopCost[S, T, G](trigger: T, facts: set[G], target: S): int =
  ## Weight one hop charges against `FsmMaxReportHops`, based on its full text
  ## and the bitset bytes `facts` occupies in an erased model (`modelHopCost`).
  var factBytes = 0
  when G isnot FsmNoGuard:
    for guard in setMembers(facts):
      factBytes = (system.ord(guard) - system.ord(system.low(G))) div 8
  let text = texts.hopText(
    texts.nameOf(trigger), texts.setNames(facts), texts.nameOf(target)
  )
  texts.hopWeight(system.len(text) + factBytes)

func search[S, T, G, E](
    m: FsmMachine[S, T, G, E],
    start: S,
    includeAmbient: bool,
    globalValid: bool,
    skipped: array[S, set[T]],
    satHit: var array[S, set[T]],
): array[S, Reach[S, T, G, E]] =
  var visits: array[S, Reach[S, T, G, E]]
  visits[start].seen = true
  visits[start].depth = system.len(texts.nameOf(start)) div hopUnit
  var queue: seq[S]
  system.add(queue, start)
  var head = 0
  while head < system.len(queue):
    let state = queue[head]
    inc head
    if fsm_core.isFinal(m, state):
      continue
    let trigSet =
      if includeAmbient:
        fsm_core.accepts(m, state)
      else:
        fsm_core.triggers(m, state)
    for trigger in setMembers(trigSet):
      if has(skipped[state], trigger) or has(satHit[state], trigger):
        continue
      var freshTargets: set[S]
      var satExceeded = false
      for (facts, rank) in fsm_verification.tryOutcomes(
        m, state, trigger, globalValid, satExceeded
      ):
        if rank < 0:
          continue
        let arrow = fsm_core.transitions(m, state)[rank]
        if not visits[arrow.target].seen:
          visits[arrow.target] = Reach[S, T, G, E](
            seen: true,
            parent: state,
            depth:
              visits[state].depth +
              fsm_verification.hopCost(trigger, facts, arrow.target),
            hop: FsmPathHop[S, T, G, E](
              transition: arrow, rank: rank, trigger: trigger, facts: facts
            ),
          )
          system.incl(freshTargets, arrow.target)
          system.add(queue, arrow.target)
        elif has(freshTargets, arrow.target) and
            system.card(facts) < system.card(visits[arrow.target].hop.facts):
          visits[arrow.target].hop = FsmPathHop[S, T, G, E](
            transition: arrow, rank: rank, trigger: trigger, facts: facts
          )
          visits[arrow.target].depth =
            visits[state].depth +
            fsm_verification.hopCost(trigger, facts, arrow.target)
      if satExceeded:
        system.incl(satHit[state], trigger)
  visits

func searchPublic[S, T, G, E](
    m: FsmMachine[S, T, G, E], start: S, includeAmbient: bool
): array[S, Reach[S, T, G, E]] =
  var visits: array[S, Reach[S, T, G, E]]
  visits[start].seen = true
  var queue: seq[S]
  system.add(queue, start)
  var head = 0
  while head < system.len(queue):
    let state = queue[head]
    inc head
    if fsm_core.isFinal(m, state):
      continue
    let trigSet =
      if includeAmbient:
        fsm_core.accepts(m, state)
      else:
        fsm_core.triggers(m, state)
    for trigger in setMembers(trigSet):
      var freshTargets: set[S]
      for (facts, rank) in fsm_verification.outcomes(m, state, trigger):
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
          system.incl(freshTargets, arrow.target)
          system.add(queue, arrow.target)
        elif has(freshTargets, arrow.target) and
            system.card(facts) < system.card(visits[arrow.target].hop.facts):
          visits[arrow.target].hop = FsmPathHop[S, T, G, E](
            transition: arrow, rank: rank, trigger: trigger, facts: facts
          )
  visits

func reachable*[S, T, G, E](
    m: FsmMachine[S, T, G, E], start: S, includeAmbient = true
): set[S] =
  ## All states reachable from `start`. Raises `AssertionDefect` at the limits of
  ## `outcomes`, which `verify` reports as findings.
  let visits = fsm_verification.searchPublic(m, start, includeAmbient)
  for state in enumValues(S):
    if visits[state].seen:
      system.incl(result, state)

func reachable*[S, T, G, E](m: FsmMachine[S, T, G, E]): set[S] =
  ## All states reachable from `m.initial`. Raises `AssertionDefect` at the limits
  ## of `outcomes`, which `verify` reports as findings.
  fsm_verification.reachable(m, m.initial)

func pathTo[S, T, G, E](
    visits: array[S, Reach[S, T, G, E]], start, state: S
): seq[FsmPathHop[S, T, G, E]] =
  var at = state
  while system.ord(at) != system.ord(start) and visits[at].seen:
    system.add(result, visits[at].hop)
    at = visits[at].parent
  for i in 0 ..< system.len(result) div 2:
    system.swap(result[i], result[system.high(result) - i])

func takePath[S, T, G, E](
    visits: array[S, Reach[S, T, G, E]], start, state: S,
    hopsLeft: var int, omitted: var bool,
): seq[FsmPathHop[S, T, G, E]] =
  omitted = false
  if system.ord(state) == system.ord(start) or not visits[state].seen:
    return
  let need = visits[state].depth
  if need <= hopsLeft:
    hopsLeft -= need
    result = fsm_verification.pathTo(visits, start, state)
  else:
    omitted = true

func path*[S, T, G, E](
    m: FsmMachine[S, T, G, E], start, target: S
): Option[seq[FsmPathHop[S, T, G, E]]] =
  ## Shortest path from `start` to `target`, or `none` if unreachable. Raises
  ## `AssertionDefect` at the limits of `outcomes`, which `verify` reports as findings.
  let visits = fsm_verification.searchPublic(m, start, includeAmbient = true)
  if not visits[target].seen:
    return options.none(seq[FsmPathHop[S, T, G, E]])
  options.some(fsm_verification.pathTo(visits, start, target))

func path*[S, T, G, E](
    m: FsmMachine[S, T, G, E], target: S
): Option[seq[FsmPathHop[S, T, G, E]]] =
  ## Shortest path from `m.initial` to `target`. Raises `AssertionDefect` at the
  ## limits of `outcomes`, which `verify` reports as findings.
  fsm_verification.path(m, m.initial, target)

func tryIsPossible[S, T, G, E](
    m: FsmMachine[S, T, G, E], arrow: FsmTransition[S, T, G, E], globalValid: bool
): SatOutcome =
  when G is FsmNoGuard:
    satPossible
  else:
    if not globalValid:
      return satImpossible
    if not setEmpty(setInter(arrow.guards, arrow.negated)):
      return satImpossible
    constraints.trySolveRestricted(
      m.exclusives, m.exhaustives, m.implications, arrow.guards, arrow.negated
    )

func shadowCauses[S, T, G, E](
    arrows: seq[FsmTransition[S, T, G, E]], rank: int, hidden: set[T]
): seq[tuple[triggers: set[T], earlier: int]] =
  ## Splits `hidden`, the triggers on which transition `rank` never fires, by
  ## what covers them. First each single earlier transition whose guards are a
  ## part of the guards of the transition takes the triggers that it covers
  ## (`earlier` is its rank), which matches intuition. A combination of earlier
  ## transitions and guard constraints covers what is left (`earlier` is `-1`).
  if setEmpty(hidden):
    return
  let arrow = arrows[rank]
  var reported: set[T]
  for before in 0 ..< rank:
    if isPartOf(arrows[before].guards, arrow.guards) and
        isPartOf(arrows[before].negated, arrow.negated):
      let covered = setDiff(setInter(hidden, arrows[before].triggers), reported)
      if not setEmpty(covered):
        reported = setUnion(reported, covered)
        system.add(result, (covered, before))
  let combined = setDiff(hidden, reported)
  if not setEmpty(combined):
    system.add(result, (combined, -1))

func verify*[S, T, G, E](m: FsmMachine[S, T, G, E]): seq[FsmFinding[S, T, G, E]] =
  ## Checks `m` against all structural rules and returns any findings.
  ## Never raises on guard or SAT solver bounds; reports `TooManyGuards` or
  ## `SatLimitExceeded` instead.
  var globalValid = true
  when G isnot FsmNoGuard:
    if fsm_core.hasConstraints(m):
      case fsm_verification.tryValidFacts(
        m, system.default(set[G]), system.default(set[G])
      )
      of satImpossible:
        globalValid = false
        system.add(
          result,
          FsmFinding[S, T, G, E](
            kind: FsmFindingKind.Impossible, state: m.initial, rank: -1
          ),
        )
      of satTooLarge:
        system.add(
          result,
          FsmFinding[S, T, G, E](
            kind: FsmFindingKind.SatLimitExceeded, state: m.initial, rank: -1
          ),
        )
        return
      of satPossible:
        discard

  var tooMany: array[S, set[T]]
  var incomplete = false
  for state in enumValues(S):
    var seenTriggers = fsm_core.accepts(m, state)
    for arrow in system.items(fsm_core.transitions(m, state)):
      seenTriggers = setUnion(seenTriggers, arrow.triggers)
    for trigger in setMembers(seenTriggers):
      if system.card(fsm_core.guardsOf(m, state, trigger)) > FsmMaxCandidateGuards:
        system.incl(tooMany[state], trigger)
        incomplete = true

  var satHit: array[S, set[T]]
  let visits = fsm_verification.search(
    m, m.initial, includeAmbient = true, globalValid, tooMany, satHit
  )
  for state in enumValues(S):
    if not setEmpty(satHit[state]):
      incomplete = true

  var reached: set[S]
  for state in enumValues(S):
    if visits[state].seen:
      system.incl(reached, state)
  var hopsLeft = FsmMaxReportHops
  template found(k: FsmFindingKind, at: S): FsmFinding[S, T, G, E] =
    var omitted = false
    let path = fsm_verification.takePath(visits, m.initial, at, hopsLeft, omitted)
    FsmFinding[S, T, G, E](
      kind: k, state: at, rank: -1, path: path, pathOmitted: omitted
    )

  var movers: set[S]
  var sources: array[S, seq[S]]
  let named = fsm_core.states(m)
  for state in enumValues(S):
    for trigger in setMembers(tooMany[state]):
      var finding = found(FsmFindingKind.TooManyGuards, state)
      finding.triggers = {trigger}
      system.add(result, finding)
    if not incomplete and has(named, state) and not has(reached, state):
      var finding = found(FsmFindingKind.Unreachable, state)
      for rank in 0 ..< system.len(fsm_core.transitions(m, state)):
        system.add(finding.origins, fsm_core.origin(m, state, rank))
      system.add(result, finding)
    if fsm_core.isFinal(m, state):
      # A final state accepts no event, so a trigger that `triggers` or a
      # per-state `ambient` declares on it has no effect.
      var declaredOnFinal = fsm_core.declaredAmbient(m, state)
      if fsm_core.isDeclared(m, state):
        declaredOnFinal = setUnion(declaredOnFinal, fsm_core.triggers(m, state))
      if not setEmpty(declaredOnFinal):
        var finding = found(FsmFindingKind.FinalTriggers, state)
        finding.triggers = declaredOnFinal
        system.add(result, finding)

    let arrows = fsm_core.transitions(m, state)
    var won = system.newSeq[set[T]](system.len(arrows))
    var seenTriggers =
      if has(reached, state) and not fsm_core.isFinal(m, state):
        fsm_core.accepts(m, state)
      else:
        system.default(set[T])
    for arrow in system.items(arrows):
      seenTriggers = setUnion(seenTriggers, arrow.triggers)
    var widestGap: array[T, tuple[found: bool, card: int, facts: set[G]]]
    for trigger in setMembers(seenTriggers):
      if has(tooMany[state], trigger) or has(satHit[state], trigger):
        continue
      var satExceeded = false
      let checkUnhandled =
        has(reached, state) and not fsm_core.isFinal(m, state) and
        has(fsm_core.accepts(m, state), trigger)
      for (facts, rank) in fsm_verification.tryOutcomes(
        m, state, trigger, globalValid, satExceeded
      ):
        if rank >= 0:
          system.incl(won[rank], trigger)
        elif checkUnhandled:
          let c = system.card(facts)
          if not widestGap[trigger].found or c > widestGap[trigger].card:
            widestGap[trigger] = (true, c, facts)
      if satExceeded:
        system.incl(satHit[state], trigger)
        incomplete = true
    for trigger in setMembers(satHit[state]):
      var finding = found(FsmFindingKind.SatLimitExceeded, state)
      finding.triggers = {trigger}
      system.add(result, finding)
    if has(reached, state) and not fsm_core.isFinal(m, state):
      for trigger in setMembers(fsm_core.accepts(m, state)):
        if not has(tooMany[state], trigger) and not has(satHit[state], trigger) and
            widestGap[trigger].found:
          var finding = found(FsmFindingKind.Unhandled, state)
          finding.triggers = {trigger}
          finding.facts = widestGap[trigger].facts
          system.add(result, finding)

    let localTrigs = fsm_core.triggers(m, state)
    let skippedTrigs = setUnion(tooMany[state], satHit[state])
    for rank, arrow in system.pairs(arrows):
      if not setEmpty(setInter(won[rank], localTrigs)):
        system.incl(movers, state)
        system.add(sources[arrow.target], state)
      template about(k: FsmFindingKind): FsmFinding[S, T, G, E] =
        var finding = found(k, state)
        finding.rank = rank
        finding.transition = arrow
        finding.origin = fsm_core.origin(m, state, rank)
        finding

      if setEmpty(arrow.triggers):
        system.add(result, about(FsmFindingKind.Empty))
      else:
        case fsm_verification.tryIsPossible(m, arrow, globalValid)
        of satImpossible:
          system.add(result, about(FsmFindingKind.Impossible))
        of satTooLarge:
          incomplete = true
          system.add(result, about(FsmFindingKind.SatLimitExceeded))
        of satPossible:
          let checkable = setDiff(arrow.triggers, skippedTrigs)
          for (triggers, earlier) in system.items(
            fsm_verification.shadowCauses(arrows, rank, setDiff(checkable, won[rank]))
          ):
            var finding = about(FsmFindingKind.Shadowed)
            finding.triggers = triggers
            if earlier >= 0:
              finding.earlier = fsm_core.origin(m, state, earlier)
            system.add(result, finding)
      if fsm_core.isDeclared(m, state):
        let undeclared = setDiff(arrow.triggers, fsm_core.accepts(m, state))
        if not setEmpty(undeclared):
          var finding = about(FsmFindingKind.Undeclared)
          finding.triggers = undeclared
          system.add(result, finding)
      if fsm_core.isFinal(m, state):
        system.add(result, about(FsmFindingKind.FinalExit))

  if incomplete:
    # Remove any Unreachable findings that may have been emitted before a later
    # state hit `SatLimitExceeded`.
    var filtered: seq[FsmFinding[S, T, G, E]]
    for f in system.items(result):
      if f.kind != FsmFindingKind.Unreachable:
        system.add(filtered, f)
    return filtered

  var finishing = m.final
  if not setEmpty(m.final):
    var queue: seq[S]
    for state in setMembers(m.final):
      system.add(queue, state)
    var head = 0
    while head < system.len(queue):
      for source in system.items(sources[queue[head]]):
        if not has(finishing, source):
          system.incl(finishing, source)
          system.add(queue, source)
      inc head
  for state in enumValues(S):
    if not has(reached, state) or fsm_core.isFinal(m, state):
      continue
    if setEmpty(m.final):
      if not has(movers, state):
        system.add(result, found(FsmFindingKind.DeadEnd, state))
    elif not has(finishing, state):
      system.add(result, found(FsmFindingKind.Trap, state))

func `$`*[S, T, G, E](hop: FsmPathHop[S, T, G, E]): string =
  texts.nameOf(hop.transition.source) &
    texts.hopText(
      texts.nameOf(hop.trigger),
      texts.setNames(hop.facts),
      texts.nameOf(hop.transition.target),
    )

func pathOf[S, T, G, E](finding: FsmFinding[S, T, G, E]): string =
  ## The witness path of `finding` as text, its state when the path is empty at
  ## the initial state, or the omitted-path notice when the hop budget ran out.
  if finding.pathOmitted:
    return omittedPathText
  if system.len(finding.path) == 0:
    return texts.nameOf(finding.state)
  result = texts.nameOf(finding.path[0].transition.source)
  for hop in system.items(finding.path):
    result &= texts.hopText(
      texts.nameOf(hop.trigger),
      texts.setNames(hop.facts),
      texts.nameOf(hop.transition.target),
    )

func `$`*[S, T, G, E](finding: FsmFinding[S, T, G, E]): string =
  ## Human-readable one-line description of `finding`.
  # A finding with `rank < 0` carries no transition; formatting its zero-init
  # `transition` would pass ordinal 0 to `$` even on non-0-based enums.
  let arrow =
    if finding.rank >= 0:
      "`" & fsm_render.`$`(finding.transition) & "`"
    else:
      ""
  let place = texts.originPrefix(finding.origin)
  let state = texts.nameOf(finding.state)
  case finding.kind
  of FsmFindingKind.Unhandled:
    var trigger = ""
    for it in setMembers(finding.triggers):
      trigger = texts.nameOf(it)
    unhandledText(
      state, trigger, texts.bracedSet(finding.facts), fsm_verification.pathOf(finding)
    )
  of FsmFindingKind.Impossible:
    if finding.rank < 0:
      contradictionText
    else:
      impossibleText(place, arrow)
  of FsmFindingKind.Shadowed:
    shadowedText(
      place, arrow, texts.bracedSet(finding.triggers), texts.originText(finding.earlier)
    )
  of FsmFindingKind.Empty:
    emptyText(place, arrow)
  of FsmFindingKind.Undeclared:
    undeclaredText(place, arrow, texts.bracedSet(finding.triggers), state)
  of FsmFindingKind.Unreachable:
    unreachableText(state, finding.origins)
  of FsmFindingKind.FinalExit:
    finalExitText(place, arrow, state)
  of FsmFindingKind.FinalTriggers:
    finalTriggersText(state, texts.bracedSet(finding.triggers))
  of FsmFindingKind.Trap:
    trapText(state, fsm_verification.pathOf(finding))
  of FsmFindingKind.DeadEnd:
    deadEndText(state, fsm_verification.pathOf(finding))
  of FsmFindingKind.TooManyGuards:
    var trigger = ""
    for it in setMembers(finding.triggers):
      trigger = texts.nameOf(it)
    tooManyGuardsText(state, trigger)
  of FsmFindingKind.SatLimitExceeded:
    if finding.rank >= 0:
      satLimitFindingText(place & arrow)
    elif not setEmpty(finding.triggers):
      var trigger = ""
      for it in setMembers(finding.triggers):
        trigger = texts.nameOf(it)
      satLimitFindingText("state " & state & " on trigger " & trigger)
    else:
      satLimitFindingText("")

func `$`*[S, T, G, E](findings: seq[FsmFinding[S, T, G, E]]): string =
  var lines: seq[string]
  for finding in system.items(findings):
    system.add(lines, fsm_verification.`$`(finding))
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

iterator tryModelOutcomes(
    m: FsmModel, state, trigger: int, globalValid: bool, satExceeded: var bool
): tuple[facts: FsmBits, rank: int] =
  ## Total twin of `tryOutcomes`: `(facts, rank)` for every satisfiable subset
  ## of candidate guards of `(state, trigger)`. Sets `satExceeded` on SAT limit.
  if globalValid:
    let guardBits = guardsOn(m, state, trigger)
    if guardBits.isEmpty:
      yield (FsmBits(), selectTransition(m, state, trigger, FsmBits()))
    else:
      let guards = guardBits.members()
      let rc =
        if m.hasConstraints:
          restrictedClauses(m.exclusives, m.exhaustives, m.implications, guardBits)
        else:
          RestrictedConstraints[FsmBits, int]()
      if rc.isEmpty:
        var holding: FsmBits
        yield (holding, selectTransition(m, state, trigger, holding))
        for flip in grayFlips(guards.len):
          let g = guards[flip]
          if g in holding:
            holding.excl(g)
          else:
            holding.incl(g)
          yield (holding, selectTransition(m, state, trigger, holding))
      else:
        let n = guards.len
        let total = 1 shl n
        var i = 0
        while i < total:
          let code = i xor (i shr 1)
          var size = if i == 0: n else: countTrailingZeroBits(i)
          var holding, failing: FsmBits
          for b in size ..< n:
            if ((code shr b) and 1) != 0:
              holding.incl(guards[b])
            else:
              failing.incl(guards[b])
          var outcome =
            if size == n: satPossible
            else: trySolveClauseSet(rc, holding, failing)
          if outcome == satTooLarge:
            satExceeded = true
            break
          while outcome == satPossible and size > 0:
            dec size
            if ((code shr size) and 1) != 0:
              holding.incl(guards[size])
            else:
              failing.incl(guards[size])
            outcome = trySolveClauseSet(rc, holding, failing)
            if outcome == satTooLarge:
              satExceeded = true
              break
          if satExceeded:
            break
          if outcome == satPossible:
            yield (holding, selectTransition(m, state, trigger, holding))
            inc i
          else:
            i += 1 shl size

func modelStates(m: FsmModel): FsmBits =
  result.incl(m.initial)
  result = result + m.final + m.declared + m.ambientDeclared
  for group in m.groups:
    result = result + group.states
  for s in 0 ..< m.states.len:
    if m.transitions[s].len > 0 or m.entries[s].len > 0 or m.exits[s].len > 0 or
        not m.stateTriggers[s].isEmpty or not m.ambient[s].isEmpty:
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

func modelPathText(
    m: FsmModel, state: int, path: seq[FsmModelPathHop], omitted: bool
): string =
  if omitted:
    return omittedPathText
  if path.len == 0:
    return m.states[state]
  result = m.states[path[0].source]
  for hop in path:
    result &=
      hopText(m.triggers[hop.trigger], m.guards.names(hop.facts), m.states[hop.target])

type ModelReach = object
  ## What a breadth-first search from the initial state reached. `parent`,
  ## `depth`, and `hops` hold a value only for a seen state other than initial.
  seen: seq[bool]
  parent: seq[int]
  depth: seq[int]
  hops: seq[FsmModelPathHop]

func modelHopCost(m: FsmModel, hop: FsmModelPathHop): int =
  ## Twin of `hopCost` for erased models. Each hop stores its own copy of
  ## `facts`, whose `FsmBits` backing storage scales with the highest holding id.
  var factBytes = 0
  for guard in hop.facts:
    factBytes = guard div 8
  let text =
    hopText(m.triggers[hop.trigger], m.guards.names(hop.facts), m.states[hop.target])
  hopWeight(text.len + factBytes)

func modelSearch(
    m: FsmModel, globalValid: bool, skipped: openArray[FsmBits], satHit: var seq[FsmBits]
): ModelReach =
  ## The twin of `search` with ambient triggers. The hop into a state is the
  ## first one found, or one of the same trigger with fewer facts.
  let n = m.states.len
  result.seen = newSeq[bool](n)
  result.parent = newSeq[int](n)
  result.depth = newSeq[int](n)
  result.hops = newSeq[FsmModelPathHop](n)
  result.seen[m.initial] = true
  result.depth[m.initial] = m.states[m.initial].len div hopUnit
  var queue = @[m.initial]
  var head = 0
  while head < queue.len:
    let state = queue[head]
    inc head
    if state in m.final:
      continue
    for trigger in modelAccepts(m, state):
      if trigger in skipped[state] or trigger in satHit[state]:
        continue
      var freshTargets: FsmBits
      var satExceeded = false
      for (facts, rank) in tryModelOutcomes(m, state, trigger, globalValid, satExceeded):
        if rank < 0:
          continue
        let target = m.transitions[state][rank].target
        let hop = FsmModelPathHop(
          source: state, target: target, rank: rank, trigger: trigger, facts: facts
        )
        if not result.seen[target]:
          result.seen[target] = true
          result.parent[target] = state
          result.depth[target] = result.depth[state] + modelHopCost(m, hop)
          result.hops[target] = hop
          freshTargets.incl(target)
          queue.add(target)
        elif target in freshTargets and facts.card < result.hops[target].facts.card:
          result.hops[target] = hop
          result.depth[target] = result.depth[state] + modelHopCost(m, hop)
      if satExceeded:
        satHit[state].incl(trigger)

func modelPathTo(reach: ModelReach, start, state: int): seq[FsmModelPathHop] =
  var at = state
  while at != start and reach.seen[at]:
    result.add(reach.hops[at])
    at = reach.parent[at]
  for i in 0 ..< system.len(result) div 2:
    system.swap(result[i], result[system.high(result) - i])

func takeModelPath(
    reach: ModelReach, start, state: int, hopsLeft: var int, omitted: var bool
): seq[FsmModelPathHop] =
  ## The twin of `takePath`.
  omitted = false
  if state == start or not reach.seen[state]:
    return
  let need = reach.depth[state]
  if need <= hopsLeft:
    hopsLeft -= need
    result = reach.modelPathTo(start, state)
  else:
    omitted = true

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

func verify*(m: FsmModel): seq[FsmModelFinding] =
  ## Runs all structural verification checks directly on a type-erased
  ## `FsmModel` (including any composed `toModel(product)`).
  ## Never raises on guard or SAT solver bounds; reports `TooManyGuards` or
  ## `SatLimitExceeded` instead.
  validateModel(m)
  var globalValid = true
  if m.hasConstraints:
    case m.constraintOutcome
    of satImpossible:
      globalValid = false
      result.add(
        FsmModelFinding(
          kind: FsmFindingKind.Impossible,
          state: m.initial,
          rank: -1,
          text: contradictionText,
        )
      )
    of satTooLarge:
      result.add(
        FsmModelFinding(
          kind: FsmFindingKind.SatLimitExceeded,
          state: m.initial,
          rank: -1,
          text: satLimitFindingText(""),
        )
      )
      return
    of satPossible:
      discard

  let n = m.states.len
  var tooMany = newSeq[FsmBits](n)
  var incomplete = false
  for state in 0 ..< n:
    var seenTriggers = modelAccepts(m, state)
    for tr in m.transitions[state]:
      seenTriggers = seenTriggers + tr.triggers
    for trigger in seenTriggers:
      if guardsOn(m, state, trigger).card > FsmMaxCandidateGuards:
        tooMany[state].incl(trigger)
        incomplete = true

  var satHit = newSeq[FsmBits](n)
  let reach = modelSearch(m, globalValid, tooMany, satHit)
  for state in 0 ..< n:
    if not satHit[state].isEmpty:
      incomplete = true

  let named = modelStates(m)
  var movers: FsmBits
  var sources = newSeq[seq[int]](n)
  var hopsLeft = FsmMaxReportHops

  for state in 0 ..< n:
    let name = m.states[state]
    template found(k: FsmFindingKind, message: string): FsmModelFinding =
      var omitted = false
      let path = reach.takeModelPath(m.initial, state, hopsLeft, omitted)
      FsmModelFinding(
        kind: k, state: state, rank: -1, path: path, pathOmitted: omitted, text: message
      )

    for trigger in tooMany[state]:
      var finding = found(
        FsmFindingKind.TooManyGuards, tooManyGuardsText(name, m.triggers[trigger])
      )
      finding.triggers = toBits([trigger])
      result.add(finding)

    if not incomplete and state in named and not reach.seen[state]:
      var origins: seq[FsmCodeOrigin]
      for tr in m.transitions[state]:
        origins.add(tr.origin)
      var finding = found(FsmFindingKind.Unreachable, unreachableText(name, origins))
      finding.origins = origins
      result.add(finding)

    var declaredOnFinal: FsmBits
    if state in m.final:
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
      result.add(finding)

    let arrows = m.transitions[state]
    var won = newSeq[FsmBits](arrows.len)
    var seenTriggers =
      if reach.seen[state] and state notin m.final: modelAccepts(m, state)
      else: FsmBits()
    for tr in arrows:
      seenTriggers = seenTriggers + tr.triggers

    let accepted = modelAccepts(m, state)
    var gapFound: FsmBits
    var gapCard: seq[int]
    var gapFacts: seq[FsmBits]
    if reach.seen[state] and state notin m.final:
      gapCard = newSeq[int](m.triggers.len)
      gapFacts = newSeq[FsmBits](m.triggers.len)
      for i in 0 ..< gapCard.len:
        gapCard[i] = -1

    for trigger in seenTriggers:
      if trigger in tooMany[state] or trigger in satHit[state]:
        continue
      var satExceeded = false
      let checkUnhandled =
        reach.seen[state] and state notin m.final and trigger in accepted
      for (facts, rank) in tryModelOutcomes(m, state, trigger, globalValid, satExceeded):
        if rank >= 0:
          won[rank].incl(trigger)
        elif checkUnhandled:
          let c = facts.card
          if c > gapCard[trigger]:
            gapFound.incl(trigger)
            gapCard[trigger] = c
            gapFacts[trigger] = facts
      if satExceeded:
        satHit[state].incl(trigger)
        incomplete = true

    for trigger in satHit[state]:
      var finding = found(
        FsmFindingKind.SatLimitExceeded,
        satLimitFindingText("state " & name & " on trigger " & m.triggers[trigger]),
      )
      finding.triggers = toBits([trigger])
      result.add(finding)

    if reach.seen[state] and state notin m.final:
      for trigger in accepted:
        if trigger notin tooMany[state] and trigger notin satHit[state] and
            trigger in gapFound:
          var omitted = false
          let path = reach.takeModelPath(m.initial, state, hopsLeft, omitted)
          var finding = FsmModelFinding(
            kind: FsmFindingKind.Unhandled,
            state: state,
            rank: -1,
            path: path,
            pathOmitted: omitted,
            text: unhandledText(
              name,
              m.triggers[trigger],
              braced(m.guards.names(gapFacts[trigger])),
              modelPathText(m, state, path, omitted),
            ),
          )
          finding.triggers = toBits([trigger])
          finding.facts = gapFacts[trigger]
          result.add(finding)

    let localTrigs = m.stateTriggers[state]
    let skippedTrigs = tooMany[state] + satHit[state]
    for rank, tr in arrows:
      if not (won[rank] * localTrigs).isEmpty:
        movers.incl(state)
        sources[tr.target].add(state)
      template about(k: FsmFindingKind, message: string): FsmModelFinding =
        var omitted = false
        let path = reach.takeModelPath(m.initial, state, hopsLeft, omitted)
        FsmModelFinding(
          kind: k,
          state: state,
          rank: rank,
          origin: tr.origin,
          path: path,
          pathOmitted: omitted,
          text: message,
        )

      template arrowStr(): string =
        "`" & m.arrowText(state, tr) & "`"

      template placeStr(): string =
        originPrefix(tr.origin)

      if tr.triggers.isEmpty:
        result.add(about(FsmFindingKind.Empty, emptyText(placeStr(), arrowStr())))
      else:
        let trSat =
          if not globalValid:
            satImpossible
          else:
            trySolveRestricted(
              m.exclusives,
              m.exhaustives,
              m.implications,
              toBits(tr.guards),
              toBits(tr.negated),
            )
        case trSat
        of satImpossible:
          result.add(
            about(FsmFindingKind.Impossible, impossibleText(placeStr(), arrowStr()))
          )
        of satTooLarge:
          incomplete = true
          result.add(
            about(
              FsmFindingKind.SatLimitExceeded,
              satLimitFindingText(placeStr() & arrowStr()),
            )
          )
        of satPossible:
          let checkable = tr.triggers - skippedTrigs
          for (triggers, earlier) in modelShadowCauses(arrows, rank, checkable - won[rank]):
            let earlierOrigin =
              if earlier >= 0: arrows[earlier].origin
              else: FsmCodeOrigin()
            var finding = about(
              FsmFindingKind.Shadowed,
              shadowedText(
                placeStr(),
                arrowStr(),
                braced(m.triggers.names(triggers)),
                originText(earlierOrigin),
              ),
            )
            finding.triggers = triggers
            finding.earlier = earlierOrigin
            result.add(finding)
      # The accepted triggers alone decide `Undeclared` on a model (hand-built
      # models may omit `declared`).
      let undeclared = tr.triggers - accepted
      if not undeclared.isEmpty:
        var finding = about(
          FsmFindingKind.Undeclared,
          undeclaredText(
            placeStr(), arrowStr(), braced(m.triggers.names(undeclared)), name
          ),
        )
        finding.triggers = undeclared
        result.add(finding)
      if state in m.final:
        result.add(
          about(FsmFindingKind.FinalExit, finalExitText(placeStr(), arrowStr(), name))
        )

  if incomplete:
    var filtered: seq[FsmModelFinding]
    for f in result:
      if f.kind != FsmFindingKind.Unreachable:
        filtered.add(f)
    return filtered

  var finishing = m.final
  if not m.final.isEmpty:
    var queue = m.final.members()
    var head = 0
    while head < queue.len:
      for source in sources[queue[head]]:
        if source notin finishing:
          finishing.incl(source)
          queue.add(source)
      inc head

  for state in 0 ..< n:
    if not reach.seen[state] or state in m.final:
      continue
    template found(k: FsmFindingKind, textOf: untyped): FsmModelFinding =
      var omitted = false
      let path = reach.takeModelPath(m.initial, state, hopsLeft, omitted)
      FsmModelFinding(
        kind: k,
        state: state,
        rank: -1,
        path: path,
        pathOmitted: omitted,
        text: textOf(m.states[state], modelPathText(m, state, path, omitted)),
      )

    if m.final.isEmpty and not m.expectFinal:
      if state notin movers:
        result.add(found(FsmFindingKind.DeadEnd, deadEndText))
    elif state notin finishing:
      result.add(found(FsmFindingKind.Trap, trapText))

macro stopCompile(message: static string, place: untyped) =
  error(message, place)

template verified*[S, T, G, E](m: FsmMachine[S, T, G, E]): untyped =
  ## Verifies constant machine `m` at compile time, failing compilation with
  ## all findings if any rule is violated.
  const machine = m
  const findings = fsm_verification.verify(machine)
  when system.len(findings) == 1:
    stopCompile(
      "machine verification failed (1 finding):\n" & fsm_verification.`$`(findings), m
    )
  elif system.len(findings) > 1:
    stopCompile(
      "machine verification failed (" & $system.len(findings) & " findings):\n" &
        fsm_verification.`$`(findings),
      m,
    )
  machine
