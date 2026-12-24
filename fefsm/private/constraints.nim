## Generic guard-constraint SAT solver (unit propagation + iterative DPLL
## branching over unsatisfied `exhaustive` clauses). Shared by `FsmMachine`
## (`set[G]`) in `fefsm/fsm_core` and `FsmModel` (`FsmBits`) in
## `fefsm/fsm_erasure`.
##
## Invariants:
## * An `exclusive` clause has at most one guard that holds, an `exhaustive`
##   clause has at least one, and `(a, b)` of `implications` says that `b` holds
##   when `a` holds. `oneOf` is one clause in both lists.
## * A guard that no constraint names is free, so the solver leaves it out.
## * Only `exhaustive` clauses make a branch. With each of them satisfied, all
##   open guards can be false: that breaks no other constraint.
## * Branching uses an explicit heap stack rather than recursion so deep `oneOf`
##   chains (e.g., high `occurrences` in composed products) never hit native
##   stack limits or Nim's 2,000-frame VM call-depth cap.
## * The search stops after `FsmMaxSatNodes` nodes. `trySolveGuardConstraints`
##   tells so, and `solveGuardConstraints` raises `AssertionDefect`.
## * `restrictedClauses` extracts only the connected component of clauses that
##   share guards with a seed set so callers that already verified global
##   satisfiability once never re-solve unrelated parts' constraints.

{.push raises: [].}

import ./subsets

const FsmMaxSatNodes* = 65_536
  ## Upper bound on DPLL search nodes in `solveGuardConstraints` to prevent
  ## exponential compile-time hangs on large synthetic SAT constraint sets.

const satLimitText* =
  "guard constraint solver exceeded FsmMaxSatNodes (" & $FsmMaxSatNodes &
  ") search nodes; simplify exhaustive guard constraints"

type
  SatOutcome* = enum
    satImpossible ## No assignment satisfies the constraints.
    satPossible
    satTooLarge ## The search reached `FsmMaxSatNodes` with no answer.

  RestrictedConstraints*[SetT, ElemT] = object
    ## Subset of guard constraints connected to a candidate guard set.
    exclusives*: seq[SetT]
    exhaustives*: seq[SetT]
    implications*: seq[(ElemT, ElemT)]
    constrained*: SetT

# The solver tests `card == 0` / `card > 0` rather than `isEmpty` via `mixin`,
# because `system` provides `card` for `set[G]` while caller modules may define
# their own generic `isEmpty[T](s: set[T])`.

func isEmpty*[SetT, ElemT](rc: RestrictedConstraints[SetT, ElemT]): bool {.inline.} =
  system.len(rc.exclusives) == 0 and system.len(rc.exhaustives) == 0 and
    system.len(rc.implications) == 0

template isIn(value, s: untyped): bool =
  ## `value in s`, using `system.contains` for `set[G]` and `mixin contains` for `FsmBits`.
  mixin contains
  when typeof(s) is set:
    has(s, value)
  else:
    contains(s, value)

template addElem(s, value: untyped) =
  ## `s.incl(value)`, using `system.incl` for `set[G]` and `mixin incl` for `FsmBits`.
  mixin incl
  when typeof(s) is set:
    system.incl(s, value)
  else:
    incl(s, value)

template setCard(s: untyped): int =
  ## `s.card`, using `system.card` for `set[G]` and `mixin card` for `FsmBits`.
  mixin card
  when typeof(s) is set:
    system.card(s)
  else:
    card(s)

template fitsIn(a, b: untyped): bool =
  ## `a <= b`, using `system.<=` for `set[G]` and `mixin <=` for `FsmBits`.
  mixin `<=`
  when typeof(a) is set:
    isPartOf(a, b)
  else:
    a <= b

template unionOf(a, b: untyped): untyped =
  ## `a + b`, using `system.+` for `set[G]` and `mixin +` for `FsmBits`.
  mixin `+`
  when typeof(a) is set:
    setUnion(a, b)
  else:
    a + b

template diffOf(a, b: untyped): untyped =
  ## `a - b`, using `system.-` for `set[G]` and `mixin -` for `FsmBits`.
  mixin `-`
  when typeof(a) is set:
    setDiff(a, b)
  else:
    a - b

template interOf(a, b: untyped): untyped =
  ## `a * b`, using `system.*` for `set[G]` and `mixin *` for `FsmBits`.
  mixin `*`
  when typeof(a) is set:
    setInter(a, b)
  else:
    a * b

func closureOf[SetT, ElemT](
    exclusives, exhaustives: openArray[SetT],
    implications: openArray[(ElemT, ElemT)],
    seed: SetT,
): SetT =
  ## Transitive constraint closure of `seed` without heap allocation on `set[G]`.
  var closure = seed
  var changed = true
  while changed:
    changed = false
    for clause in system.items(exclusives):
      if setCard(interOf(clause, closure)) > 0 and not fitsIn(clause, closure):
        closure = unionOf(closure, clause)
        changed = true
    for clause in system.items(exhaustives):
      if setCard(interOf(clause, closure)) > 0 and not fitsIn(clause, closure):
        closure = unionOf(closure, clause)
        changed = true
    for (a, b) in system.items(implications):
      let hasA = isIn(a, closure)
      let hasB = isIn(b, closure)
      if hasA and not hasB:
        addElem(closure, b)
        changed = true
      elif hasB and not hasA:
        addElem(closure, a)
        changed = true
  closure

func restrictedClauses*[SetT, ElemT](
    exclusives, exhaustives: openArray[SetT],
    implications: openArray[(ElemT, ElemT)],
    seed: SetT,
): RestrictedConstraints[SetT, ElemT] =
  ## Computes the transitive constraint closure of `seed` and extracts only the
  ## clauses connected to `seed`. Clauses disjoint from the closure are
  ## independent and can be omitted once global satisfiability is established.
  if setCard(seed) == 0 or
      (system.len(exclusives) == 0 and system.len(exhaustives) == 0 and
        system.len(implications) == 0):
    return
  let closure = closureOf(exclusives, exhaustives, implications, seed)
  for clause in system.items(exclusives):
    if setCard(interOf(clause, closure)) > 0:
      system.add(result.exclusives, clause)
      result.constrained = unionOf(result.constrained, clause)
  for clause in system.items(exhaustives):
    if setCard(interOf(clause, closure)) > 0:
      system.add(result.exhaustives, clause)
      result.constrained = unionOf(result.constrained, clause)
  for (a, b) in system.items(implications):
    if isIn(a, closure) or isIn(b, closure):
      system.add(result.implications, (a, b))
      addElem(result.constrained, a)
      addElem(result.constrained, b)

func outsideClauses*[SetT, ElemT](
    exclusives, exhaustives: openArray[SetT],
    implications: openArray[(ElemT, ElemT)],
    inside: SetT,
): RestrictedConstraints[SetT, ElemT] =
  ## Extracts only the clauses completely disjoint from `inside` (the complement
  ## of a closed `restrictedClauses` component).
  for clause in system.items(exclusives):
    if setCard(interOf(clause, inside)) == 0:
      system.add(result.exclusives, clause)
      result.constrained = unionOf(result.constrained, clause)
  for clause in system.items(exhaustives):
    if setCard(interOf(clause, inside)) == 0:
      system.add(result.exhaustives, clause)
      result.constrained = unionOf(result.constrained, clause)
  for (a, b) in system.items(implications):
    if not isIn(a, inside) and not isIn(b, inside):
      system.add(result.implications, (a, b))
      addElem(result.constrained, a)
      addElem(result.constrained, b)

func solveIterative[SetT, ElemT](
    exclusives, exhaustives: openArray[SetT],
    implications: openArray[(ElemT, ElemT)],
    initHold, initFail, scope: SetT,
    restrictExhaustives: static bool = false,
): SatOutcome =
  ## Iterative DPLL search over an explicit heap stack, without recursion. It
  ## branches on open `exhaustive` clauses from left to right, narrowed clauses
  ## (those with at least one failing guard) first, and on the members of each
  ## clause in ascending order.
  ## When `restrictExhaustives` is true, non-empty `exhaustive` clauses disjoint
  ## from `scope` are skipped without allocating filtered clause seqs.
  mixin items
  type Frame = object
    holding, failing: SetT

  var stack: seq[Frame] # Lazily allocated only if an `exhaustive` clause branches.
  var holding = initHold
  var failing = initFail
  var nodesLeft = FsmMaxSatNodes
  while true:
    if nodesLeft <= 0:
      return satTooLarge
    dec nodesLeft

    var conflict = false
    var changed = true
    while changed:
      changed = false
      if setCard(interOf(holding, failing)) > 0:
        conflict = true
        break
      for (a, b) in system.items(implications):
        if isIn(a, holding) and not isIn(b, holding):
          addElem(holding, b)
          changed = true
        if isIn(b, failing) and not isIn(a, failing):
          addElem(failing, a)
          changed = true
      for clause in system.items(exclusives):
        let active = interOf(clause, holding)
        if setCard(active) > 1:
          conflict = true
          break
        if setCard(active) == 1:
          let rest = diffOf(clause, active)
          if not fitsIn(rest, failing):
            failing = unionOf(failing, rest)
            changed = true
      if conflict:
        break
      for clause in system.items(exhaustives):
        when restrictExhaustives:
          if setCard(interOf(clause, scope)) == 0 and setCard(clause) > 0:
            continue
        let remaining = diffOf(clause, failing)
        if setCard(remaining) == 0:
          conflict = true
          break
        if setCard(remaining) == 1 and not fitsIn(remaining, holding):
          holding = unionOf(holding, remaining)
          changed = true
      if conflict:
        break

    if not conflict and setCard(interOf(holding, failing)) == 0:
      # A clause narrowed by a fact or an earlier choice comes first: any conflict
      # there does not depend on untouched clauses, so the search does not repeat
      # that conflict under each combination of untouched choices.
      var narrowed = false
      for clause in system.items(exhaustives):
        when restrictExhaustives:
          if setCard(interOf(clause, scope)) == 0:
            continue
        if setCard(interOf(clause, holding)) == 0 and
            setCard(interOf(clause, failing)) > 0:
          narrowed = true
          break
      var branched = false
      for clause in system.items(exhaustives):
        when restrictExhaustives:
          if setCard(interOf(clause, scope)) == 0:
            continue
        if setCard(interOf(clause, holding)) == 0:
          if narrowed and setCard(interOf(clause, failing)) == 0:
            continue
          # Push branches in reverse so popping visits them in ascending member order.
          var choices: seq[ElemT]
          when SetT is set:
            for g in setMembers(diffOf(clause, failing)):
              system.add(choices, g)
          else:
            for g in diffOf(clause, failing):
              system.add(choices, g)
          if system.len(choices) == 0:
            branched = true
            break
          var prefixes = system.newSeq[SetT](system.len(choices))
          var failingBefore = failing
          for i, g in system.pairs(choices):
            prefixes[i] = failingBefore
            addElem(failingBefore, g)
          for i in countdown(system.high(choices), 0):
            var withGuard = holding
            addElem(withGuard, choices[i])
            system.add(stack, Frame(holding: withGuard, failing: prefixes[i]))
          branched = true
          break
      if not branched:
        return satPossible
    if system.len(stack) == 0:
      break
    let top = system.pop(stack)
    holding = top.holding
    failing = top.failing
  satImpossible

func trySolveClauseSet*[SetT, ElemT](
    rc: RestrictedConstraints[SetT, ElemT], mustTrue, mustFalse: SetT
): SatOutcome =
  ## Solves `mustTrue`/`mustFalse` against pre-filtered connected clauses `rc`.
  if setCard(interOf(mustTrue, mustFalse)) > 0:
    return satImpossible
  if constraints.isEmpty(rc):
    return satPossible
  solveIterative(
    rc.exclusives,
    rc.exhaustives,
    rc.implications,
    interOf(mustTrue, rc.constrained),
    interOf(mustFalse, rc.constrained),
    rc.constrained,
    restrictExhaustives = false,
  )

func trySolveRestricted*[SetT, ElemT](
    exclusives, exhaustives: openArray[SetT],
    implications: openArray[(ElemT, ElemT)],
    mustTrue, mustFalse: SetT,
): SatOutcome =
  ## Solves only the connected constraint component touching `mustTrue + mustFalse`
  ## without allocating filtered clause sequences.
  ## Assumes global constraint satisfiability holds (or is checked separately).
  if setCard(interOf(mustTrue, mustFalse)) > 0:
    return satImpossible
  let seed = unionOf(mustTrue, mustFalse)
  if setCard(seed) == 0 or
      (system.len(exclusives) == 0 and system.len(exhaustives) == 0 and
        system.len(implications) == 0):
    return satPossible
  solveIterative(
    exclusives,
    exhaustives,
    implications,
    mustTrue,
    mustFalse,
    closureOf(exclusives, exhaustives, implications, seed),
    restrictExhaustives = true,
  )

func trySolveGuardConstraints*[SetT, ElemT](
    exclusives, exhaustives: openArray[SetT],
    implications: openArray[(ElemT, ElemT)],
    mustTrue, mustFalse: SetT,
): SatOutcome =
  ## Whether assigning `mustTrue` guards true and `mustFalse` guards false can
  ## be extended to satisfy all `exclusives`, `exhaustives`, and
  ## `implications`.
  if setCard(interOf(mustTrue, mustFalse)) > 0:
    return satImpossible
  if system.len(exclusives) == 0 and system.len(exhaustives) == 0 and
      system.len(implications) == 0:
    return satPossible

  var constrained: SetT
  for clause in system.items(exclusives):
    constrained = unionOf(constrained, clause)
  for clause in system.items(exhaustives):
    constrained = unionOf(constrained, clause)
  for (a, b) in system.items(implications):
    addElem(constrained, a)
    addElem(constrained, b)

  solveIterative(
    exclusives,
    exhaustives,
    implications,
    interOf(mustTrue, constrained),
    interOf(mustFalse, constrained),
    constrained,
    restrictExhaustives = false,
  )

func solveGuardConstraints*[SetT, ElemT](
    exclusives, exhaustives: openArray[SetT],
    implications: openArray[(ElemT, ElemT)],
    mustTrue, mustFalse: SetT,
): bool =
  ## `trySolveGuardConstraints` for a caller that needs an answer: raises
  ## `AssertionDefect` when the search is too large.
  case trySolveGuardConstraints(
    exclusives, exhaustives, implications, mustTrue, mustFalse
  )
  of satImpossible:
    false
  of satPossible:
    true
  of satTooLarge:
    raiseAssert satLimitText
