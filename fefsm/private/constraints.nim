## Generic guard-constraint SAT solver (unit propagation + DPLL branching over
## unsatisfied `exhaustive` clauses). Shared by `FsmMachine` (`set[G]`) in
## `fefsm/fsm_core` and `FsmModel` (`FsmBits`) in `fefsm/fsm_erasure`.
##
## Invariants:
## * An `exclusive` clause has at most one guard that holds, an `exhaustive`
##   clause has at least one, and `(a, b)` of `implications` says that `b` holds
##   when `a` holds. `oneOf` is one clause in both lists.
## * A guard that no constraint names is free, so the solver leaves it out.
## * Only `exhaustive` clauses make a branch. With each of them satisfied, all
##   open guards can be false: that breaks no other constraint.
## * The search stops after `FsmMaxSatNodes` nodes. `trySolveGuardConstraints`
##   tells so, and `solveGuardConstraints` raises `AssertionDefect`.

{.push raises: [].}

const FsmMaxSatNodes* = 65_536
  ## Upper bound on DPLL search nodes in `solveGuardConstraints` to prevent
  ## exponential compile-time hangs on large synthetic SAT constraint sets.

const satLimitText* =
  "guard constraint solver exceeded FsmMaxSatNodes (" & $FsmMaxSatNodes &
  ") search nodes; simplify exhaustive guard constraints"

type SatOutcome* = enum
  satImpossible ## No assignment satisfies the constraints.
  satPossible
  satTooLarge ## The search reached `FsmMaxSatNodes` with no answer.

func isEmpty*[G](s: set[G]): bool {.inline.} =
  s == {}

func solveStep[SetT, ElemT](
    exclusives, exhaustives: openArray[SetT],
    implications: openArray[(ElemT, ElemT)],
    mustHold, mustFail: SetT,
    nodesLeft: var int,
): SatOutcome =
  ## One node of the search: propagates `mustHold` and `mustFail` until nothing
  ## changes, then branches on the first `exhaustive` clause with no guard that
  ## holds.
  mixin isEmpty, incl, card, contains, items, `+`, `-`, `*`, `<=`
  if nodesLeft <= 0:
    return satTooLarge
  dec nodesLeft
  var holding = mustHold
  var failing = mustFail
  var changed = true
  while changed:
    changed = false
    if not (holding * failing).isEmpty:
      return satImpossible
    for (a, b) in implications:
      if a in holding and b notin holding:
        holding.incl(b)
        changed = true
      if b in failing and a notin failing:
        failing.incl(a)
        changed = true
    for clause in exclusives:
      let active = clause * holding
      if active.card > 1:
        return satImpossible
      if active.card == 1:
        let rest = clause - active
        if not (rest <= failing):
          failing = failing + rest
          changed = true
    for clause in exhaustives:
      let remaining = clause - failing
      if remaining.isEmpty:
        return satImpossible
      if remaining.card == 1 and not (remaining <= holding):
        holding = holding + remaining
        changed = true
  if not (holding * failing).isEmpty:
    return satImpossible
  for clause in exhaustives:
    if (clause * holding).isEmpty:
      # One branch for each guard of the clause as the first one that holds.
      var failingBefore = failing
      for g in clause - failing:
        var withGuard = holding
        withGuard.incl(g)
        let outcome = solveStep(
          exclusives, exhaustives, implications, withGuard, failingBefore, nodesLeft
        )
        if outcome != satImpossible:
          return outcome
        failingBefore.incl(g)
      return satImpossible
  satPossible

func trySolveGuardConstraints*[SetT, ElemT](
    exclusives, exhaustives: openArray[SetT],
    implications: openArray[(ElemT, ElemT)],
    mustTrue, mustFalse: SetT,
): SatOutcome =
  ## Whether assigning `mustTrue` guards true and `mustFalse` guards false can
  ## be extended to satisfy all `exclusives`, `exhaustives`, and
  ## `implications`.
  mixin isEmpty, incl, `+`, `*`
  if not (mustTrue * mustFalse).isEmpty:
    return satImpossible
  if exclusives.len == 0 and exhaustives.len == 0 and implications.len == 0:
    return satPossible

  var constrained: SetT
  for clause in exclusives:
    constrained = constrained + clause
  for clause in exhaustives:
    constrained = constrained + clause
  for (a, b) in implications:
    constrained.incl(a)
    constrained.incl(b)

  var nodesLeft = FsmMaxSatNodes
  solveStep(
    exclusives,
    exhaustives,
    implications,
    mustTrue * constrained,
    mustFalse * constrained,
    nodesLeft,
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
