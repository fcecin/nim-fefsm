## Generic guard-constraint SAT solver (unit propagation + DPLL branching over
## unsatisfied `exhaustive` groups). Shared by `FsmMachine` (`set[G]`) in
## `fefsm/fsm_core` and `FsmModel` (`FsmBits`) in `fefsm/fsm_erasure`.

{.push raises: [].}

const FsmMaxSatNodes* = 65_536
  ## Upper bound on DPLL search nodes in `solveGuardConstraints` to prevent
  ## exponential compile-time hangs on large synthetic SAT constraint sets.

func isEmpty*[G](s: set[G]): bool {.inline.} =
  s == {}

func solveStep[SetT, ElemT](
    exclusives, exhaustives: openArray[SetT],
    implications: openArray[(ElemT, ElemT)],
    t0, f0: SetT,
    nodesLeft: var int,
): bool =
  mixin isEmpty, incl, card, contains, items, `+`, `-`, `*`, `<=`
  if nodesLeft <= 0:
    raiseAssert "guard constraint solver exceeded FsmMaxSatNodes (" & $FsmMaxSatNodes &
      ") search nodes; simplify exhaustive guard constraints"
  dec nodesLeft
  var t = t0
  var f = f0
  var changed = true
  while changed:
    changed = false
    if not (t * f).isEmpty:
      return false
    for (a, b) in implications:
      if a in t and b notin t:
        t.incl(b)
        changed = true
      if b in f and a notin f:
        f.incl(a)
        changed = true
    for group in exclusives:
      let active = group * t
      if active.card > 1:
        return false
      if active.card == 1:
        let rest = group - active
        if not (rest <= f):
          f = f + rest
          changed = true
    for group in exhaustives:
      let remaining = group - f
      if remaining.isEmpty:
        return false
      if remaining.card == 1 and not (remaining <= t):
        t = t + remaining
        changed = true
  if not (t * f).isEmpty:
    return false
  for group in exhaustives:
    if (group * t).isEmpty:
      var curF = f
      for g in group - f:
        var nextT = t
        nextT.incl(g)
        if solveStep(exclusives, exhaustives, implications, nextT, curF, nodesLeft):
          return true
        curF.incl(g)
      return false
  true

func solveGuardConstraints*[SetT, ElemT](
    exclusives, exhaustives: openArray[SetT],
    implications: openArray[(ElemT, ElemT)],
    mustTrue, mustFalse: SetT,
): bool =
  ## True when assigning `mustTrue` guards true and `mustFalse` guards false
  ## can be extended to satisfy all `exclusives`, `exhaustives`, and
  ## `implications`.
  mixin isEmpty, incl, `+`, `*`
  if not (mustTrue * mustFalse).isEmpty:
    return false
  if exclusives.len == 0 and exhaustives.len == 0 and implications.len == 0:
    return true

  var constrained: SetT
  for group in exclusives:
    constrained = constrained + group
  for group in exhaustives:
    constrained = constrained + group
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
