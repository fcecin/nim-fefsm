## Read-only queries on a type-erased `FsmModel`, shared by verification,
## equivalence, composition and rendering.
##
## Invariants:
## * No query changes the model, and no query validates it. A caller that
##   takes a model from outside runs `validateModel` first, so each id that a
##   query reads is in range.
## * A transition list is in priority order: the first transition whose
##   trigger and guards match is the one that fires.
## * Guard facts are the set of guards that hold. A guard that is not in the
##   set does not hold.

{.push raises: [].}

import ../[fsm_core, fsm_erasure]
import ./[constraints, texts]

func names*(table: openArray[string], ids: openArray[int]): seq[string] =
  ## The names of `ids` in `table`, in the order of `ids`.
  for id in ids:
    result.add(table[id])

func names*(table: openArray[string], ids: FsmBits): seq[string] =
  ## The names of `ids` in `table`, in ascending order of the ids.
  for id in ids:
    result.add(table[id])

func guardsOn*(m: FsmModel, state, trigger: int): FsmBits =
  ## All guards (positive or negated) of the transitions of `trigger` out of
  ## `state`.
  for tr in m.transitions[state]:
    if trigger in tr.triggers:
      for guard in tr.guards:
        result.incl(guard)
      for guard in tr.negated:
        result.incl(guard)

func matches(tr: FsmModelTransition, facts: FsmBits): bool =
  for guard in tr.guards:
    if guard notin facts:
      return false
  for guard in tr.negated:
    if guard in facts:
      return false
  true

func selectTransition*(m: FsmModel, state, trigger: int, facts: FsmBits): int =
  ## Rank of the first transition out of `state` that fires on `trigger` when
  ## exactly the guards in `facts` hold, or `-1`.
  for rank, tr in m.transitions[state]:
    if trigger in tr.triggers and tr.matches(facts):
      return rank
  -1

func isContradictory*(m: FsmModel): bool =
  ## True when no guard assignment satisfies the guard constraints of `m`.
  m.hasConstraints and not m.isSatisfiable(FsmBits(), FsmBits())

func withoutOrigins(m: FsmModel): FsmModel =
  result = m
  for list in result.transitions.mitems:
    for tr in list.mitems:
      tr.origin = FsmCodeOrigin()

func sameMachine*(a, b: FsmModel): bool =
  ## True when the two models are equal in all but the source locations of their
  ## transitions. One machine that is declared on two lines, or in two files, is
  ## still one machine.
  withoutOrigins(a) == withoutOrigins(b)

func constraintOutcome*(m: FsmModel): SatOutcome =
  ## Whether some guard assignment satisfies the guard constraints of `m`, for
  ## a caller that must not raise when the search is too large.
  trySolveGuardConstraints(
    m.exclusives, m.exhaustives, m.implications, FsmBits(), FsmBits()
  )

func arrowText*(m: FsmModel, state: int, tr: FsmModelTransition): string =
  ## The transition `tr` out of `state` in arrow notation, as `$` gives it for
  ## a typed transition.
  result =
    m.states[state] & " -- " &
    arrowLabel(
      m.triggers.names(tr.triggers),
      m.guards.names(tr.guards),
      m.guards.names(tr.negated),
      m.effects.names(tr.effects),
    )
  if not tr.internal:
    result &= " --> " & m.states[tr.target]
