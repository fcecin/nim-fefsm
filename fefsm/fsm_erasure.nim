## Type-erased machine model (`FsmModel`).
##
## `toModel` converts any typed `FsmMachine[S, T, G, E]` into an integer-indexed
## `FsmModel` retaining names, transitions, groups, and guard constraints.
## Algorithms that operate across heterogeneous machines—such as rendering,
## behavioral equivalence, and multi-machine composition—work on `FsmModel`.
##
## `import fefsm` gives the types of a model, `toModel`, `validateModel` and
## `checkModel`. Import this module to read or build a model by hand: it has the
## bitset `FsmBits` with its operators, the ordinals (`triggerIndex`,
## `effectIndex`), the constraint solver (`isSatisfiable`) and the order of the
## effects of a step (`stepEffects`, `startEffectsOf`).

{.push raises: [].}

import std/[bitops, hashes]
import ./fsm_core
import ./private/[constraints, subsets, texts]

export constraints.SatOutcome
export fsm_core.FsmCodeOrigin, fsm_core.`==`, fsm_core.hash, fsm_core.`$`

type
  FsmBits* = object ## Compact bitset of non-negative integers (inline up to 63, zero heap allocation).
    inline0: uint64
    extra: seq[uint64]

  FsmModelTransition* = object
    ## Type-erased transition using integer ordinals.
    triggers*: FsmBits
    guards*: seq[int] ## Positive guard ids in ascending order.
    negated*: seq[int] ## Negated guard ids in ascending order.
    target*: int
    effects*: seq[int] ## Transition effect ids in ascending order.
    internal*: bool
    origin*: FsmCodeOrigin

  FsmModelGroup* = object
    ## Type-erased group using integer ordinals.
    name*: string
    states*: FsmBits
    entries*: seq[int]
    exits*: seq[int]

  FsmModel* = object
    ## Type-erased machine table with names, transitions, groups, and guard
    ## constraints.
    states*, triggers*, guards*, effects*: seq[string]
    initial*: int
    startEffects*: seq[int]
    final*: FsmBits
    expectFinal*: bool
      ## True when the machine or composed circuit declares final states
      ## (even if no final state is reachable in `final`).
    groups*: seq[FsmModelGroup]
      ## Laminar containment forest ordered parent-before-child (outer-to-inner).
    exclusives*: seq[FsmBits]
    exhaustives*: seq[FsmBits]
    implications*: seq[(int, int)]
    transitions*: seq[seq[FsmModelTransition]]
    entries*, exits*: seq[seq[int]]
    stateTriggers*, ambient*: seq[FsmBits]
    declared*: FsmBits ## States with explicitly declared local triggers.
    ambientDeclared*: FsmBits ## States with explicit `setAmbient` overrides.
    laterGuards*: FsmBits
      ## Optional composed-product metadata: guards that stand for the second or
      ## later evaluation of a part in one cascade (`occurrences > 1`).

func trimmedExtraLen(b: FsmBits): int {.inline.} =
  result = b.extra.len
  while result > 0 and b.extra[result - 1] == 0'u64:
    dec result

func trim(b: var FsmBits) {.inline.} =
  b.extra.setLen(b.trimmedExtraLen)

func incl*(b: var FsmBits, i: int) =
  ## Inserts non-negative `i` into `b`.
  if i < 0:
    raiseAssert "FsmBits index must be non-negative, got " & $i
  if i < 64:
    b.inline0 = b.inline0 or (1'u64 shl i)
  else:
    let w = (i shr 6) - 1
    if b.extra.len <= w:
      b.extra.setLen(w + 1)
    b.extra[w] = b.extra[w] or (1'u64 shl (i and 63))

func excl*(b: var FsmBits, i: int) =
  ## Removes `i` from `b` (no-op if negative or absent).
  if i < 0:
    return
  if i < 64:
    b.inline0 = b.inline0 and not (1'u64 shl i)
  else:
    let w = (i shr 6) - 1
    if w < b.extra.len:
      b.extra[w] = b.extra[w] and not (1'u64 shl (i and 63))
      b.trim()

func contains*(b: FsmBits, i: int): bool =
  ## True when `i` is in `b` (always false for negative values).
  if i < 0:
    return false
  if i < 64:
    (b.inline0 and (1'u64 shl i)) != 0'u64
  else:
    let w = (i shr 6) - 1
    w < b.extra.len and (b.extra[w] and (1'u64 shl (i and 63))) != 0'u64

iterator items*(b: FsmBits): int =
  ## Yields members of `b` in ascending order in O(words + members).
  var bits = b.inline0
  while bits != 0'u64:
    yield countTrailingZeroBits(bits)
    bits = bits and (bits - 1'u64)
  for w, word in b.extra:
    var wbits = word
    let base = (w + 1) * 64
    while wbits != 0'u64:
      yield base + countTrailingZeroBits(wbits)
      wbits = wbits and (wbits - 1'u64)

func toBits*(values: openArray[int]): FsmBits =
  for value in values:
    result.incl(value)

func members*(b: FsmBits): seq[int] =
  for i in b:
    result.add(i)

func card*(b: FsmBits): int =
  if b.inline0 != 0'u64:
    result = countSetBits(b.inline0)
  for word in b.extra:
    if word != 0'u64:
      result += countSetBits(word)

func isEmpty*(b: FsmBits): bool =
  if b.inline0 != 0'u64:
    return false
  for word in b.extra:
    if word != 0'u64:
      return false
  true

func `+`*(a, b: FsmBits): FsmBits =
  result.inline0 = a.inline0 or b.inline0
  let n = max(a.extra.len, b.extra.len)
  if n > 0:
    result.extra.setLen(n)
    for w in 0 ..< n:
      let aw = if w < a.extra.len: a.extra[w] else: 0'u64
      let bw = if w < b.extra.len: b.extra[w] else: 0'u64
      result.extra[w] = aw or bw

func `-`*(a, b: FsmBits): FsmBits =
  result.inline0 = a.inline0 and not b.inline0
  if a.extra.len > 0:
    result.extra.setLen(a.extra.len)
    for w in 0 ..< a.extra.len:
      let bw = if w < b.extra.len: b.extra[w] else: 0'u64
      result.extra[w] = a.extra[w] and not bw
    result.trim()

func `*`*(a, b: FsmBits): FsmBits =
  result.inline0 = a.inline0 and b.inline0
  let n = min(a.extra.len, b.extra.len)
  if n > 0:
    result.extra.setLen(n)
    for w in 0 ..< n:
      result.extra[w] = a.extra[w] and b.extra[w]
    result.trim()

func `<=`*(a, b: FsmBits): bool =
  if (a.inline0 and not b.inline0) != 0'u64:
    return false
  for w in 0 ..< a.extra.len:
    let bw = if w < b.extra.len: b.extra[w] else: 0'u64
    if (a.extra[w] and not bw) != 0'u64:
      return false
  true

func `==`*(a, b: FsmBits): bool =
  if a.inline0 != b.inline0:
    return false
  let n = max(a.extra.len, b.extra.len)
  for w in 0 ..< n:
    let aw = if w < a.extra.len: a.extra[w] else: 0'u64
    let bw = if w < b.extra.len: b.extra[w] else: 0'u64
    if aw != bw:
      return false
  true

func hash*(a: FsmBits): Hash =
  ## Hashes `a` ignoring trailing zero words so `a == b` always implies `hash(a) == hash(b)`.
  let extraLen = a.trimmedExtraLen
  if extraLen == 0 and a.inline0 == 0'u64:
    return !$Hash(0)
  var h: Hash = hash(a.inline0)
  for w in 0 ..< extraLen:
    h = h !& hash(a.extra[w])
  !$h

func countOf(T: typedesc[enum]): int =
  ## Number of values in enum `T`. Requires contiguous 0-based ordinals.
  when T isnot Ordinal:
    {.error: "fefsm requires enums without holes".}
  # `T.low` resolves to an enum member named `low` if one exists, so call `system.low(T)`.
  when system.ord(system.low(T)) != 0:
    {.error: "fefsm requires 0-based enums".}
  for value in enumValues(T):
    if system.ord(value) != result:
      raiseAssert "fefsm requires 0-based enums without holes"
    inc result

func guardCountOf(G: typedesc): int =
  when G is FsmNoGuard: 0 else: countOf(G)

func effectCountOf(E: typedesc): int =
  when E is FsmNoEffect: 0 else: countOf(E)

func effectIndex*[S, T, G, E, V](
    M: typedesc[FsmMachine[S, T, G, E]], effect: V
): int =
  ## Ordinal of `effect` in machines of type `M`.
  when V is E and E isnot FsmNoEffect:
    system.ord(effect)
  else:
    {.error: "value is not an effect of this machine".}

func effectIndex*[S, T, G, E, V](m: FsmMachine[S, T, G, E], effect: V): int =
  fsm_erasure.effectIndex(FsmMachine[S, T, G, E], effect)

func triggerIndex*[S, T, G, E, V](
    M: typedesc[FsmMachine[S, T, G, E]], trigger: V
): int =
  ## Ordinal of `trigger` in machines of type `M`.
  when V is T:
    system.ord(trigger)
  else:
    {.error: "value is not a trigger of this machine".}

func triggerIndex*[S, T, G, E, V](m: FsmMachine[S, T, G, E], trigger: V): int =
  fsm_erasure.triggerIndex(FsmMachine[S, T, G, E], trigger)

func namesOf(T: typedesc[enum]): seq[string] =
  for value in enumValues(T):
    system.add(result, texts.nameOf(value))

func idsOf[T](values: set[T]): seq[int] =
  for value in setMembers(values):
    system.add(result, system.ord(value))

func bitsOf[T](values: set[T]): FsmBits =
  for value in setMembers(values):
    fsm_erasure.incl(result, system.ord(value))

func toModel*[S, T, G, E](m: FsmMachine[S, T, G, E]): FsmModel =
  ## Converts `m` into a type-erased `FsmModel`.
  let stateCount = countOf(S)
  # `countOf` also checks that the values of an enum are 0, 1, 2, ..., so that
  # an ordinal is an index into the tables of names below.
  discard countOf(T)
  discard guardCountOf(G)
  discard effectCountOf(E)
  result.states = namesOf(S)
  result.triggers = namesOf(T)
  when G isnot FsmNoGuard:
    result.guards = namesOf(G)
  when E isnot FsmNoEffect:
    result.effects = namesOf(E)
  result.initial = system.ord(m.initial)
  when E isnot FsmNoEffect:
    result.startEffects = idsOf(m.startEffects)
  result.final = bitsOf(m.final)
  result.expectFinal = not setEmpty(m.final)
  for group in system.items(fsm_core.groups(m)):
    var modelGroup = FsmModelGroup(name: group.name, states: bitsOf(group.states))
    when E isnot FsmNoEffect:
      modelGroup.entries = idsOf(group.entries)
      modelGroup.exits = idsOf(group.exits)
    system.add(result.groups, modelGroup)
  when G isnot FsmNoGuard:
    for clause in system.items(m.exclusives):
      system.add(result.exclusives, bitsOf(clause))
    for clause in system.items(m.exhaustives):
      system.add(result.exhaustives, bitsOf(clause))
    for (a, b) in system.items(m.implications):
      system.add(result.implications, (system.ord(a), system.ord(b)))
  system.setLen(result.transitions, stateCount)
  system.setLen(result.entries, stateCount)
  system.setLen(result.exits, stateCount)
  system.setLen(result.stateTriggers, stateCount)
  system.setLen(result.ambient, stateCount)
  let usedStates = fsm_core.states(m)
  for state in enumValues(S):
    let s = system.ord(state)
    for rank, arrow in system.pairs(fsm_core.transitions(m, state)):
      var tr = FsmModelTransition(
        triggers: bitsOf(arrow.triggers),
        target: system.ord(arrow.target),
        internal: arrow.internal,
        origin: fsm_core.origin(m, state, rank),
      )
      when G isnot FsmNoGuard:
        tr.guards = idsOf(arrow.guards)
        tr.negated = idsOf(arrow.negated)
      when E isnot FsmNoEffect:
        tr.effects = idsOf(arrow.effects)
      system.add(result.transitions[s], tr)
    when E isnot FsmNoEffect:
      result.entries[s] = idsOf(fsm_core.entryEffects(m, state))
      result.exits[s] = idsOf(fsm_core.exitEffects(m, state))
    result.stateTriggers[s] = bitsOf(fsm_core.triggers(m, state))
    if has(usedStates, state):
      # A final state accepts no event. The model keeps the ambient triggers
      # that the machine declares on it, as it keeps the declared local ones,
      # so that `verify` can report them.
      let ambient =
        if fsm_core.isFinal(m, state):
          fsm_core.declaredAmbient(m, state)
        else:
          fsm_core.ambientOf(m, state)
      result.ambient[s] = bitsOf(ambient)
    if fsm_core.isDeclared(m, state):
      fsm_erasure.incl(result.declared, s)
    if fsm_core.isAmbientDeclared(m, state):
      fsm_erasure.incl(result.ambientDeclared, s)

func hasConstraints*(m: FsmModel): bool {.inline.} =
  m.exclusives.len > 0 or m.exhaustives.len > 0 or m.implications.len > 0

func tryIsSatisfiable*(m: FsmModel, mustTrue, mustFalse: FsmBits): SatOutcome =
  ## Total version of `isSatisfiable`: returns `satTooLarge` instead of raising
  ## when the solver hits `FsmMaxSatNodes`.
  trySolveGuardConstraints(
    m.exclusives, m.exhaustives, m.implications, mustTrue, mustFalse
  )

func isSatisfiable*(m: FsmModel, mustTrue, mustFalse: FsmBits): bool =
  ## True when setting `mustTrue` guards to true and `mustFalse` guards to
  ## false can be extended to satisfy all guard constraints of `m`.
  solveGuardConstraints(
    m.exclusives, m.exhaustives, m.implications, mustTrue, mustFalse
  )

type
  FsmGuardCheck* = enum
    ## Total outcome of a guard-coverage or transition-satisfiability query.
    gcFalse
    gcTrue
    gcTooManyGuards
    gcSatLimit

func tryHasUncoveredAssignment(
    m: FsmModel,
    earlier: openArray[tuple[guards, negated: FsmBits]],
    extra: openArray[int],
    mustTrue, mustFalse: FsmBits,
    globalChecked = false,
): FsmGuardCheck =
  ## Checks whether any valid guard assignment extending `(mustTrue, mustFalse)`
  ## avoids all `earlier` rows, using connected-component constraint filtering
  ## and prefix-pruned Gray-code enumeration (`P03-04`, `P03-05`).
  let seed = mustTrue + mustFalse + toBits(extra)
  let rc = restrictedClauses(m.exclusives, m.exhaustives, m.implications, seed)
  # Check satisfiability of disconnected constraint components outside `rc` once
  # (only needed when an unrelated `exhaustive` clause exists and the caller has
  # not already proved global satisfiability).
  if not globalChecked and m.hasConstraints and rc.exhaustives.len < m.exhaustives.len:
    let outside = outsideClauses(
      m.exclusives, m.exhaustives, m.implications, rc.constrained
    )
    case trySolveClauseSet(outside, FsmBits(), FsmBits())
    of satImpossible:
      return gcFalse
    of satTooLarge:
      return gcSatLimit
    of satPossible:
      discard

  let n = extra.len
  if rc.isEmpty:
    # Unconstrained: Gray-code single-bit flips, O(2^n) bit ops.
    var tBits = mustTrue
    var fBits = mustFalse
    for g in extra:
      fBits.incl(g)
    template checkLeaf() =
      var shadowed = false
      for prev in earlier:
        if prev.guards <= tBits and prev.negated <= fBits:
          shadowed = true
          break
      if not shadowed:
        return gcTrue
    checkLeaf()
    for step in 1 ..< (1 shl n):
      let g = extra[countTrailingZeroBits(step)]
      if g in tBits:
        tBits.excl(g)
        fBits.incl(g)
      else:
        fBits.excl(g)
        tBits.incl(g)
      checkLeaf()
    return gcFalse

  # Constrained: prefix-pruned Gray-code walk skips invalid subtrees in O(g * V).
  var i = 0
  let total = 1 shl n
  while i < total:
    let code = i xor (i shr 1)
    var size = if i == 0: n else: countTrailingZeroBits(i)
    var tBits = mustTrue
    var fBits = mustFalse
    for b in size ..< n:
      if ((code shr b) and 1) != 0:
        tBits.incl(extra[b])
      else:
        fBits.incl(extra[b])
    var outcome =
      if globalChecked and size == n:
        satPossible
      else:
        trySolveClauseSet(rc, tBits, fBits)
    if outcome == satTooLarge:
      return gcSatLimit
    while outcome == satPossible and size > 0:
      dec size
      if ((code shr size) and 1) != 0:
        tBits.incl(extra[size])
      else:
        fBits.incl(extra[size])
      outcome = trySolveClauseSet(rc, tBits, fBits)
      if outcome == satTooLarge:
        return gcSatLimit
    if outcome == satPossible:
      var shadowed = false
      for prev in earlier:
        if prev.guards <= tBits and prev.negated <= fBits:
          shadowed = true
          break
      if not shadowed:
        return gcTrue
      inc i
    else:
      i += 1 shl size
  gcFalse

func tryIsTransitionSatisfiable*(
    m: FsmModel,
    tr: FsmModelTransition,
    earlier: openArray[tuple[guards, negated: FsmBits]],
): FsmGuardCheck =
  ## Total version of `isTransitionSatisfiable`: reports `gcTooManyGuards` or
  ## `gcSatLimit` instead of raising `AssertionDefect`.
  let mustTrue = toBits(tr.guards)
  let mustFalse = toBits(tr.negated)
  case m.tryIsSatisfiable(mustTrue, mustFalse)
  of satImpossible:
    return gcFalse
  of satTooLarge:
    return gcSatLimit
  of satPossible:
    discard
  for prev in earlier:
    if prev.guards <= mustTrue and prev.negated <= mustFalse:
      return gcFalse
  if earlier.len == 0:
    return gcTrue
  var extra: seq[int]
  for prev in earlier:
    for g in prev.guards + prev.negated:
      if g notin mustTrue and g notin mustFalse and g notin extra:
        extra.add(g)
  if extra.len > FsmMaxCandidateGuards:
    return gcTooManyGuards
  m.tryHasUncoveredAssignment(
    earlier, extra, mustTrue, mustFalse, globalChecked = true
  )

func isTransitionSatisfiable*(
    m: FsmModel,
    tr: FsmModelTransition,
    earlier: openArray[tuple[guards, negated: FsmBits]],
): bool =
  ## True when `tr` can fire under at least one valid guard assignment of `m`
  ## without being shadowed by any earlier transition in `earlier`.
  case m.tryIsTransitionSatisfiable(tr, earlier)
  of gcFalse:
    false
  of gcTrue:
    true
  of gcTooManyGuards:
    raiseAssert "transition guard satisfiability check exceeded limit of " &
      $FsmMaxCandidateGuards & " distinct guards"
  of gcSatLimit:
    raiseAssert satLimitText

func tryAllValidFactsCovered*(
    m: FsmModel, earlier: openArray[tuple[guards, negated: FsmBits]]
): FsmGuardCheck =
  ## Total version of `allValidFactsCovered`: reports `gcTooManyGuards` or
  ## `gcSatLimit` instead of raising `AssertionDefect`.
  if earlier.len == 0:
    if not m.hasConstraints:
      return gcFalse
    case m.tryIsSatisfiable(FsmBits(), FsmBits())
    of satImpossible:
      return gcTrue
    of satPossible:
      return gcFalse
    of satTooLarge:
      return gcSatLimit
  var cand: seq[int]
  for prev in earlier:
    if prev.guards.isEmpty and prev.negated.isEmpty:
      return gcTrue
    for g in prev.guards + prev.negated:
      if g notin cand:
        cand.add(g)
  if cand.len > FsmMaxCandidateGuards:
    return gcTooManyGuards
  case m.tryHasUncoveredAssignment(earlier, cand, FsmBits(), FsmBits())
  of gcTrue: gcFalse
  of gcFalse: gcTrue
  of gcTooManyGuards: gcTooManyGuards
  of gcSatLimit: gcSatLimit

func allValidFactsCovered*(
    m: FsmModel, earlier: openArray[tuple[guards, negated: FsmBits]]
): bool =
  ## True when every valid guard assignment of `m` satisfies at least one
  ## transition in `earlier` (for example `[Ready]` + `[!Ready]` or `oneOf`).
  case m.tryAllValidFactsCovered(earlier)
  of gcFalse:
    false
  of gcTrue:
    true
  of gcTooManyGuards:
    raiseAssert "guard coverage check exceeded limit of " &
      $FsmMaxCandidateGuards & " distinct guards"
  of gcSatLimit:
    raiseAssert satLimitText

func stepEffects*(m: FsmModel, state: int, tr: FsmModelTransition): seq[int] =
  ## Effect ids executed when stepping along `tr` out of `state`, in exact
  ## runtime order: state exits, left group exits (reverse order), transition
  ## effects, entered group entries (forward order), target state entries.
  if tr.internal:
    return tr.effects
  result = m.exits[state]
  for i in countdown(m.groups.high, 0):
    if state in m.groups[i].states and tr.target notin m.groups[i].states:
      result.add(m.groups[i].exits)
  result.add(tr.effects)
  for i in 0 .. m.groups.high:
    if state notin m.groups[i].states and tr.target in m.groups[i].states:
      result.add(m.groups[i].entries)
  result.add(m.entries[tr.target])

func startEffectsOf*(m: FsmModel): seq[int] =
  ## Effect ids executed on `start(m)` in exact runtime order: start effects,
  ## entered group entries containing `initial`, then `initial` state entries.
  result = m.startEffects
  for i in 0 .. m.groups.high:
    if m.initial in m.groups[i].states:
      result.add(m.groups[i].entries)
  result.add(m.entries[m.initial])

# The checks of `checkModel` run in a fixed order, because the first error is the
# message of `validateModel`. A state id and an id of another table each have a
# message shape of their own.

func needState(errors: var seq[string], m: FsmModel, what: string, state: int) =
  if state notin 0 ..< m.states.len:
    errors.add(
      "FsmModel " & what & " " & $state & " is out of range (0 ..< " & $m.states.len & ")"
    )

func needId(errors: var seq[string], what: string, id, count: int) =
  if id notin 0 ..< count:
    errors.add("FsmModel " & what & " " & $id & " is out of range")

func checkMachineTables(errors: var seq[string], m: FsmModel) =
  ## The state sets, the start effects, the groups and the guard constraints.
  for state in m.final:
    errors.needState(m, "final state", state)
  for state in m.declared:
    errors.needState(m, "declared state", state)
  for state in m.ambientDeclared:
    errors.needState(m, "ambientDeclared state", state)
  for effect in m.startEffects:
    errors.needId("start effect", effect, m.effects.len)
  for group in m.groups:
    for state in group.states:
      errors.needState(m, "group state", state)
    for effect in group.entries:
      errors.needId("group entry effect", effect, m.effects.len)
    for effect in group.exits:
      errors.needId("group exit effect", effect, m.effects.len)
  for clause in m.exclusives:
    for guard in clause:
      errors.needId("exclusive guard", guard, m.guards.len)
  for clause in m.exhaustives:
    for guard in clause:
      errors.needId("exhaustive guard", guard, m.guards.len)
  for (antecedent, consequent) in m.implications:
    if antecedent notin 0 ..< m.guards.len or consequent notin 0 ..< m.guards.len:
      errors.add("FsmModel implication guard is out of range")
  for guard in m.laterGuards:
    errors.needId("laterGuards entry", guard, m.guards.len)

func checkTransition(
    errors: var seq[string], m: FsmModel, state: int, tr: FsmModelTransition
) =
  errors.needState(m, "transition target", tr.target)
  if tr.internal and tr.target != state:
    errors.add(
      "FsmModel internal transition in state " & $state & " must target " & $state &
        ", got " & $tr.target
    )
  for trigger in tr.triggers:
    errors.needId("trigger", trigger, m.triggers.len)
  for guard in tr.guards:
    errors.needId("guard", guard, m.guards.len)
  for guard in tr.negated:
    errors.needId("negated guard", guard, m.guards.len)
  for effect in tr.effects:
    errors.needId("effect", effect, m.effects.len)

func checkState(errors: var seq[string], m: FsmModel, state: int) =
  ## The rows of `state` in the per-state tables.
  for trigger in m.stateTriggers[state]:
    errors.needId("state trigger", trigger, m.triggers.len)
  for trigger in m.ambient[state]:
    errors.needId("ambient trigger", trigger, m.triggers.len)
  for effect in m.entries[state]:
    errors.needId("entry effect", effect, m.effects.len)
  for effect in m.exits[state]:
    errors.needId("exit effect", effect, m.effects.len)
  for tr in m.transitions[state]:
    errors.checkTransition(m, state, tr)

func checkModel*(m: FsmModel): seq[string] =
  ## Returns every error in the structure of a manually constructed or erased
  ## `FsmModel`: out-of-range indices and invalid table lengths. An empty
  ## result means that each function of the library can read `m`.
  ##
  ## When the per-state tables differ in length, the check of their rows covers
  ## the states that every table has.
  let n = m.states.len
  if n == 0:
    result.add("FsmModel has no states")
  else:
    result.needState(m, "initial state", m.initial)
  let rows = [
    m.transitions.len, m.entries.len, m.exits.len, m.stateTriggers.len, m.ambient.len
  ]
  if min(rows) != n or max(rows) != n:
    result.add("FsmModel per-state tables must have length " & $n)
  result.checkMachineTables(m)
  for state in 0 ..< min(rows):
    result.checkState(m, state)

func validateModel*(m: FsmModel) =
  ## Validates structural invariants of a manually constructed or erased
  ## `FsmModel`, raising `AssertionDefect` on out-of-range indices or invalid
  ## table lengths instead of crashing later with `IndexDefect`. The message is
  ## the first error of `checkModel`.
  let errors = checkModel(m)
  if errors.len > 0:
    raiseAssert errors[0]
