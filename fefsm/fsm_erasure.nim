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
import ./private/constraints

type
  FsmBits* = object ## Compact bitset of non-negative integers.
    words: seq[uint64]

  FsmModelTransition* = object
    ## Type-erased transition using integer ordinals.
    triggers*: FsmBits
    guards*: seq[int] ## Positive guard ids in ascending order.
    negated*: seq[int] ## Negated guard ids in ascending order.
    target*: int
    effects*: seq[int] ## Transition effect ids in ascending order.
    internal*: bool
    origin*: FsmCodeOrigin
    partsStepped*: FsmBits
      ## Optional composed-product provenance: part indices that stepped during
      ## this cascade (empty for single uncomposed machines).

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
    triggerPart*, guardPart*: seq[int]
      ## Optional composed-product provenance mapping each product trigger/guard
      ## id to its owning part index (empty for single uncomposed machines).

func trimmedLen(b: FsmBits): int {.inline.} =
  ## The count of words of `b` without its trailing zero words.
  result = b.words.len
  while result > 0 and b.words[result - 1] == 0'u64:
    dec result

func trim(b: var FsmBits) {.inline.} =
  b.words.setLen(b.trimmedLen)

func incl*(b: var FsmBits, i: int) =
  ## Inserts non-negative `i` into `b`.
  if i < 0:
    raiseAssert "FsmBits index must be non-negative, got " & $i
  let w = i shr 6
  if b.words.len <= w:
    b.words.setLen(w + 1)
  b.words[w] = b.words[w] or (1'u64 shl (i and 63))

func excl*(b: var FsmBits, i: int) =
  ## Removes `i` from `b` (no-op if negative or absent).
  if i < 0:
    return
  let w = i shr 6
  if w < b.words.len:
    b.words[w] = b.words[w] and not (1'u64 shl (i and 63))
    b.trim()

func contains*(b: FsmBits, i: int): bool =
  ## True when `i` is in `b` (always false for negative values).
  if i < 0:
    return false
  let w = i shr 6
  w < b.words.len and (b.words[w] and (1'u64 shl (i and 63))) != 0

iterator items*(b: FsmBits): int =
  ## Yields members of `b` in ascending order.
  for w, word in b.words:
    if word != 0:
      for i in 0 .. 63:
        if (word and (1'u64 shl i)) != 0:
          yield w * 64 + i

func toBits*(values: openArray[int]): FsmBits =
  for value in values:
    result.incl(value)

func members*(b: FsmBits): seq[int] =
  for i in b:
    result.add(i)

func card*(b: FsmBits): int =
  for word in b.words:
    if word != 0:
      result += countSetBits(word)

func isEmpty*(b: FsmBits): bool =
  for word in b.words:
    if word != 0:
      return false
  true

func `+`*(a, b: FsmBits): FsmBits =
  let n = max(a.words.len, b.words.len)
  result.words.setLen(n)
  for w in 0 ..< n:
    let aw = if w < a.words.len: a.words[w] else: 0'u64
    let bw = if w < b.words.len: b.words[w] else: 0'u64
    result.words[w] = aw or bw

func `-`*(a, b: FsmBits): FsmBits =
  result.words.setLen(a.words.len)
  for w in 0 ..< a.words.len:
    let bw = if w < b.words.len: b.words[w] else: 0'u64
    result.words[w] = a.words[w] and not bw
  result.trim()

func `*`*(a, b: FsmBits): FsmBits =
  let n = min(a.words.len, b.words.len)
  result.words.setLen(n)
  for w in 0 ..< n:
    result.words[w] = a.words[w] and b.words[w]
  result.trim()

func `<=`*(a, b: FsmBits): bool =
  for w in 0 ..< a.words.len:
    let bw = if w < b.words.len: b.words[w] else: 0'u64
    if (a.words[w] and not bw) != 0:
      return false
  true

func `==`*(a, b: FsmBits): bool =
  let n = max(a.words.len, b.words.len)
  for w in 0 ..< n:
    let aw = if w < a.words.len: a.words[w] else: 0'u64
    let bw = if w < b.words.len: b.words[w] else: 0'u64
    if aw != bw:
      return false
  true

func hash*(a: FsmBits): Hash =
  ## Hashes `a` ignoring trailing zero words so `a == b` always implies `hash(a) == hash(b)`.
  var h: Hash = 0
  for w in 0 ..< a.trimmedLen:
    h = h !& hash(a.words[w])
  !$h

func countOf(T: typedesc[enum]): int =
  ## Number of values in enum `T`. Requires contiguous 0-based ordinals.
  when T isnot Ordinal:
    {.error: "fefsm requires enums without holes".}
  when ord(T.low) != 0:
    {.error: "fefsm requires 0-based enums".}
  for value in T:
    if ord(value) != result:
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
    ord(effect)
  else:
    {.error: "value is not an effect of this machine".}

func effectIndex*[S, T, G, E, V](m: FsmMachine[S, T, G, E], effect: V): int =
  fsm_erasure.effectIndex(FsmMachine[S, T, G, E], effect)

func triggerIndex*[S, T, G, E, V](
    M: typedesc[FsmMachine[S, T, G, E]], trigger: V
): int =
  ## Ordinal of `trigger` in machines of type `M`.
  when V is T:
    ord(trigger)
  else:
    {.error: "value is not a trigger of this machine".}

func triggerIndex*[S, T, G, E, V](m: FsmMachine[S, T, G, E], trigger: V): int =
  fsm_erasure.triggerIndex(FsmMachine[S, T, G, E], trigger)

func namesOf(T: typedesc[enum]): seq[string] =
  for value in T:
    result.add($value)

func idsOf[T](values: set[T]): seq[int] =
  for value in values:
    result.add(ord(value))

func bitsOf[T](values: set[T]): FsmBits =
  for value in values:
    result.incl(ord(value))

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
  result.initial = ord(m.initial)
  when E isnot FsmNoEffect:
    result.startEffects = idsOf(m.startEffects)
  result.final = bitsOf(m.final)
  result.expectFinal = m.final != {}
  for group in m.groups:
    var modelGroup = FsmModelGroup(name: group.name, states: bitsOf(group.states))
    when E isnot FsmNoEffect:
      modelGroup.entries = idsOf(group.entries)
      modelGroup.exits = idsOf(group.exits)
    result.groups.add(modelGroup)
  when G isnot FsmNoGuard:
    for clause in m.exclusives:
      result.exclusives.add(bitsOf(clause))
    for clause in m.exhaustives:
      result.exhaustives.add(bitsOf(clause))
    for (a, b) in m.implications:
      result.implications.add((ord(a), ord(b)))
  result.transitions.setLen(stateCount)
  result.entries.setLen(stateCount)
  result.exits.setLen(stateCount)
  result.stateTriggers.setLen(stateCount)
  result.ambient.setLen(stateCount)
  let usedStates = m.states
  for state in S:
    let s = ord(state)
    for rank, arrow in fsm_core.transitions(m, state):
      var tr = FsmModelTransition(
        triggers: bitsOf(arrow.triggers),
        target: ord(arrow.target),
        internal: arrow.internal,
        origin: m.origin(state, rank),
      )
      when G isnot FsmNoGuard:
        tr.guards = idsOf(arrow.guards)
        tr.negated = idsOf(arrow.negated)
      when E isnot FsmNoEffect:
        tr.effects = idsOf(arrow.effects)
      result.transitions[s].add(tr)
    when E isnot FsmNoEffect:
      result.entries[s] = idsOf(m.entryEffects(state))
      result.exits[s] = idsOf(m.exitEffects(state))
    result.stateTriggers[s] = bitsOf(m.triggers(state))
    if state in usedStates:
      # A final state accepts no event. The model keeps the ambient triggers
      # that the machine declares on it, as it keeps the declared local ones,
      # so that `verify` can report them.
      let ambient =
        if m.isFinal(state): m.declaredAmbient(state) else: m.ambientOf(state)
      result.ambient[s] = bitsOf(ambient)
    if m.isDeclared(state):
      result.declared.incl(s)
    if m.isAmbientDeclared(state):
      result.ambientDeclared.incl(s)

func hasConstraints*(m: FsmModel): bool {.inline.} =
  m.exclusives.len > 0 or m.exhaustives.len > 0 or m.implications.len > 0

func isSatisfiable*(m: FsmModel, mustTrue, mustFalse: FsmBits): bool =
  ## True when setting `mustTrue` guards to true and `mustFalse` guards to
  ## false can be extended to satisfy all guard constraints of `m`.
  solveGuardConstraints(
    m.exclusives, m.exhaustives, m.implications, mustTrue, mustFalse
  )

func hasUncoveredAssignment(
    m: FsmModel,
    earlier: openArray[tuple[guards, negated: FsmBits]],
    extra: openArray[int],
    mustTrue, mustFalse: FsmBits,
): bool =
  ## Tries the remaining guards in order, keeping the required facts fixed.
  for mask in 0 ..< (1 shl extra.len):
    var tBits = mustTrue
    var fBits = mustFalse
    for i, g in extra:
      if (mask and (1 shl i)) != 0:
        tBits.incl(g)
      else:
        fBits.incl(g)
    if not m.isSatisfiable(tBits, fBits):
      continue
    var shadowed = false
    for prev in earlier:
      if prev.guards <= tBits and prev.negated <= fBits:
        shadowed = true
        break
    if not shadowed:
      return true
  false

func isTransitionSatisfiable*(
    m: FsmModel,
    tr: FsmModelTransition,
    earlier: openArray[tuple[guards, negated: FsmBits]],
): bool =
  ## True when `tr` can fire under at least one valid guard assignment of `m`
  ## without being shadowed by any earlier transition in `earlier`.
  let mustTrue = toBits(tr.guards)
  let mustFalse = toBits(tr.negated)
  if not m.isSatisfiable(mustTrue, mustFalse):
    return false
  for prev in earlier:
    if prev.guards <= mustTrue and prev.negated <= mustFalse:
      return false
  if earlier.len == 0:
    return true
  var extra: seq[int]
  for prev in earlier:
    for g in prev.guards + prev.negated:
      if g notin mustTrue and g notin mustFalse and g notin extra:
        extra.add(g)
  if extra.len > FsmMaxCandidateGuards:
    raiseAssert "transition guard satisfiability check has " & $extra.len &
      " extra guards, exceeding limit of " & $FsmMaxCandidateGuards
  m.hasUncoveredAssignment(earlier, extra, mustTrue, mustFalse)

func allValidFactsCovered*(
    m: FsmModel, earlier: openArray[tuple[guards, negated: FsmBits]]
): bool =
  ## True when every valid guard assignment of `m` satisfies at least one
  ## transition in `earlier` (for example `[Ready]` + `[!Ready]` or `oneOf`).
  if earlier.len == 0:
    return false
  var cand: seq[int]
  for prev in earlier:
    if prev.guards.isEmpty and prev.negated.isEmpty:
      return true
    for g in prev.guards + prev.negated:
      if g notin cand:
        cand.add(g)
  if cand.len > FsmMaxCandidateGuards:
    raiseAssert "guard coverage check has " & $cand.len &
      " distinct guards, exceeding limit of " & $FsmMaxCandidateGuards
  not m.hasUncoveredAssignment(earlier, cand, FsmBits(), FsmBits())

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

const maxPartIndex = 65535
  ## The highest part index that provenance data can name.

# The checks of `checkModel` run in a fixed order, because the first error is the
# message of `validateModel`. A state id, an id of another table and a part
# index each have a message shape of their own.

func needState(errors: var seq[string], m: FsmModel, what: string, state: int) =
  if state notin 0 ..< m.states.len:
    errors.add(
      "FsmModel " & what & " " & $state & " is out of range (0 ..< " & $m.states.len & ")"
    )

func needId(errors: var seq[string], what: string, id, count: int) =
  if id notin 0 ..< count:
    errors.add("FsmModel " & what & " " & $id & " is out of range")

func needPart(errors: var seq[string], what: string, part: int) =
  if part notin 0 .. maxPartIndex:
    errors.add(
      "FsmModel " & what & " " & $part & " is out of range (0 .. " & $maxPartIndex & ")"
    )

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

func checkProvenance(errors: var seq[string], m: FsmModel) =
  ## The part of each trigger and guard of a composed product.
  if m.triggerPart.len != 0 and m.triggerPart.len != m.triggers.len:
    errors.add("FsmModel triggerPart length must be 0 or " & $m.triggers.len)
  for part in m.triggerPart:
    errors.needPart("triggerPart entry", part)
  if m.guardPart.len != 0 and m.guardPart.len != m.guards.len:
    errors.add("FsmModel guardPart length must be 0 or " & $m.guards.len)
  if m.triggerPart.len > 0 and m.guards.len > 0 and m.guardPart.len == 0:
    errors.add(
      "FsmModel has triggerPart provenance and guards, so guardPart must have length " &
        $m.guards.len
    )
  for part in m.guardPart:
    errors.needPart("guardPart entry", part)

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
  for part in tr.partsStepped:
    errors.needPart("transition partsStepped entry", part)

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
  result.checkProvenance(m)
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
