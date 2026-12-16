## Type-erased machine model (`FsmModel`).
##
## `toModel` converts any typed `FsmMachine[S, T, G, E]` into an integer-indexed
## `FsmModel` retaining names, transitions, regions, and guard constraints.
## Algorithms that operate across heterogeneous machines—such as rendering,
## behavioral equivalence, and multi-machine composition—work on `FsmModel`.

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

  FsmModelRegion* = object
    ## Type-erased region using integer ordinals.
    name*: string
    states*: FsmBits
    entries*: seq[int]
    exits*: seq[int]

  FsmModel* = object
    ## Type-erased machine table with names, transitions, regions, and guard
    ## constraints.
    states*, triggers*, guards*, effects*: seq[string]
    initial*: int
    startEffects*: seq[int]
    final*: FsmBits
    expectFinal*: bool
      ## True when the machine or composed circuit declares final states
      ## (even if no final state is reachable in `final`).
    regions*: seq[FsmModelRegion]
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
    var n = b.words.len
    while n > 0 and b.words[n - 1] == 0'u64:
      dec n
    b.words.setLen(n)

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

func trim(b: var FsmBits) {.inline.} =
  var n = b.words.len
  while n > 0 and b.words[n - 1] == 0'u64:
    dec n
  b.words.setLen(n)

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
  var last = a.words.len
  while last > 0 and a.words[last - 1] == 0'u64:
    dec last
  var h: Hash = 0
  for w in 0 ..< last:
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
  effectIndex(FsmMachine[S, T, G, E], effect)

func triggerIndex*[S, T, G, E, V](
    M: typedesc[FsmMachine[S, T, G, E]], trigger: V
): int =
  ## Ordinal of `trigger` in machines of type `M`.
  when V is T:
    ord(trigger)
  else:
    {.error: "value is not a trigger of this machine".}

func triggerIndex*[S, T, G, E, V](m: FsmMachine[S, T, G, E], trigger: V): int =
  triggerIndex(FsmMachine[S, T, G, E], trigger)

func namesOf(T: typedesc[enum]): seq[string] =
  for value in T:
    result.add($value)

func toModel*[S, T, G, E](m: FsmMachine[S, T, G, E]): FsmModel =
  ## Converts `m` into a type-erased `FsmModel`.
  let stateCount = countOf(S)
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
    for effect in m.startEffects:
      result.startEffects.add(ord(effect))
  for state in m.final:
    result.final.incl(ord(state))
  result.expectFinal = m.final != {}
  for region in m.regions:
    var mr = FsmModelRegion(name: region.name)
    for s in region.states:
      mr.states.incl(ord(s))
    when E isnot FsmNoEffect:
      for e in region.entries:
        mr.entries.add(ord(e))
      for e in region.exits:
        mr.exits.add(ord(e))
    result.regions.add(mr)
  when G isnot FsmNoGuard:
    for group in m.exclusives:
      var bits: FsmBits
      for g in group:
        bits.incl(ord(g))
      result.exclusives.add(bits)
    for group in m.exhaustives:
      var bits: FsmBits
      for g in group:
        bits.incl(ord(g))
      result.exhaustives.add(bits)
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
    for rank, arrow in m.transitions(state):
      var tr = FsmModelTransition(
        target: ord(arrow.target),
        internal: arrow.internal,
        origin: m.origin(state, rank),
      )
      for trigger in arrow.triggers:
        tr.triggers.incl(ord(trigger))
      when G isnot FsmNoGuard:
        for guard in arrow.guards:
          tr.guards.add(ord(guard))
        for guard in arrow.negated:
          tr.negated.add(ord(guard))
      when E isnot FsmNoEffect:
        for effect in arrow.effects:
          tr.effects.add(ord(effect))
      result.transitions[s].add(tr)
    when E isnot FsmNoEffect:
      for effect in m.entryEffects(state):
        result.entries[s].add(ord(effect))
      for effect in m.exitEffects(state):
        result.exits[s].add(ord(effect))
    for trigger in m.triggers(state):
      result.stateTriggers[s].incl(ord(trigger))
    if state in usedStates:
      for trigger in m.ambientOf(state):
        result.ambient[s].incl(ord(trigger))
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

func isValidFacts*(m: FsmModel, candidate, facts: FsmBits): bool =
  ## True when `facts` (a subset of `candidate`) can be extended to a full
  ## truth assignment satisfying all guard constraints of `m`.
  ## Matches `FsmMachine.isValidFacts(candidate, facts)` parameter order.
  solveGuardConstraints(
    m.exclusives, m.exhaustives, m.implications, facts, candidate - facts
  )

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
  for mask in 0 ..< (1 shl cand.len):
    var tBits, fBits: FsmBits
    for i, g in cand:
      if (mask and (1 shl i)) != 0:
        tBits.incl(g)
      else:
        fBits.incl(g)
    if not m.isSatisfiable(tBits, fBits):
      continue
    var matched = false
    for prev in earlier:
      if prev.guards <= tBits and prev.negated <= fBits:
        matched = true
        break
    if not matched:
      return false
  true

func stepEffects*(m: FsmModel, state: int, tr: FsmModelTransition): seq[int] =
  ## Effect ids executed when stepping along `tr` out of `state`, in exact
  ## runtime order: state exits, left region exits (reverse order), transition
  ## effects, entered region entries (forward order), target state entries.
  if tr.internal:
    return tr.effects
  result = m.exits[state]
  for i in countdown(m.regions.high, 0):
    if state in m.regions[i].states and tr.target notin m.regions[i].states:
      result.add(m.regions[i].exits)
  result.add(tr.effects)
  for i in 0 .. m.regions.high:
    if state notin m.regions[i].states and tr.target in m.regions[i].states:
      result.add(m.regions[i].entries)
  result.add(m.entries[tr.target])

func startEffectsOf*(m: FsmModel): seq[int] =
  ## Effect ids executed on `start(m)` in exact runtime order: start effects,
  ## entered region entries containing `initial`, then `initial` state entries.
  result = m.startEffects
  for i in 0 .. m.regions.high:
    if m.initial in m.regions[i].states:
      result.add(m.regions[i].entries)
  result.add(m.entries[m.initial])

func validateModel*(m: FsmModel) =
  ## Validates structural invariants of a manually constructed or erased
  ## `FsmModel`, raising `AssertionDefect` on out-of-range indices or invalid
  ## table lengths instead of crashing later with `IndexDefect`.
  let n = m.states.len
  if n == 0:
    raiseAssert "FsmModel has no states"
  if m.initial notin 0 ..< n:
    raiseAssert "FsmModel initial state " & $m.initial & " is out of range (0 ..< " & $n & ")"
  if m.transitions.len != n or m.entries.len != n or m.exits.len != n or
      m.stateTriggers.len != n or m.ambient.len != n:
    raiseAssert "FsmModel per-state tables must have length " & $n
  for st in m.final:
    if st notin 0 ..< n:
      raiseAssert "FsmModel final state " & $st & " is out of range (0 ..< " & $n & ")"
  for st in m.declared:
    if st notin 0 ..< n:
      raiseAssert "FsmModel declared state " & $st & " is out of range (0 ..< " & $n & ")"
  for st in m.ambientDeclared:
    if st notin 0 ..< n:
      raiseAssert "FsmModel ambientDeclared state " & $st & " is out of range (0 ..< " & $n & ")"
  for e in m.startEffects:
    if e notin 0 ..< m.effects.len:
      raiseAssert "FsmModel start effect " & $e & " is out of range"
  for region in m.regions:
    for st in region.states:
      if st notin 0 ..< n:
        raiseAssert "FsmModel region state " & $st & " is out of range (0 ..< " & $n & ")"
    for e in region.entries:
      if e notin 0 ..< m.effects.len:
        raiseAssert "FsmModel region entry effect " & $e & " is out of range"
    for e in region.exits:
      if e notin 0 ..< m.effects.len:
        raiseAssert "FsmModel region exit effect " & $e & " is out of range"
  for group in m.exclusives:
    for g in group:
      if g notin 0 ..< m.guards.len:
        raiseAssert "FsmModel exclusive guard " & $g & " is out of range"
  for group in m.exhaustives:
    for g in group:
      if g notin 0 ..< m.guards.len:
        raiseAssert "FsmModel exhaustive guard " & $g & " is out of range"
  for (ga, gb) in m.implications:
    if ga notin 0 ..< m.guards.len or gb notin 0 ..< m.guards.len:
      raiseAssert "FsmModel implication guard is out of range"
  if m.triggerPart.len != 0 and m.triggerPart.len != m.triggers.len:
    raiseAssert "FsmModel triggerPart length must be 0 or " & $m.triggers.len
  for p in m.triggerPart:
    if p notin 0 .. 65535:
      raiseAssert "FsmModel triggerPart entry " & $p & " is out of range (0 .. 65535)"
  if m.guardPart.len != 0 and m.guardPart.len != m.guards.len:
    raiseAssert "FsmModel guardPart length must be 0 or " & $m.guards.len
  if m.triggerPart.len > 0 and m.guards.len > 0 and m.guardPart.len == 0:
    raiseAssert "FsmModel has triggerPart provenance and guards, so guardPart must have length " &
      $m.guards.len
  for p in m.guardPart:
    if p notin 0 .. 65535:
      raiseAssert "FsmModel guardPart entry " & $p & " is out of range (0 .. 65535)"
  for st in 0 ..< n:
    for t in m.stateTriggers[st]:
      if t notin 0 ..< m.triggers.len:
        raiseAssert "FsmModel state trigger " & $t & " is out of range"
    for t in m.ambient[st]:
      if t notin 0 ..< m.triggers.len:
        raiseAssert "FsmModel ambient trigger " & $t & " is out of range"
    for e in m.entries[st]:
      if e notin 0 ..< m.effects.len:
        raiseAssert "FsmModel entry effect " & $e & " is out of range"
    for e in m.exits[st]:
      if e notin 0 ..< m.effects.len:
        raiseAssert "FsmModel exit effect " & $e & " is out of range"
    for tr in m.transitions[st]:
      if tr.target notin 0 ..< n:
        raiseAssert "FsmModel transition target " & $tr.target & " is out of range (0 ..< " & $n & ")"
      if tr.internal and tr.target != st:
        raiseAssert "FsmModel internal transition in state " & $st & " must target " & $st & ", got " & $tr.target
      for t in tr.triggers:
        if t notin 0 ..< m.triggers.len:
          raiseAssert "FsmModel trigger " & $t & " is out of range"
      for g in tr.guards:
        if g notin 0 ..< m.guards.len:
          raiseAssert "FsmModel guard " & $g & " is out of range"
      for g in tr.negated:
        if g notin 0 ..< m.guards.len:
          raiseAssert "FsmModel negated guard " & $g & " is out of range"
      for e in tr.effects:
        if e notin 0 ..< m.effects.len:
          raiseAssert "FsmModel effect " & $e & " is out of range"
      for p in tr.partsStepped:
        if p notin 0 .. 65535:
          raiseAssert "FsmModel transition partsStepped entry " & $p &
            " is out of range (0 .. 65535)"
