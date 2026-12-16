## Multi-machine composition engine (`FsmCircuit`, `FsmWire`, `FsmProduct`, `compose`).
##
## A `FsmCircuit` connects multiple `FsmModel` parts via `FsmWire`s mapping an
## effect of one part to a trigger of another (or itself). `compose` computes
## the reachable product state space over FIFO event cascades—matching the
## runtime cascade semantics of `fefsm/fsm_driver`—and reports cross-machine
## defects:
##
## * `Incompatible` — a wired trigger arrives at a part with no matching transition.
## * `Livelock` — a cascade repeats a `(partStates, queue)` point or exceeds
##   `FsmMaxCascadeSteps`.
## * `TooManySteps` — a part evaluates guards in more steps of a cascade than
##   `occurrences` allows.
## * `GuardedStart` — the initial start cascade reaches a guarded transition.
## * `TooManyStates` — reachable product states exceeded `circuit.maxStates`
##   (default `FsmMaxProductStates`).
##
## `traps` and `deadEnds` detect product-level deadlocks.

{.push raises: [].}

import std/[algorithm, hashes, sets, strutils, tables]
import ./[fsm_core, fsm_erasure]
import ./private/texts

export fsm_erasure

const FsmMaxProductStates* = 65_536
  ## Default upper bound on reachable product states explored by `compose` when
  ## `FsmCircuit.maxStates` is `0`.

type
  FsmWire* = object
    ## Connects `effect` of `fromPart` to `trigger` of `toPart`.
    fromPart*, effect*, toPart*, trigger*: int

  FsmCircuit* = object
    ## Specification of multiple `FsmModel` parts wired together via `FsmWire`s.
    names*: seq[string]
    parts*: seq[FsmModel]
    wires*: seq[FsmWire]
    occurrences*: int ## Guard occurrences per part in a cascade (0 defaults to 1).
    open*: bool
      ## When true, wired triggers remain externally triggerable as inputs of
      ## the product (e.g., pub/sub broker events).
    maxStates*: int
      ## Upper bound on reachable product states explored by `compose`
      ## (`0` defaults to `FsmMaxProductStates`).

  FsmCompositionKind* {.pure.} = enum
    ## Class of cross-machine defect detected by `compose`.
    Incompatible
    Livelock
    TooManySteps
    GuardedStart
    TooManyStates

  FsmGuardFail* = object
    ## Guards of an earlier transition skipped in a move (at least one term
    ## failed).
    guards*: seq[int]
    negated*: seq[int]

  FsmCompositionFinding* = object
    ## Concrete cross-machine defect reported by `compose` with full state and guard context.
    kind*: FsmCompositionKind
    partStates*: seq[int]
    part*, state*, trigger*: int
    guards*: seq[int]
    negated*: seq[int]
    fails*: seq[FsmGuardFail]
    text*: string

  FsmProductTransition* = object
    ## Single transition of a composed `FsmProduct`, summarizing a full FIFO cascade.
    triggers*: seq[int]
    guards*: seq[int]
    negated*: seq[int]
    target*: int
    effects*: seq[int]
    origin*: FsmCodeOrigin
    partsStepped*: FsmBits
      ## Part indices that took a step during this cascade.

  FsmProductLayout* = object
    ## Index mapping between per-part trigger/guard/effect ordinals and flat product IDs.
    triggerOffsets*, guardOffsets*, guardCounts*, effectOffsets*: seq[int]
    occurrences*: int
    triggers*, guards*, effects*: int

  FsmProduct* = object
    ## Reachable product machine produced by `compose(circuit)`. Convert via
    ## `toModel(product)` for `verify`, `equivalent`, `toMermaid`, or `toDot`.
    layout*: FsmProductLayout
    stateNames*, triggerNames*, guardNames*, effectNames*: seq[string]
    partStates*: seq[seq[int]]
    initial*: int
    startEffects*: seq[int]
    reached*: seq[int]
    finals*: seq[int]
    finalParts*: seq[int]
    transitions*: Table[int, seq[FsmProductTransition]]
    stateTriggers*, ambient*: Table[int, FsmBits]
    exclusives*, exhaustives*: seq[FsmBits]
    implications*: seq[(int, int)]
    triggerPart*, guardPart*: seq[int]
      ## Flattened part provenance mapping each product trigger/guard id to its
      ## atomic part index (preserving inner parts across nested `compose`).
    findings*: seq[FsmCompositionFinding]

func layoutOf*(
    triggerCounts, guardCounts, effectCounts: openArray[int], occurrences: int
): FsmProductLayout =
  ## Computes a `FsmProductLayout` from per-part counts and guard `occurrences`.
  if occurrences < 1:
    raiseAssert "circuit requires occurrences >= 1"
  if occurrences > FsmMaxCascadeSteps:
    raiseAssert "circuit occurrences (" & $occurrences &
      ") exceeds FsmMaxCascadeSteps (" & $FsmMaxCascadeSteps & ")"
  if guardCounts.len != triggerCounts.len or effectCounts.len != triggerCounts.len:
    raiseAssert "layout counts mismatch: " & $triggerCounts.len & ", " &
      $guardCounts.len & ", " & $effectCounts.len
  result.occurrences = occurrences
  for i in 0 ..< triggerCounts.len:
    if triggerCounts[i] < 0 or guardCounts[i] < 0 or effectCounts[i] < 0:
      raiseAssert "layout counts must be non-negative"
    result.triggerOffsets.add(result.triggers)
    result.triggers += triggerCounts[i]
    result.guardOffsets.add(result.guards)
    result.guardCounts.add(guardCounts[i])
    result.guards += guardCounts[i] * occurrences
    result.effectOffsets.add(result.effects)
    result.effects += effectCounts[i]

func layoutOf*(parts: openArray[FsmModel], occurrences: int): FsmProductLayout =
  ## Computes a `FsmProductLayout` directly from `parts` and guard `occurrences`.
  var triggers, guards, effects: seq[int]
  for part in parts:
    triggers.add(part.triggers.len)
    guards.add(part.guards.len)
    effects.add(part.effects.len)
  layoutOf(triggers, guards, effects, occurrences)

func partCount(offsets: openArray[int], total, part: int): int =
  (if part < offsets.high: offsets[part + 1] else: total) - offsets[part]

func inRange(what: string, value, count: int) =
  if value notin 0 ..< count:
    raiseAssert what & " " & $value & " is out of range (0 ..< " & $count & ")"

func triggerId*(l: FsmProductLayout, part, trigger: int): int =
  ## Maps `(part, trigger)` ordinal to its flat product trigger ID.
  inRange("part", part, l.triggerOffsets.len)
  inRange("trigger", trigger, partCount(l.triggerOffsets, l.triggers, part))
  l.triggerOffsets[part] + trigger

func guardId*(l: FsmProductLayout, part, guard, occurrence: int): int =
  ## Maps `(part, guard, occurrence)` (1-based) to its flat product guard ID.
  inRange("part", part, l.guardOffsets.len)
  inRange("guard", guard, l.guardCounts[part])
  if occurrence notin 1 .. l.occurrences:
    raiseAssert "occurrence " & $occurrence & " is out of range (1 .. " &
      $l.occurrences & ")"
  l.guardOffsets[part] + (occurrence - 1) * l.guardCounts[part] + guard

func effectId*(l: FsmProductLayout, part, effect: int): int =
  ## Maps `(part, effect)` ordinal to its flat product effect ID.
  inRange("part", part, l.effectOffsets.len)
  inRange("effect", effect, partCount(l.effectOffsets, l.effects, part))
  l.effectOffsets[part] + effect

func partOf(offsets: openArray[int], id: int): int =
  result = offsets.high
  while result > 0 and offsets[result] > id:
    dec result

func splitTrigger*(l: FsmProductLayout, id: int): tuple[part, trigger: int] =
  ## Splits a flat product trigger `id` back into `(part, trigger)`.
  inRange("trigger id", id, l.triggers)
  let part = partOf(l.triggerOffsets, id)
  (part, id - l.triggerOffsets[part])

func splitGuard*(l: FsmProductLayout, id: int): tuple[part, guard, occurrence: int] =
  ## Splits a flat product guard `id` back into `(part, guard, occurrence)`.
  inRange("guard id", id, l.guards)
  let part = partOf(l.guardOffsets, id)
  if part notin 0 ..< l.guardCounts.len or l.guardCounts[part] <= 0:
    raiseAssert "FsmProductLayout has invalid guard count for part " & $part
  let rest = id - l.guardOffsets[part]
  (part, rest mod l.guardCounts[part], rest div l.guardCounts[part] + 1)

func splitEffect*(l: FsmProductLayout, id: int): tuple[part, effect: int] =
  ## Splits a flat product effect `id` back into `(part, effect)`.
  inRange("effect id", id, l.effects)
  let part = partOf(l.effectOffsets, id)
  (part, id - l.effectOffsets[part])

func productNames(
    l: FsmProductLayout,
    partNames: openArray[string],
    parts: openArray[FsmModel],
): tuple[triggers, guards, effects: seq[string]] =
  result.triggers.setLen(l.triggers)
  result.guards.setLen(l.guards)
  result.effects.setLen(l.effects)
  var seenGuards: HashSet[string]
  for i, part in partNames:
    for t, trigger in parts[i].triggers:
      result.triggers[l.triggerId(i, t)] = part & "." & trigger
    for occurrence in 1 .. l.occurrences:
      for g, guard in parts[i].guards:
        var gName =
          part & "." & guard & (if occurrence > 1: "#" & $occurrence else: "")
        if gName in seenGuards:
          var dup = 2
          while (gName & "@" & $dup) in seenGuards:
            inc dup
          gName &= "@" & $dup
        seenGuards.incl(gName)
        result.guards[l.guardId(i, g, occurrence)] = gName
    for e, effect in parts[i].effects:
      result.effects[l.effectId(i, e)] = part & "." & effect

type
  TrailStep = object
    part, state, trigger, rank: int

  Branch = object
    partStates: seq[int]
    head: int
    guards: seq[int]
    negated: seq[int]
    fails: seq[FsmGuardFail]
    effects: FsmBits
    totalSteps: int
    guardSteps: seq[int]
    origin: FsmCodeOrigin

  Outcome = object
    guards: seq[int]
    negated: seq[int]
    partStates: seq[int]
    effects: FsmBits
    origin: FsmCodeOrigin
    partsStepped: FsmBits

  Point = object
    partStates: seq[int]
    head, tail: int
    key: (Hash, uint64, int)

  Expander = object
    layout: FsmProductLayout
    partBase: seq[int]
    wiresFrom: seq[seq[seq[FsmWire]]]
    outcomes: seq[Outcome]
    findings: seq[FsmCompositionFinding]
    seen: HashSet[
      (FsmCompositionKind, int, int, int, seq[int], seq[int], seq[FsmGuardFail])
    ]
    names: seq[string]
    parents: seq[int]
    labels: seq[string]
    current: int
    guardNames: seq[string]
    queue: seq[(int, int)]
    sums: seq[uint64]
    powers: seq[uint64]
    points: seq[Point]
    history: Table[(Hash, uint64, int), seq[int]]
    trail: seq[TrailStep]

const radix = 0x100000001B3'u64

func hashOf(trigger: (int, int)): uint64 =
  uint64(trigger[0]) * 0x9E3779B97F4A7C15'u64 + uint64(trigger[1]) + 1

proc reset(x: var Expander) =
  x.queue.setLen(0)
  x.sums = @[0'u64]
  if x.powers.len == 0:
    x.powers.add(1)

proc push(x: var Expander, trigger: (int, int)) =
  x.queue.add(trigger)
  x.sums.add(x.sums[^1] * radix + hashOf(trigger))
  if x.powers.len < x.sums.len:
    x.powers.add(x.powers[^1] * radix)

proc cut(x: var Expander, count: int) =
  x.queue.setLen(count)
  x.sums.setLen(count + 1)

func waitHash(x: Expander, head, tail: int): uint64 =
  x.sums[tail] - x.sums[head] * x.powers[tail - head]

func pointOf(x: Expander, b: Branch): Point =
  let tail = x.queue.len
  Point(
    partStates: b.partStates,
    head: b.head,
    tail: tail,
    key: (hash(b.partStates), x.waitHash(b.head, tail), tail - b.head),
  )

func repeats(x: Expander, point: Point): bool =
  for i in x.history.getOrDefault(point.key):
    let earlier = x.points[i]
    if earlier.partStates != point.partStates:
      continue
    var same = true
    for k in 0 ..< point.tail - point.head:
      if x.queue[earlier.head + k] != x.queue[point.head + k]:
        same = false
        break
    if same:
      return true
  false

proc enter(x: var Expander, point: Point) =
  x.points.add(point)
  x.history.mgetOrPut(point.key, @[]).add(x.points.high)

proc leave(x: var Expander) =
  let point = x.points.pop()
  let count = x.history.mgetOrPut(point.key, @[]).len - 1
  if count <= 0:
    x.history.del(point.key)
  else:
    x.history.mgetOrPut(point.key, @[]).setLen(count)

func addSorted(values: var seq[int], value: int) =
  let at = values.lowerBound(value)
  if at >= values.len or values[at] != value:
    values.insert(value, at)

func partStatesText(net: FsmCircuit, partStates: openArray[int]): string =
  var names: seq[string]
  for i, state in partStates:
    names.add(net.parts[i].states[state])
  "(" & names.join(", ") & ")"

func trailText(net: FsmCircuit, trail: openArray[TrailStep]): string =
  var texts: seq[string]
  for step in trail:
    template part(): untyped =
      net.parts[step.part]

    let name = net.names[step.part]
    if step.rank < 0:
      texts.add(
        name & " in " & part.states[step.state] & " ignores " &
          part.triggers[step.trigger]
      )
    else:
      let tr = part.transitions[step.state][step.rank]
      let arrow =
        name & ": " & part.states[step.state] & " -- " & part.triggers[step.trigger]
      texts.add(
        if tr.internal: arrow else: arrow & " --> " & part.states[tr.target]
      )
  texts.join("; ")

func pathText(x: Expander, id: int): string =
  if id < 0:
    return "circuit start"
  var hops: seq[int]
  var at = id
  while x.parents[at] >= 0:
    hops.add(at)
    at = x.parents[at]
  result = x.names[at]
  for i in countdown(hops.high, 0):
    result &= " -- " & x.labels[hops[i]] & " --> " & x.names[hops[i]]

func factsText(x: Expander, b: Branch): string =
  var facts: seq[string]
  for g in b.guards:
    facts.add(x.guardNames[g] & " holds")
  for g in b.negated:
    facts.add("!" & x.guardNames[g])
  for fail in b.fails:
    var terms: seq[string]
    for g in fail.guards:
      terms.add(x.guardNames[g])
    for g in fail.negated:
      terms.add("!" & x.guardNames[g])
    if terms.len == 1:
      if fail.guards.len == 1:
        facts.add(x.guardNames[fail.guards[0]] & " does not hold")
      else:
        facts.add(x.guardNames[fail.negated[0]] & " holds")
    elif terms.len > 1:
      facts.add("not (" & terms.join(" and ") & ")")
  if facts.len > 0:
    result = " Facts: " & facts.join("; ") & "."

proc find(
    x: var Expander,
    net: FsmCircuit,
    kind: FsmCompositionKind,
    b: Branch,
    part, state, trigger: int,
    boundLimit = 0,
    boundUnit = "steps",
) =
  let key = (kind, part, state, trigger, b.guards, b.negated, b.fails)
  if x.seen.containsOrIncl(key):
    return
  let partName = net.names[part]
  let where =
    if x.current < 0:
      partStatesText(net, b.partStates) & " at circuit start"
    else:
      partStatesText(net, b.partStates)
  let what =
    case kind
    of FsmCompositionKind.GuardedStart:
      "guarded start: in " & where & ", wired trigger " & partName & "." &
        net.parts[part].triggers[trigger] & " hits a guarded transition in " &
        partName & "." & net.parts[part].states[state] & "."
    of FsmCompositionKind.Incompatible:
      "incompatible: in " & where & ", wired trigger " & partName & "." &
        net.parts[part].triggers[trigger] & " is unhandled in " & partName & "." &
        net.parts[part].states[state] & " for some facts."
    of FsmCompositionKind.Livelock:
      if boundLimit > 0:
        "livelock: in " & where & ", cascade exceeded " & $boundLimit &
          " " & boundUnit & " at " & partName & "." & net.parts[part].states[state] & "."
      else:
        "livelock: in " & where & ", wired triggers form a cycle at " & partName & "." &
          net.parts[part].states[state] & "."
    of FsmCompositionKind.TooManySteps:
      "too many steps: in " & where & ", " & partName & " evaluated guards in more than " &
        $x.layout.occurrences & " steps of a single cascade."
    of FsmCompositionKind.TooManyStates:
      "too many states: product state space exceeded " & $boundLimit & " reachable states."
  x.findings.add(
    FsmCompositionFinding(
      kind: kind,
      partStates: b.partStates,
      part: part,
      state: state,
      trigger: trigger,
      guards: b.guards,
      negated: b.negated,
      fails: b.fails,
      text:
        what & x.factsText(b) & " Steps: " & trailText(net, x.trail) & ". Path: " &
        x.pathText(x.current),
    )
  )

type
  ExpandPhase = enum
    epInit
    epRows
    epAfterRow
    epAfterIncompatible

  ExpandFrame = object
    b: Branch
    first: bool
    phase: ExpandPhase
    p, s, t, k: int
    point: Point
    counted: bool
    covered: bool
    evaluatedAnyGuard: bool
    rowIdx: int
    passed: seq[FsmGuardFail]
    passedLocal: seq[tuple[guards, negated: FsmBits]]
    curHasGuards: bool
    curPosIds: seq[int]
    curNegIds: seq[int]
    curPosBits: FsmBits
    curNegBits: FsmBits

proc expand(x: var Expander, net: FsmCircuit, initialBranch: Branch, first: bool) =
  # Explicit heap stack avoids native stack overflows (e.g. 1 MB Windows stacks)
  # and Nim VM call-depth limits when exploring long cascades up to deliveryLimit.
  var stack = @[ExpandFrame(b: initialBranch, first: first, phase: epInit)]
  while stack.len > 0:
    let top = stack.high
    case stack[top].phase
    of epInit:
      if stack[top].b.head >= x.queue.len:
        var stepped: FsmBits
        for step in x.trail:
          let base = x.partBase[step.part]
          template stepPart(): untyped =
            net.parts[step.part]

          if step.rank >= 0 and
              not stepPart.transitions[step.state][step.rank].partsStepped.isEmpty:
            for innerP in stepPart.transitions[step.state][step.rank].partsStepped:
              stepped.incl(base + innerP)
          elif step.trigger in 0 ..< stepPart.triggerPart.len:
            stepped.incl(base + stepPart.triggerPart[step.trigger])
          else:
            stepped.incl(base)
        x.outcomes.add(
          Outcome(
            guards: move(stack[top].b.guards),
            negated: move(stack[top].b.negated),
            partStates: move(stack[top].b.partStates),
            effects: move(stack[top].b.effects),
            origin: move(stack[top].b.origin),
            partsStepped: stepped,
          )
        )
        discard stack.pop()
        continue

      let (p, t) = x.queue[stack[top].b.head]
      template part(): untyped =
        net.parts[p]

      let s = stack[top].b.partStates[p]
      let point = x.pointOf(stack[top].b)
      if x.repeats(point):
        x.find(net, FsmCompositionKind.Livelock, stack[top].b, p, s, t)
        discard stack.pop()
        continue

      var counted = false
      if s notin part.final and (t in part.stateTriggers[s] or t in part.ambient[s]):
        for tr in part.transitions[s]:
          if t in tr.triggers:
            let posBits = toBits(tr.guards)
            let negBits = toBits(tr.negated)
            if (posBits * negBits).isEmpty:
              counted = true
              break
      if counted and stack[top].b.totalSteps >= FsmMaxCascadeSteps:
        x.find(
          net, FsmCompositionKind.Livelock, stack[top].b, p, s, t,
          boundLimit = FsmMaxCascadeSteps, boundUnit = "steps",
        )
        discard stack.pop()
        continue
      let deliveryLimit = min(max(FsmMaxCascadeSteps * 3, 64), 1536)
      let wiredDeliveries = if x.current >= 0: x.trail.len - 1 else: x.trail.len
      if wiredDeliveries >= deliveryLimit:
        x.find(
          net, FsmCompositionKind.Livelock, stack[top].b, p, s, t,
          boundLimit = deliveryLimit, boundUnit = "wired trigger deliveries",
        )
        discard stack.pop()
        continue

      stack[top].p = p
      stack[top].s = s
      stack[top].t = t
      stack[top].k = stack[top].b.guardSteps[p] + 1
      stack[top].point = point
      stack[top].counted = counted
      stack[top].rowIdx = 0
      stack[top].phase = epRows

    of epAfterRow:
      x.trail.setLen(x.trail.len - 1)
      x.leave()
      x.cut(stack[top].point.tail)
      if not stack[top].curHasGuards:
        discard stack.pop()
        continue
      stack[top].passed.add(
        FsmGuardFail(
          guards: move(stack[top].curPosIds),
          negated: move(stack[top].curNegIds),
        )
      )
      stack[top].passedLocal.add(
        (move(stack[top].curPosBits), move(stack[top].curNegBits))
      )
      inc stack[top].rowIdx
      stack[top].phase = epRows

    of epRows:
      let p = stack[top].p
      let s = stack[top].s
      let t = stack[top].t
      let k = stack[top].k
      template part(): untyped =
        net.parts[p]

      var pushedChild = false
      var earlyReturn = false
      if stack[top].counted:
        while stack[top].rowIdx < part.transitions[s].len:
          let i = stack[top].rowIdx
          template tr(): untyped =
            part.transitions[s][i]

          if t notin tr.triggers:
            inc stack[top].rowIdx
            continue
          let posBits = toBits(tr.guards)
          let negBits = toBits(tr.negated)
          if not (posBits * negBits).isEmpty:
            inc stack[top].rowIdx
            continue
          if stack[top].passedLocal.len > 0 and
              part.allValidFactsCovered(stack[top].passedLocal):
            stack[top].covered = true
            break
          let hasGuards = tr.guards.len > 0 or tr.negated.len > 0
          if hasGuards:
            if x.current < 0:
              x.find(net, FsmCompositionKind.GuardedStart, stack[top].b, p, s, t)
              earlyReturn = true
              break
            if k > x.layout.occurrences:
              x.find(net, FsmCompositionKind.TooManySteps, stack[top].b, p, s, t)
              earlyReturn = true
              break
            stack[top].evaluatedAnyGuard = true
          if not part.isTransitionSatisfiable(tr, stack[top].passedLocal):
            inc stack[top].rowIdx
            continue
          let didEvalGuards = hasGuards or stack[top].evaluatedAnyGuard
          var next = stack[top].b
          next.head.inc
          next.totalSteps.inc
          if didEvalGuards:
            next.guardSteps[p] = k
          next.fails.add(stack[top].passed)
          var posIds, negIds: seq[int]
          for g in tr.guards:
            let id = x.layout.guardId(p, g, k)
            posIds.add(id)
            next.guards.addSorted(id)
          for g in tr.negated:
            let id = x.layout.guardId(p, g, k)
            negIds.add(id)
            next.negated.addSorted(id)
          next.partStates[p] = tr.target
          if stack[top].first:
            next.origin = tr.origin
          for effect in part.stepEffects(s, tr):
            next.effects.incl(x.layout.effectId(p, effect))
            for wire in x.wiresFrom[p][effect]:
              x.push((wire.toPart, wire.trigger))
          x.enter(stack[top].point)
          x.trail.add(TrailStep(part: p, state: s, trigger: t, rank: i))
          stack[top].curHasGuards = hasGuards
          stack[top].curPosIds = move(posIds)
          stack[top].curNegIds = move(negIds)
          stack[top].curPosBits = posBits
          stack[top].curNegBits = negBits
          stack[top].phase = epAfterRow
          stack.add(ExpandFrame(b: move(next), first: false, phase: epInit))
          pushedChild = true
          break

      if pushedChild:
        continue
      if earlyReturn:
        discard stack.pop()
        continue

      if not stack[top].covered and stack[top].passedLocal.len > 0 and
          part.allValidFactsCovered(stack[top].passedLocal):
        stack[top].covered = true
      if stack[top].covered or stack[top].first:
        discard stack.pop()
        continue

      var next = stack[top].b
      next.fails.add(stack[top].passed)
      x.find(net, FsmCompositionKind.Incompatible, next, p, s, t)
      next.head.inc
      if stack[top].counted:
        next.totalSteps.inc
        if stack[top].evaluatedAnyGuard:
          next.guardSteps[p] = k
      x.enter(stack[top].point)
      x.trail.add(TrailStep(part: p, state: s, trigger: t, rank: -1))
      stack[top].phase = epAfterIncompatible
      stack.add(ExpandFrame(b: move(next), first: false, phase: epInit))

    of epAfterIncompatible:
      x.trail.setLen(x.trail.len - 1)
      x.leave()
      discard stack.pop()

func merged(rows: seq[FsmProductTransition]): seq[FsmProductTransition] =
  var count: Table[int, int]
  for row in rows:
    count.mgetOrPut(row.triggers[0], 0).inc
  var kept: Table[(int, seq[int], FsmBits), int]
  for row in rows:
    if count.getOrDefault(row.triggers[0]) == 1 and row.guards.len == 0 and
        row.negated.len == 0:
      let key = (row.target, row.effects, row.partsStepped)
      let at = kept.getOrDefault(key, -1)
      if at >= 0:
        result[at].triggers.add(row.triggers[0])
        if result[at].origin != row.origin:
          result[at].origin = FsmCodeOrigin()
        continue
      kept[key] = result.len
    result.add(row)

proc compose*(net: FsmCircuit): FsmProduct =
  ## Computes the reachable `FsmProduct` of `net` and deduplicated composition
  ## findings (reporting the first finding per kind, part, state, trigger, and
  ## guard facts). Exploration stops at product states where every part that
  ## declares final states (`finalParts`) has reached one of its final states.
  if net.parts.len == 0:
    raiseAssert "circuit has no parts"
  if net.names.len != net.parts.len:
    raiseAssert "circuit has " & $net.names.len & " names but " & $net.parts.len & " parts"
  for p, part in net.parts:
    validateModel(part)
    if part.hasConstraints and not part.isSatisfiable(FsmBits(), FsmBits()):
      raiseAssert "circuit part `" & net.names[p] & "` has contradictory guard constraints"
  var seenNames: HashSet[string]
  for name in net.names:
    if name.len == 0:
      raiseAssert "circuit part names must be non-empty"
    if '.' in name:
      raiseAssert "circuit part name `" & name & "` must not contain `.`"
    if seenNames.containsOrIncl(name):
      raiseAssert "duplicate circuit part name `" & name & "`"
  if net.occurrences < 0:
    raiseAssert "circuit occurrences must be >= 0"
  if net.occurrences > FsmMaxCascadeSteps:
    raiseAssert "circuit occurrences (" & $net.occurrences &
      ") exceeds FsmMaxCascadeSteps (" & $FsmMaxCascadeSteps & ")"
  if net.maxStates < 0:
    raiseAssert "circuit maxStates must be >= 0"
  let stateLimit = if net.maxStates == 0: FsmMaxProductStates else: net.maxStates
  let occ = if net.occurrences == 0: 1 else: net.occurrences
  var seenWires: HashSet[(int, int, int, int)]
  for wire in net.wires:
    if wire.fromPart notin 0 ..< net.parts.len or wire.toPart notin 0 ..< net.parts.len:
      raiseAssert "wire part index out of range (" & $wire.fromPart & " -> " &
        $wire.toPart & " for " & $net.parts.len & " parts)"
    if wire.effect notin 0 ..< net.parts[wire.fromPart].effects.len:
      raiseAssert "wire effect " & $wire.effect & " out of range for part " &
        net.names[wire.fromPart]
    if wire.trigger notin 0 ..< net.parts[wire.toPart].triggers.len:
      raiseAssert "wire trigger " & $wire.trigger & " out of range for part " &
        net.names[wire.toPart]
    let wKey = (wire.fromPart, wire.effect, wire.toPart, wire.trigger)
    if seenWires.containsOrIncl(wKey):
      raiseAssert "duplicate wire from " & net.names[wire.fromPart] & "." &
        net.parts[wire.fromPart].effects[wire.effect] & " to " &
        net.names[wire.toPart] & "." & net.parts[wire.toPart].triggers[wire.trigger]

  let layout = layoutOf(net.parts, occ)
  result.layout = layout
  let names = productNames(layout, net.names, net.parts)
  result.triggerNames = names.triggers
  result.guardNames = names.guards
  result.effectNames = names.effects

  # Propagate part guard constraints into product guard ids per occurrence.
  for p, part in net.parts:
    for k in 1 .. occ:
      for group in part.exclusives:
        var bits: FsmBits
        for g in group:
          bits.incl(layout.guardId(p, g, k))
        result.exclusives.add(bits)
      for group in part.exhaustives:
        var bits: FsmBits
        for g in group:
          bits.incl(layout.guardId(p, g, k))
        result.exhaustives.add(bits)
      for (a, b) in part.implications:
        result.implications.add((layout.guardId(p, a, k), layout.guardId(p, b, k)))

  var partBase = newSeq[int](net.parts.len)
  var nextPartId = 0
  for p, part in net.parts:
    partBase[p] = nextPartId
    var span = 1
    if part.triggerPart.len > 0 or part.guardPart.len > 0:
      var maxInner = 0
      for ip in part.triggerPart:
        if ip > maxInner:
          maxInner = ip
      for ip in part.guardPart:
        if ip > maxInner:
          maxInner = ip
      for stRows in part.transitions:
        for tr in stRows:
          for ip in tr.partsStepped:
            if ip > maxInner:
              maxInner = ip
      span = maxInner + 1
    nextPartId += span
  result.triggerPart.setLen(result.triggerNames.len)
  for t in 0 ..< result.triggerNames.len:
    let (p, localT) = layout.splitTrigger(t)
    result.triggerPart[t] =
      partBase[p] + (if localT < net.parts[p].triggerPart.len: net.parts[p].triggerPart[localT] else: 0)
  result.guardPart.setLen(result.guardNames.len)
  for g in 0 ..< result.guardNames.len:
    let (p, localG, _) = layout.splitGuard(g)
    result.guardPart[g] =
      partBase[p] + (if localG < net.parts[p].guardPart.len: net.parts[p].guardPart[localG] else: 0)

  var x = Expander(layout: layout, partBase: partBase, guardNames: result.guardNames)
  var wired: seq[FsmBits]
  for p, part in net.parts:
    x.wiresFrom.add(newSeq[seq[FsmWire]](part.effects.len))
    wired.add(FsmBits())
  for wire in net.wires:
    x.wiresFrom[wire.fromPart][wire.effect].add(wire)
    wired[wire.toPart].incl(wire.trigger)

  var ending: seq[int]
  for p, part in net.parts:
    if not part.final.isEmpty or part.expectFinal:
      ending.add(p)
  result.finalParts = ending

  proc isFinal(partStates: openArray[int]): bool =
    if ending.len == 0:
      return false
    for p in ending:
      if partStates[p] notin net.parts[p].final:
        return false
    true

  var initial: seq[int]
  for part in net.parts:
    initial.add(part.initial)

  var start = Branch(partStates: initial, guardSteps: newSeq[int](net.parts.len))
  x.reset()
  for p, part in net.parts:
    for effect in part.startEffectsOf():
      start.effects.incl(layout.effectId(p, effect))
      for wire in x.wiresFrom[p][effect]:
        x.push((wire.toPart, wire.trigger))
  x.current = -1
  x.expand(net, start, first = false)
  if x.outcomes.len == 1:
    initial = x.outcomes[0].partStates
    result.startEffects = x.outcomes[0].effects.members()
  else:
    result.startEffects = start.effects.members()

  result.initial = 0
  var numbers = {initial: 0}.toTable
  result.partStates.add(initial)
  x.names.add(partStatesText(net, initial))
  x.parents.add(-1)
  x.labels.add("")

  var id = 0
  var stateLimitHit = false
  while id < result.partStates.len:
    let partStates = result.partStates[id]
    result.reached.add(id)
    if isFinal(partStates):
      result.finals.add(id)
      inc id
      continue
    var stateTrigs, amb: FsmBits
    for p in 0 ..< net.parts.len:
      let s = partStates[p]
      if s in net.parts[p].final:
        continue
      let internal = if net.open: FsmBits() else: wired[p]
      for t in net.parts[p].stateTriggers[s] - internal:
        stateTrigs.incl(layout.triggerId(p, t))
      for t in net.parts[p].ambient[s] - internal:
        amb.incl(layout.triggerId(p, t))
    result.stateTriggers[id] = stateTrigs
    result.ambient[id] = amb
    x.current = id
    var rows: seq[FsmProductTransition]
    for trigger in stateTrigs + amb:
      let (p, t) = layout.splitTrigger(trigger)
      x.outcomes.setLen(0)
      var guardSteps = newSeq[int](net.parts.len)
      x.reset()
      x.push((p, t))
      x.expand(net, Branch(partStates: partStates, guardSteps: guardSteps), first = true)
      for outcome in x.outcomes:
        var target = numbers.getOrDefault(outcome.partStates, -1)
        if target < 0:
          if result.partStates.len >= stateLimit:
            if not stateLimitHit:
              stateLimitHit = true
              x.findings.add(
                FsmCompositionFinding(
                  kind: FsmCompositionKind.TooManyStates,
                  partStates: outcome.partStates,
                  part: p,
                  state: partStates[p],
                  trigger: t,
                  text:
                    "too many states: product state space exceeded " & $stateLimit &
                    " reachable states at " & partStatesText(net, outcome.partStates) &
                    ". Path: " & x.pathText(id),
                )
              )
            continue
          target = result.partStates.len
          numbers[outcome.partStates] = target
          result.partStates.add(outcome.partStates)
          x.names.add(partStatesText(net, outcome.partStates))
          x.parents.add(id)
          var posN, negN: seq[string]
          for g in outcome.guards:
            posN.add(result.guardNames[g])
          for g in outcome.negated:
            negN.add(result.guardNames[g])
          x.labels.add(arrowLabel([result.triggerNames[trigger]], posN, negN, []))
        rows.add(
          FsmProductTransition(
            triggers: @[trigger],
            guards: outcome.guards,
            negated: outcome.negated,
            target: target,
            effects: outcome.effects.members(),
            origin: outcome.origin,
            partsStepped: outcome.partsStepped,
          )
        )
    result.transitions[id] = merged(rows)
    inc id
  result.stateNames = move(x.names)
  result.findings = x.findings

func `$`*(finding: FsmCompositionFinding): string =
  finding.text

func `$`*(findings: seq[FsmCompositionFinding]): string =
  var list: seq[string]
  for finding in findings:
    list.add($finding)
  list.join("\n")

func toModel*(product: FsmProduct): FsmModel =
  ## Converts a composed `FsmProduct` into a `FsmModel` for `verify`,
  ## `equivalent`, `toMermaid`, or `toDot`.
  ##
  ## Check `product.findings.len == 0` first: cascades halted by `Livelock`,
  ## `TooManySteps`, `GuardedStart`, or `TooManyStates` omit those failed or
  ## truncated branches from the product transitions. Sets `expectFinal` when `product.finalParts.len > 0`
  ## so `verify(toModel(product))` detects `Trap` even when zero final product
  ## states are reachable. Cascade effects are stored as a deduplicated id set
  ## (not execution order); keep flat circuits when wire ordering matters.
  let count = product.stateNames.len
  for id in product.reached:
    if id notin 0 ..< count:
      raiseAssert "FsmProduct reached state " & $id & " is out of range (0 ..< " & $count & ")"
  result.states = product.stateNames
  result.triggers = product.triggerNames
  result.guards = product.guardNames
  result.effects = product.effectNames
  result.initial = product.initial
  result.startEffects = product.startEffects
  result.final = toBits(product.finals)
  result.expectFinal = product.finalParts.len > 0
  result.exclusives = product.exclusives
  result.exhaustives = product.exhaustives
  result.implications = product.implications
  if product.triggerPart.len == product.triggerNames.len and
      product.guardPart.len == product.guardNames.len and
      (product.triggerPart.len > 0 or product.guardPart.len > 0):
    result.triggerPart = product.triggerPart
    result.guardPart = product.guardPart
  elif product.layout.triggerOffsets.len > 0:
    result.triggerPart.setLen(product.triggerNames.len)
    for t in 0 ..< product.triggerNames.len:
      result.triggerPart[t] = product.layout.splitTrigger(t).part
    result.guardPart.setLen(product.guardNames.len)
    for g in 0 ..< product.guardNames.len:
      result.guardPart[g] = product.layout.splitGuard(g).part
  result.transitions.setLen(count)
  result.entries.setLen(count)
  result.exits.setLen(count)
  result.stateTriggers.setLen(count)
  result.ambient.setLen(count)
  for id in product.reached:
    if id in result.final:
      continue
    for row in product.transitions.getOrDefault(id):
      result.transitions[id].add(
        FsmModelTransition(
          triggers: toBits(row.triggers),
          guards: row.guards,
          negated: row.negated,
          target: row.target,
          effects: row.effects,
          origin: row.origin,
          partsStepped: row.partsStepped,
        )
      )
    result.stateTriggers[id] = product.stateTriggers.getOrDefault(id)
    result.ambient[id] = product.ambient.getOrDefault(id)
    result.declared.incl(id)

func names(ids: openArray[int], all: openArray[string]): seq[string] =
  for id in ids:
    result.add(all[id])

func lexical(a, b: seq[int]): int =
  for i in 0 ..< a.len:
    if a[i] != b[i]:
      return cmp(a[i], b[i])

func lines*(product: FsmProduct): seq[string] =
  if product.startEffects.len > 0:
    result.add(
      startLine(
        product.stateNames[product.initial],
        names(product.startEffects, product.effectNames),
      )
    )
  let final = toBits(product.finals)
  var ids = product.reached
  ids.sort(
    proc(a, b: int): int =
      lexical(product.partStates[a], product.partStates[b])
  )
  for id in ids:
    if id in final:
      continue
    for row in product.transitions.getOrDefault(id):
      let label = arrowLabel(
        names(row.triggers, product.triggerNames),
        names(row.guards, product.guardNames),
        names(row.negated, product.guardNames),
        names(row.effects, product.effectNames),
      )
      result.add(
        product.stateNames[id] & " -- " & label & " --> " &
          product.stateNames[row.target]
      )

func `$`*(product: FsmProduct): string =
  product.lines.join("\n")

func traps*(product: FsmProduct): seq[int] =
  ## Reached product states that cannot reach any final product state via local
  ## (non-ambient) triggers. Returns empty when the circuit has no parts with
  ## final states (`product.finalParts.len == 0`). When `finalParts.len > 0`
  ## and no final product state is reachable at all, returns every reached state.
  if product.finalParts.len == 0:
    return
  var sources = newSeq[seq[int]](product.stateNames.len)
  for id in product.reached:
    let trigs = product.stateTriggers.getOrDefault(id)
    for row in product.transitions.getOrDefault(id):
      for trigger in row.triggers:
        if trigger in trigs:
          sources[row.target].add(id)
          break
  var finishes = newSeq[bool](product.stateNames.len)
  var queue: seq[int]
  for id in product.finals:
    finishes[id] = true
    queue.add(id)
  var head = 0
  while head < queue.len:
    let id = queue[head]
    inc head
    for source in sources[id]:
      if not finishes[source]:
        finishes[source] = true
        queue.add(source)
  for id in product.reached:
    if not finishes[id]:
      result.add(id)

func deadEnds*(product: FsmProduct): seq[int] =
  ## Reached non-final product states with no transition on any local trigger
  ## (whether or not the circuit has final parts).
  for id in product.reached:
    let trigs = product.stateTriggers.getOrDefault(id)
    var moves = false
    for row in product.transitions.getOrDefault(id):
      for trigger in row.triggers:
        if trigger in trigs:
          moves = true
    if not moves and id notin product.finals:
      result.add(id)
