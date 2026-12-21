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
## `traps` and `deadEnds` detect product-level deadlocks. `verify(product)`
## gives the composition findings and the findings on the product model in one
## report.
##
## Build a circuit from typed machines with `initCircuit`, `addPart` and
## `addWire`. `checkCircuit` lists what is wrong with a circuit that `compose`
## would refuse:
##
## ```nim
## var net = initCircuit()
## net.addPart("client", client)
## net.addPart("server", server)
## net.addWire("client", client, ClientEffect.Send, "server", server, ServerTrigger.Request)
## let report = compose(net).verify()
## doAssert report.ok, $report
## ```
##
## `net.toMermaid()` and `net.toDot()` draw the parts and the wires, with no product.
##
## With `fefsm/fsm_driver`, bind the same circuit to live drivers using
## `net.bindCircuit((client: dc, server: ds))`, and start them together with
## `startCircuit`, which takes the same tuple. The named tuple follows the part
## order of `net`.

{.push raises: [].}

import std/[algorithm, hashes, sets, strutils, tables]
import ./[fsm_core, fsm_erasure, fsm_verification]
import ./private/[circuit, modelops, texts]

export circuit
export fsm_erasure.FsmModel, fsm_erasure.FsmModelTransition,
  fsm_erasure.FsmModelGroup, fsm_erasure.toModel, fsm_erasure.validateModel,
  fsm_erasure.checkModel
export fsm_verification.FsmFindingKind, fsm_verification.FsmModelFinding,
  fsm_verification.FsmModelPathHop

type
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

  FsmProductReport* = object
    ## Every finding on a composed product, as `verify(product)` returns it.
    composition*: seq[FsmCompositionFinding] ## What `compose` found.
    model*: seq[FsmModelFinding] ## What `verify` finds on `toModel(product)`.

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
    ## One delivery on the path of the search. `rank` is the transition that it
    ## fired, or `-1` when the part ignored the trigger.
    part, state, trigger, rank: int

  Branch = object
    ## A cascade in progress, under one choice of the guard facts so far.
    partStates: seq[int]
    head: int ## The next trigger of the queue. The ones before it are delivered.
    guards: seq[int] ## Product ids of the guards that hold, sorted.
    negated: seq[int] ## Product ids of the guards that do not hold, sorted.
    fails: seq[FsmGuardFail]
    effects: FsmBits
    totalSteps: int
    guardSteps: seq[int] ## For each part, its steps that evaluated a guard.
    origin: FsmCodeOrigin ## The transition of the external trigger.

  Outcome = object
    ## A cascade that ended: the transition that it gives the product.
    guards: seq[int]
    negated: seq[int]
    partStates: seq[int]
    effects: FsmBits
    origin: FsmCodeOrigin
    partsStepped: FsmBits

  Point = object
    ## Where a cascade is: the part states, and the triggers that wait
    ## (`queue[head ..< tail]`). A cascade that comes to an equal point again
    ## can go on for ever.
    partStates: seq[int]
    head, tail: int
    key: PointKey

  PointKey = (Hash, uint64, int)
    ## The hash of the part states, the hash of the waiting triggers, and their
    ## count. Equal points have equal keys. `repeats` compares the points of
    ## one key, so a collision costs time and gives no wrong answer.

  Expander = object
    ## The state of the search for one circuit.
    layout: FsmProductLayout
    partBase: seq[int] ## The first atomic part index of each part.
    wiresFrom: seq[seq[seq[FsmWire]]] ## By source part, then by its effect.
    outcomes: seq[Outcome] ## Of the last call of `expand`.
    findings: seq[FsmCompositionFinding]
    seen: HashSet[
      (FsmCompositionKind, int, int, int, seq[int], seq[int], seq[FsmGuardFail])
    ] ## The findings so far, so each one is reported one time.
    guardNames: seq[string]

    # The product states so far, by id: `parents` and `labels` give the path of
    # the search to a state, for the text of a finding.
    names: seq[string]
    parents: seq[int]
    labels: seq[string]
    current: int ## The product state that is expanded, or `atCircuitStart`.

    # The trigger queue of the cascade. The branches of the search share it: a
    # branch adds at the end, and `cut` removes that part when it is explored.
    queue: seq[(int, int)] ## (part, trigger)
    sums: seq[uint64]
      ## `sums[i]` is the polynomial hash of the first `i` triggers of `queue`,
      ## so `waitHash` gives the hash of each range in constant time.
    powers: seq[uint64] ## `powers[i]` is `radix` to the power of `i`.

    # The path of the search, from the start of the cascade to this branch.
    points: seq[Point]
    history: Table[PointKey, seq[int]] ## The indexes in `points` with a key.
    trail: seq[TrailStep]

const
  atCircuitStart = -1
    ## `Expander.current` while the start effects of the parts run, before the
    ## product has a state.
  radix = 0x100000001B3'u64 ## The 64-bit FNV prime.
  triggerSpread = 0x9E3779B97F4A7C15'u64
    ## 2^64 divided by the golden ratio, which spreads small part numbers.

func hashOf(trigger: (int, int)): uint64 =
  uint64(trigger[0]) * triggerSpread + uint64(trigger[1]) + 1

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
  ## The hash of `queue[head ..< tail]`, from the hashes of two prefixes. The
  ## arithmetic wraps, as each unsigned operation does.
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
  ## True when the path of the search has an equal point: a livelock.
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
  ## Puts `point` on the path of the search. `leave` takes the last one off.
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
  if id == atCircuitStart:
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

proc report(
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
    if x.current == atCircuitStart:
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
      "" # `explore` reports this kind, with a text of its own.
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

const wiredDeliveryLimit = FsmMaxCascadeSteps * 3
  ## Bounds wired deliveries even when no transition can take the trigger.
  ## The driver scheduler also limits queued jobs independently of steps.

type
  ExpandPhase = enum
    epDeliver ## Take the next trigger of the queue, or end the cascade.
    epTry ## Try the transitions of the trigger from `rank` on.
    epAfterStep ## The cascade after the transition `rank` is explored.
    epAfterIgnored ## The cascade after an ignored delivery is explored.

  ExpandFrame = object
    ## One delivery of a wired trigger to a part, as a frame of the explicit
    ## stack of `expand`.
    branch: Branch
    first: bool ## The delivery of the external trigger that starts the cascade.
    phase: ExpandPhase
    part, state, trigger: int ## The delivery: the part, its state, its trigger.
    occurrence: int ## Which evaluation of guards by `part` in this cascade this is.
    point: Point
    counted: bool ## The delivery counts as a step: some transition can take it.
    covered: bool ## The transitions tried so far take every valid guard assignment.
    evaluatedAnyGuard: bool
    rank: int ## The transition that `epTry` looks at next.
    passed: seq[FsmGuardFail]
      ## The guards of the earlier transitions that do not fire, as product ids.
    passedLocal: seq[tuple[guards, negated: FsmBits]]
      ## The same guards as ids of the part.
    # The transition whose cascade is explored between `epTry` and `epAfterStep`:
    curHasGuards: bool
    curGuards, curNegated: seq[int] ## Its guards as product ids.
    curGuardBits, curNegatedBits: FsmBits ## Its guards as ids of the part.

func steppedParts(x: Expander, net: FsmCircuit): FsmBits =
  ## The atomic parts that the deliveries of the trail went to. A part that is
  ## a product of a nested `compose` gives the inner parts of its transition.
  # Ignored deliveries (rank < 0) can evaluate guards and count for nested products.
  for step in x.trail:
    let base = x.partBase[step.part]
    template model(): untyped =
      net.parts[step.part]

    if step.rank >= 0 and
        not model.transitions[step.state][step.rank].partsStepped.isEmpty:
      for inner in model.transitions[step.state][step.rank].partsStepped:
        result.incl(base + inner)
    elif step.trigger in 0 ..< model.triggerPart.len:
      result.incl(base + model.triggerPart[step.trigger])
    else:
      result.incl(base)

func countsAsStep(model: FsmModel, state, trigger: int): bool =
  ## True when a delivery of `trigger` in `state` fires a transition or
  ## evaluates a guard: the state accepts the trigger, and a transition of the
  ## trigger has guards that can hold together.
  if state in model.final or
      not (trigger in model.stateTriggers[state] or trigger in model.ambient[state]):
    return false
  for tr in model.transitions[state]:
    if trigger in tr.triggers and (toBits(tr.guards) * toBits(tr.negated)).isEmpty:
      return true
  false

proc deliver(x: var Expander, net: FsmCircuit, stack: var seq[ExpandFrame]) =
  ## `epDeliver`: ends the cascade with an outcome when the queue is empty.
  ## Else reads the next delivery into the frame, unless a livelock bound
  ## stops the branch.
  let top = stack.high
  template frame(): untyped =
    stack[top]

  if frame.branch.head >= x.queue.len:
    let stepped = x.steppedParts(net)
    x.outcomes.add(
      Outcome(
        guards: move(frame.branch.guards),
        negated: move(frame.branch.negated),
        partStates: move(frame.branch.partStates),
        effects: move(frame.branch.effects),
        origin: move(frame.branch.origin),
        partsStepped: stepped,
      )
    )
    discard stack.pop()
    return

  let (part, trigger) = x.queue[frame.branch.head]
  let state = frame.branch.partStates[part]
  let point = x.pointOf(frame.branch)
  if x.repeats(point):
    x.report(net, FsmCompositionKind.Livelock, frame.branch, part, state, trigger)
    discard stack.pop()
    return

  let counted = countsAsStep(net.parts[part], state, trigger)
  if counted and frame.branch.totalSteps >= FsmMaxCascadeSteps:
    x.report(
      net, FsmCompositionKind.Livelock, frame.branch, part, state, trigger,
      boundLimit = FsmMaxCascadeSteps, boundUnit = "steps",
    )
    discard stack.pop()
    return
  # The external trigger is a delivery too, and no wire carries it.
  let wiredDeliveries =
    if x.current == atCircuitStart: x.trail.len else: x.trail.len - 1
  if wiredDeliveries >= wiredDeliveryLimit:
    x.report(
      net, FsmCompositionKind.Livelock, frame.branch, part, state, trigger,
      boundLimit = wiredDeliveryLimit, boundUnit = "wired trigger deliveries",
    )
    discard stack.pop()
    return

  frame.part = part
  frame.state = state
  frame.trigger = trigger
  frame.occurrence = frame.branch.guardSteps[part] + 1
  frame.point = point
  frame.counted = counted
  frame.rank = 0
  frame.phase = epTry

proc pushStep(
    x: var Expander,
    net: FsmCircuit,
    stack: var seq[ExpandFrame],
    hasGuards: bool,
    guardBits, negatedBits: FsmBits,
) =
  ## Fires the transition `rank` of the top frame on a copy of its branch, and
  ## pushes a frame that explores the rest of the cascade from there.
  let top = stack.high
  template frame(): untyped =
    stack[top]

  let part = frame.part
  let state = frame.state
  let occurrence = frame.occurrence
  template model(): untyped =
    net.parts[part]

  template tr(): untyped =
    model.transitions[state][frame.rank]

  let didEvalGuards = hasGuards or frame.evaluatedAnyGuard
  var next = frame.branch
  next.head.inc
  next.totalSteps.inc
  if didEvalGuards:
    next.guardSteps[part] = occurrence
  next.fails.add(frame.passed)
  var guards, negated: seq[int]
  for g in tr.guards:
    let id = x.layout.guardId(part, g, occurrence)
    guards.add(id)
    next.guards.addSorted(id)
  for g in tr.negated:
    let id = x.layout.guardId(part, g, occurrence)
    negated.add(id)
    next.negated.addSorted(id)
  next.partStates[part] = tr.target
  if frame.first:
    next.origin = tr.origin
  for effect in model.stepEffects(state, tr):
    next.effects.incl(x.layout.effectId(part, effect))
    for wire in x.wiresFrom[part][effect]:
      x.push((wire.toPart, wire.trigger))
  x.enter(frame.point)
  x.trail.add(TrailStep(part: part, state: state, trigger: frame.trigger, rank: frame.rank))
  frame.curHasGuards = hasGuards
  frame.curGuards = move(guards)
  frame.curNegated = move(negated)
  frame.curGuardBits = guardBits
  frame.curNegatedBits = negatedBits
  frame.phase = epAfterStep
  stack.add(ExpandFrame(branch: move(next), first: false, phase: epDeliver))

proc pushIgnored(x: var Expander, net: FsmCircuit, stack: var seq[ExpandFrame]) =
  ## No transition takes the delivery for some valid facts. Unless the
  ## transitions cover every valid guard assignment, or the trigger is the
  ## external one, reports `Incompatible` and explores the cascade in which
  ## the part ignores the delivery.
  let top = stack.high
  template frame(): untyped =
    stack[top]

  if not frame.covered and frame.passedLocal.len > 0 and
      net.parts[frame.part].allValidFactsCovered(frame.passedLocal):
    frame.covered = true
  if frame.covered or frame.first:
    discard stack.pop()
    return

  let part = frame.part
  var next = frame.branch
  next.fails.add(frame.passed)
  x.report(net, FsmCompositionKind.Incompatible, next, part, frame.state, frame.trigger)
  next.head.inc
  if frame.counted:
    next.totalSteps.inc
    if frame.evaluatedAnyGuard:
      next.guardSteps[part] = frame.occurrence
  x.enter(frame.point)
  x.trail.add(
    TrailStep(part: part, state: frame.state, trigger: frame.trigger, rank: -1)
  )
  frame.phase = epAfterIgnored
  stack.add(ExpandFrame(branch: move(next), first: false, phase: epDeliver))

proc tryTransitions(x: var Expander, net: FsmCircuit, stack: var seq[ExpandFrame]) =
  ## `epTry`: fires the first transition from `rank` on that can take the
  ## delivery under the guards that the earlier transitions leave open. When
  ## none is left, the delivery is ignored (`pushIgnored`).
  let top = stack.high
  template frame(): untyped =
    stack[top]

  let part = frame.part
  let state = frame.state
  let trigger = frame.trigger
  template model(): untyped =
    net.parts[part]

  if frame.counted:
    while frame.rank < model.transitions[state].len:
      template tr(): untyped =
        model.transitions[state][frame.rank]

      if trigger notin tr.triggers:
        inc frame.rank
        continue
      let guardBits = toBits(tr.guards)
      let negatedBits = toBits(tr.negated)
      if not (guardBits * negatedBits).isEmpty:
        inc frame.rank
        continue
      if frame.passedLocal.len > 0 and model.allValidFactsCovered(frame.passedLocal):
        frame.covered = true
        break
      let hasGuards = tr.guards.len > 0 or tr.negated.len > 0
      if hasGuards:
        if x.current == atCircuitStart:
          x.report(net, FsmCompositionKind.GuardedStart, frame.branch, part, state, trigger)
          discard stack.pop()
          return
        if frame.occurrence > x.layout.occurrences:
          x.report(net, FsmCompositionKind.TooManySteps, frame.branch, part, state, trigger)
          discard stack.pop()
          return
        frame.evaluatedAnyGuard = true
      if not model.isTransitionSatisfiable(tr, frame.passedLocal):
        inc frame.rank
        continue
      x.pushStep(net, stack, hasGuards, guardBits, negatedBits)
      return
  x.pushIgnored(net, stack)

proc afterStep(x: var Expander, stack: var seq[ExpandFrame]) =
  ## `epAfterStep`: undoes the step of transition `rank`. A transition with no
  ## guard takes every fact, so no later transition can fire. Else the next
  ## transitions are tried with its guards as failed.
  let top = stack.high
  template frame(): untyped =
    stack[top]

  x.trail.setLen(x.trail.len - 1)
  x.leave()
  x.cut(frame.point.tail)
  if not frame.curHasGuards:
    discard stack.pop()
    return
  frame.passed.add(
    FsmGuardFail(guards: move(frame.curGuards), negated: move(frame.curNegated))
  )
  frame.passedLocal.add((move(frame.curGuardBits), move(frame.curNegatedBits)))
  inc frame.rank
  frame.phase = epTry

proc expand(x: var Expander, net: FsmCircuit, initialBranch: Branch, first: bool) =
  ## Explores every cascade that starts with the queue of `x` on
  ## `initialBranch`, one branch for each choice of guard facts, and adds an
  ## `Outcome` for each cascade that ends.
  # Explicit heap stack avoids native stack overflows (e.g. 1 MB Windows stacks)
  # and Nim VM call-depth limits when exploring long cascades up to
  # `wiredDeliveryLimit`.
  var stack = @[ExpandFrame(branch: initialBranch, first: first, phase: epDeliver)]
  while stack.len > 0:
    case stack[^1].phase
    of epDeliver:
      x.deliver(net, stack)
    of epTry:
      x.tryTransitions(net, stack)
    of epAfterStep:
      x.afterStep(stack)
    of epAfterIgnored:
      x.trail.setLen(x.trail.len - 1)
      x.leave()
      discard stack.pop()

func merged(transitions: seq[FsmProductTransition]): seq[FsmProductTransition] =
  ## Joins the transitions that differ only in their one trigger, when the
  ## trigger has no other transition and no guard.
  var count: Table[int, int]
  for tr in transitions:
    count.mgetOrPut(tr.triggers[0], 0).inc
  var kept: Table[(int, seq[int], FsmBits), int]
  for tr in transitions:
    if count.getOrDefault(tr.triggers[0]) == 1 and tr.guards.len == 0 and
        tr.negated.len == 0:
      let key = (tr.target, tr.effects, tr.partsStepped)
      let at = kept.getOrDefault(key, -1)
      if at >= 0:
        result[at].triggers.add(tr.triggers[0])
        if result[at].origin != tr.origin:
          result[at].origin = FsmCodeOrigin()
        continue
      kept[key] = result.len
    result.add(tr)

proc liftConstraints(product: var FsmProduct, net: FsmCircuit) =
  ## Copies the guard constraints of each part to the product guard ids of
  ## each occurrence.
  let layout = product.layout
  for p, part in net.parts:
    for occurrence in 1 .. layout.occurrences:
      for clause in part.exclusives:
        var bits: FsmBits
        for g in clause:
          bits.incl(layout.guardId(p, g, occurrence))
        product.exclusives.add(bits)
      for clause in part.exhaustives:
        var bits: FsmBits
        for g in clause:
          bits.incl(layout.guardId(p, g, occurrence))
        product.exhaustives.add(bits)
      for (a, b) in part.implications:
        product.implications.add(
          (layout.guardId(p, a, occurrence), layout.guardId(p, b, occurrence))
        )

func partBases(net: FsmCircuit): seq[int] =
  ## The first atomic part index of each part. A part that is itself a
  ## product takes one index for each of its inner parts, so the provenance of
  ## a nested `compose` stays flat.
  result = newSeq[int](net.parts.len)
  var nextPartId = 0
  for p, part in net.parts:
    result[p] = nextPartId
    var span = 1
    if part.triggerPart.len > 0 or part.guardPart.len > 0:
      var maxInner = 0
      for inner in part.triggerPart:
        if inner > maxInner:
          maxInner = inner
      for inner in part.guardPart:
        if inner > maxInner:
          maxInner = inner
      for transitions in part.transitions:
        for tr in transitions:
          for inner in tr.partsStepped:
            if inner > maxInner:
              maxInner = inner
      span = maxInner + 1
    nextPartId += span

proc setProvenance(product: var FsmProduct, net: FsmCircuit, partBase: seq[int]) =
  ## Fills `triggerPart` and `guardPart`: the atomic part of each product
  ## trigger and guard.
  product.triggerPart.setLen(product.triggerNames.len)
  for t in 0 ..< product.triggerNames.len:
    let (p, trigger) = product.layout.splitTrigger(t)
    product.triggerPart[t] =
      partBase[p] + (if trigger < net.parts[p].triggerPart.len: net.parts[p].triggerPart[trigger] else: 0)
  product.guardPart.setLen(product.guardNames.len)
  for g in 0 ..< product.guardNames.len:
    let (p, guard, _) = product.layout.splitGuard(g)
    product.guardPart[g] =
      partBase[p] + (if guard < net.parts[p].guardPart.len: net.parts[p].guardPart[guard] else: 0)

proc indexWires(x: var Expander, net: FsmCircuit): seq[FsmBits] =
  ## Indexes the wires by their source effect in `x`. Returns the wired
  ## triggers of each part.
  for p, part in net.parts:
    x.wiresFrom.add(newSeq[seq[FsmWire]](part.effects.len))
    result.add(FsmBits())
  for wire in net.wires:
    x.wiresFrom[wire.fromPart][wire.effect].add(wire)
    result[wire.toPart].incl(wire.trigger)

func isFinal(product: FsmProduct, net: FsmCircuit, partStates: openArray[int]): bool =
  ## True when each part that declares final states is in one of them.
  if product.finalParts.len == 0:
    return false
  for p in product.finalParts:
    if partStates[p] notin net.parts[p].final:
      return false
  true

proc startCascade(product: var FsmProduct, x: var Expander, net: FsmCircuit): seq[int] =
  ## Runs the start effects of all parts as one cascade with no external
  ## trigger. Sets the start effects of the product, and returns the part
  ## states in which the product starts.
  for part in net.parts:
    result.add(part.initial)
  var start = Branch(partStates: result, guardSteps: newSeq[int](net.parts.len))
  x.reset()
  for p, part in net.parts:
    for effect in part.startEffectsOf():
      start.effects.incl(product.layout.effectId(p, effect))
      for wire in x.wiresFrom[p][effect]:
        x.push((wire.toPart, wire.trigger))
  x.current = atCircuitStart
  x.expand(net, start, first = false)
  if x.outcomes.len == 1:
    result = x.outcomes[0].partStates
    product.startEffects = x.outcomes[0].effects.members()
  else:
    product.startEffects = start.effects.members()

proc addState(
    product: var FsmProduct,
    x: var Expander,
    net: FsmCircuit,
    partStates: seq[int],
    parent: int,
    label: string,
): int =
  ## Adds a product state that a step from `parent` reaches, and returns its id.
  result = product.partStates.len
  product.partStates.add(partStates)
  x.names.add(partStatesText(net, partStates))
  x.parents.add(parent)
  x.labels.add(label)

proc setAccepted(
    product: var FsmProduct, net: FsmCircuit, wired: seq[FsmBits], id: int
): FsmBits =
  ## Sets the local and the ambient triggers of the product state `id`, and
  ## returns all of them: the ones of each part that is not final, without the
  ## wired triggers unless the circuit is open.
  var stateTriggers, ambient: FsmBits
  for p, part in net.parts:
    let state = product.partStates[id][p]
    if state in part.final:
      continue
    let internal = if net.open: FsmBits() else: wired[p]
    for t in part.stateTriggers[state] - internal:
      stateTriggers.incl(product.layout.triggerId(p, t))
    for t in part.ambient[state] - internal:
      ambient.incl(product.layout.triggerId(p, t))
  product.stateTriggers[id] = stateTriggers
  product.ambient[id] = ambient
  stateTriggers + ambient

proc explore(
    product: var FsmProduct,
    x: var Expander,
    net: FsmCircuit,
    wired: seq[FsmBits],
    initial: seq[int],
) =
  ## Breadth-first search of the product states from `initial`: one cascade for
  ## each external trigger of each reached state that is not final. A state
  ## beyond the limit is reported one time, and no transition goes to it.
  let stateLimit = if net.maxStates == 0: FsmMaxProductStates else: net.maxStates
  product.initial = product.addState(x, net, initial, parent = -1, label = "")
  var ids = {initial: product.initial}.toTable
  var stateLimitHit = false
  var id = 0
  while id < product.partStates.len:
    let partStates = product.partStates[id]
    product.reached.add(id)
    if product.isFinal(net, partStates):
      product.finals.add(id)
      inc id
      continue
    let accepted = product.setAccepted(net, wired, id)
    x.current = id
    var transitions: seq[FsmProductTransition]
    for trigger in accepted:
      let (p, t) = product.layout.splitTrigger(trigger)
      x.outcomes.setLen(0)
      x.reset()
      x.push((p, t))
      x.expand(
        net,
        Branch(partStates: partStates, guardSteps: newSeq[int](net.parts.len)),
        first = true,
      )
      for outcome in x.outcomes:
        var target = ids.getOrDefault(outcome.partStates, -1)
        if target < 0 and product.partStates.len >= stateLimit:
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
        if target < 0:
          let label = arrowLabel(
            [product.triggerNames[trigger]],
            product.guardNames.names(outcome.guards),
            product.guardNames.names(outcome.negated),
            [],
          )
          target = product.addState(x, net, outcome.partStates, parent = id, label)
          ids[outcome.partStates] = target
        transitions.add(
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
    product.transitions[id] = merged(transitions)
    inc id

proc compose*(net: FsmCircuit): FsmProduct =
  ## Computes the reachable `FsmProduct` of `net` and deduplicated composition
  ## findings (reporting the first finding per kind, part, state, trigger, and
  ## guard facts). Exploration stops at product states where every part that
  ## declares final states (`finalParts`) has reached one of its final states.
  validateCircuit(net)
  let occurrences = if net.occurrences == 0: 1 else: net.occurrences
  result.layout = layoutOf(net.parts, occurrences)
  let names = productNames(result.layout, net.names, net.parts)
  result.triggerNames = names.triggers
  result.guardNames = names.guards
  result.effectNames = names.effects
  result.liftConstraints(net)
  let partBase = partBases(net)
  result.setProvenance(net, partBase)

  var x = Expander(layout: result.layout, partBase: partBase, guardNames: result.guardNames)
  let wired = x.indexWires(net)
  for p, part in net.parts:
    if not part.final.isEmpty or part.expectFinal:
      result.finalParts.add(p)
  let initial = result.startCascade(x, net)
  result.explore(x, net, wired, initial)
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
    for tr in product.transitions.getOrDefault(id):
      result.transitions[id].add(
        FsmModelTransition(
          triggers: toBits(tr.triggers),
          guards: tr.guards,
          negated: tr.negated,
          target: tr.target,
          effects: tr.effects,
          origin: tr.origin,
          partsStepped: tr.partsStepped,
        )
      )
    result.stateTriggers[id] = product.stateTriggers.getOrDefault(id)
    result.ambient[id] = product.ambient.getOrDefault(id)
    result.declared.incl(id)

func verify*(product: FsmProduct): FsmProductReport =
  ## Checks a composed product as a whole: returns the findings of `compose`
  ## and the findings of `verify` on `toModel(product)`.
  ##
  ## `verify(toModel(product))` alone knows nothing of `product.findings`. A
  ## cascade that `compose` halted is not in the model, so the model can pass
  ## while the circuit is broken. `ok` of the report covers both.
  ##
  ## A cascade puts the guards of several parts into one product transition, so a
  ## product comes to the limit of `verify` sooner than its parts. With more than
  ## `FsmMaxCandidateGuards = 16` distinct guards on one `(state, trigger)` pair
  ## this raises `AssertionDefect`. Look at `guardLimitProblem(toModel(product))`
  ## first when a circuit can be that large: it is `""` when every pair fits.
  FsmProductReport(composition: product.findings, model: verify(toModel(product)))

func ok*(report: FsmProductReport): bool =
  ## True when neither `compose` nor `verify` found a defect.
  report.composition.len == 0 and report.model.len == 0

func `$`*(report: FsmProductReport): string =
  ## Formats the findings of `compose`, and then the ones on the model, one
  ## per line. A note between them tells when the model can be incomplete.
  var parts: seq[string]
  if report.composition.len > 0:
    parts.add($report.composition)
    parts.add(
      "note: model analysis ran on a product with composition findings, so a halted cascade is not in the model."
    )
  if report.model.len > 0:
    parts.add($report.model)
  parts.join("\n")

func lexical(a, b: seq[int]): int =
  for i in 0 ..< a.len:
    if a[i] != b[i]:
      return cmp(a[i], b[i])

func lines*(product: FsmProduct): seq[string] =
  if product.startEffects.len > 0:
    result.add(
      startLine(
        product.stateNames[product.initial],
        product.effectNames.names(product.startEffects),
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
    for tr in product.transitions.getOrDefault(id):
      let label = arrowLabel(
        product.triggerNames.names(tr.triggers),
        product.guardNames.names(tr.guards),
        product.guardNames.names(tr.negated),
        product.effectNames.names(tr.effects),
      )
      result.add(
        product.stateNames[id] & " -- " & label & " --> " &
          product.stateNames[tr.target]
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
    let local = product.stateTriggers.getOrDefault(id)
    for tr in product.transitions.getOrDefault(id):
      for trigger in tr.triggers:
        if trigger in local:
          sources[tr.target].add(id)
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
    let local = product.stateTriggers.getOrDefault(id)
    var moves = false
    for tr in product.transitions.getOrDefault(id):
      for trigger in tr.triggers:
        if trigger in local:
          moves = true
    if not moves and id notin product.finals:
      result.add(id)
