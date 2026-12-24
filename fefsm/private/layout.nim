## Internal flat-ID layout mapping between per-part trigger/guard/effect
## ordinals and composed `FsmProduct` IDs.
##
## Private to `fefsm/fsm_composition` (and internal white-box tests). Public
## consumers inspect `FsmProduct.partStates` and name tables directly.
##
## Invariants:
## * IDs for each part are contiguous in part order; triggers, guards, and effects
##   each occupy their own 0-based ID space.
## * Guard occurrences are 1-based; a part's guards sit in contiguous blocks of
##   `guardCounts[part]` IDs per occurrence.
## * `splitTrigger`, `splitGuard`, and `splitEffect` invert `triggerId`, `guardId`,
##   and `effectId`; out-of-range indices raise `AssertionDefect`.

{.push raises: [].}

import ../[fsm_core, fsm_erasure]

type
  FsmProductLayout* = object
    ## Index mapping between per-part trigger/guard/effect ordinals and flat product IDs.
    triggerOffsets*, guardOffsets*, guardCounts*, effectOffsets*: seq[int]
    occurrences*: int
    triggers*, guards*, effects*: int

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
