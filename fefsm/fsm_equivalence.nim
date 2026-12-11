## Behavioral equivalence of two machines (`equivalent`).
##
## Two machines are equivalent under a `FsmNameView` when they produce the same
## start effects and, walking reachable state pairs from `(a.initial, b.initial)`,
## agree on finality, accepted triggers, firing behavior, and effects for every
## valid guard assignment. State names do not matter, so a composed `FsmProduct`
## can be proven equivalent to a monolithic machine.
##
## By default (`strict = false`), effects of a step are compared as a set,
## `triggers` and `ambient` are combined into `accepts`, and internal vs.
## self-loop transitions with identical effects compare equal (matching
## `FsmProduct` semantics). Passing `strict = true` additionally checks:
##
## * Ordered effect sequences (preserving order and multiplicity; note that
##   composed `FsmProduct` models summarize each cascade as an unordered effect
##   set and have no internal transitions)
## * Internal vs. non-internal transition equality
## * Separate `triggers` and `ambient` sets per state

{.push raises: [].}

import std/[algorithm, options, strutils, tables]
import ./[fsm_core, fsm_erasure]
import ./private/subsets

const FsmMaxComparedGuards* = FsmMaxCandidateGuards
  ## Maximum distinct guards across both machines for a single `(statePair, trigger)`.

type
  FsmNameProc* = proc(name: string): string {.noSideEffect, gcsafe, raises: [].}
    ## Maps an element name for comparison. Returning `""` hides an effect.

  FsmNameView* = object
    ## Renaming functions for triggers, guards, and effects during comparison.
    trigger*, guard*, effect*: FsmNameProc

type GuardIndex = range[0 .. FsmMaxComparedGuards - 1]

func keep(name: string): string =
  name

func sameNames*(): FsmNameView =
  ## Identity view keeping all names unchanged.
  FsmNameView(trigger: keep, guard: keep, effect: keep)

func dropPart(name: string): string =
  let at = name.find('.')
  if at < 0: name else: name[at + 1 .. ^1]

func withoutParts*(hidden: openArray[string] = []): FsmNameView =
  ## View for comparing a composed `FsmProduct` against a single machine: strips
  ## `part.` prefixes and optionally hides all effects from parts in `hidden`.
  let parts = @hidden
  FsmNameView(
    trigger: dropPart,
    guard: dropPart,
    effect: proc(name: string): string {.noSideEffect, gcsafe, raises: [].} =
      let at = name.find('.')
      if at >= 0 and name[0 ..< at] in parts:
        ""
      else:
        dropPart(name),
  )

func selectTransition(m: FsmModel, state, trigger: int, facts: FsmBits): int =
  for rank, tr in m.transitions[state]:
    if trigger in tr.triggers:
      var holds = true
      for guard in tr.guards:
        if guard notin facts:
          holds = false
          break
      if holds:
        for guard in tr.negated:
          if guard in facts:
            holds = false
            break
      if holds:
        return rank
  -1

func triggerMap(
    m: FsmModel, state: int, bits: FsmBits, rename: FsmNameProc, clash: var string
): Table[string, int] =
  for trigger in bits:
    let name = rename(m.triggers[trigger])
    let other = result.getOrDefault(name, -1)
    if other >= 0:
      clash =
        "triggers " & m.triggers[other] & " and " & m.triggers[trigger] & " in " &
        m.states[state] & " both map to `" & name & "`"
      return
    result[name] = trigger

func sortedKeys(t: Table[string, int]): seq[string] =
  for k in t.keys:
    result.add(k)
  result.sort()

func directGuards(m: FsmModel, state, trigger: int): FsmBits =
  for tr in m.transitions[state]:
    if trigger in tr.triggers:
      for guard in tr.guards & tr.negated:
        result.incl(guard)

func constraintClosure(m: FsmModel, seed: FsmBits): FsmBits =
  ## Closes `seed` under `m`'s constraint graph (guards linked by `exclusive`,
  ## `exhaustive`, or `implies`).
  result = seed
  if not m.hasConstraints or seed.isEmpty:
    return
  var changed = true
  while changed:
    changed = false
    for group in m.exclusives:
      if not (group * result).isEmpty:
        let next = result + group
        if next != result:
          result = next
          changed = true
    for group in m.exhaustives:
      if not (group * result).isEmpty:
        let next = result + group
        if next != result:
          result = next
          changed = true
    for (a, b) in m.implications:
      if (a in result) xor (b in result):
        result.incl(a)
        result.incl(b)
        changed = true

func constrainedGuards(m: FsmModel): FsmBits =
  for group in m.exclusives:
    result = result + group
  for group in m.exhaustives:
    result = result + group
  for (a, b) in m.implications:
    result.incl(a)
    result.incl(b)

func projectGuards(
    m: FsmModel, state: int, ids: FsmBits, rename: FsmNameProc, clash: var string
): Table[string, int] =
  for guard in ids:
    let name = rename(m.guards[guard])
    let prev = result.getOrDefault(name, -1)
    if prev >= 0 and prev != guard:
      clash =
        "guards " & m.guards[prev] & " and " & m.guards[guard] & " in " &
        m.states[state] & " both map to `" & name & "`"
      return
    result[name] = guard

type PartScope = tuple[scoped: bool, parts: FsmBits]

func activePartsOf(m: FsmModel, state, trigger: int): PartScope =
  ## Exact part scope for `(state, trigger)` using composed-product provenance
  ## (`guardPart`, `triggerPart`, `partsStepped`). Uncomposed single machines
  ## (`triggerPart.len == 0 and guardPart.len == 0`) are unscoped so all their
  ## constraints apply regardless of whether enum strings contain `.`.
  if m.triggerPart.len == 0 and m.guardPart.len == 0:
    return (false, FsmBits())
  result.scoped = true
  if trigger in 0 ..< m.triggerPart.len:
    result.parts.incl(m.triggerPart[trigger])
  for tr in m.transitions[state]:
    if trigger in tr.triggers:
      result.parts = result.parts + tr.partsStepped

func hasCrossPartGuardCollision(m: FsmModel, rename: FsmNameProc): bool =
  ## True when two guards belonging to distinct parts of a composed product map
  ## to the same projected name under `rename` (requiring per-step part scoping).
  if m.guardPart.len == 0:
    return false
  var seen: Table[string, int]
  for g in 0 ..< m.guards.len:
    let name = rename(m.guards[g])
    let prevPart = seen.getOrDefault(name, -1)
    if prevPart >= 0 and prevPart != m.guardPart[g]:
      return true
    seen[name] = m.guardPart[g]
  false

func guardInScope(m: FsmModel, scope: PartScope, g: int): bool {.inline.} =
  not scope.scoped or (g < m.guardPart.len and m.guardPart[g] in scope.parts)

func groupInScope(m: FsmModel, scope: PartScope, grp: FsmBits): bool =
  if not scope.scoped:
    return true
  for g in grp:
    if not guardInScope(m, scope, g):
      return false
  true

func constrainedGuardsInScope(m: FsmModel, scope: PartScope): FsmBits =
  if not m.hasConstraints:
    return
  for group in m.exclusives:
    if groupInScope(m, scope, group):
      result = result + group
  for group in m.exhaustives:
    if groupInScope(m, scope, group):
      result = result + group
  for (a, b) in m.implications:
    if guardInScope(m, scope, a) and guardInScope(m, scope, b):
      result.incl(a)
      result.incl(b)

func resolveGuardTwoStep(
    m: FsmModel, scope: PartScope, name: string, rename: FsmNameProc, clash: var string
): int =
  ## Two-step guard lookup for projected `name`:
  ## 1. Check all guards of `m` in `scope` (constrained or unconstrained). If any
  ##    in-scope guard matches `name`, return its id (or raise clash if two
  ##    constrained in-scope guards map to `name`); never fall back to another part.
  ## 2. Only when no in-scope guard has `name`, check constrained guards outside
  ##    `scope` (reporting clash if two out-of-scope constrained guards map to `name`).
  result = -1
  let constrained = constrainedGuards(m)
  if scope.scoped:
    var foundAny = -1
    var foundConstrained = -1
    for g in 0 ..< m.guards.len:
      if not guardInScope(m, scope, g):
        continue
      if rename(m.guards[g]) == name:
        if g in constrained:
          if foundConstrained >= 0 and foundConstrained != g:
            clash =
              "guards " & m.guards[foundConstrained] & " and " & m.guards[g] &
              " both map to `" & name & "`"
            return -1
          foundConstrained = g
        elif foundAny < 0:
          foundAny = g
    if foundConstrained >= 0:
      return foundConstrained
    if foundAny >= 0:
      return foundAny
    for g in constrained:
      if guardInScope(m, scope, g):
        continue
      if rename(m.guards[g]) == name:
        if result >= 0 and result != g:
          clash =
            "guards " & m.guards[result] & " and " & m.guards[g] &
            " both map to `" & name & "`"
          return -1
        result = g
  else:
    for g in constrained:
      if rename(m.guards[g]) == name:
        if result >= 0 and result != g:
          clash =
            "guards " & m.guards[result] & " and " & m.guards[g] &
            " both map to `" & name & "`"
          return -1
        result = g

func projectScopedConstrained(
    m: FsmModel, scope: PartScope, rename: FsmNameProc, clash: var string
): Table[string, int] =
  let ids = constrainedGuardsInScope(m, scope)
  for guard in ids:
    let name = rename(m.guards[guard])
    let prev = result.getOrDefault(name, -1)
    if prev >= 0 and prev != guard:
      clash =
        "guards " & m.guards[prev] & " and " & m.guards[guard] &
        " both map to `" & name & "`"
      return
    result[name] = guard

func lookupDstGuard(
    dst: FsmModel,
    dstScope: PartScope,
    dstMap: var Table[string, int],
    name: string,
    rename: FsmNameProc,
    clash: var string,
): int =
  if name in dstMap:
    return dstMap.getOrDefault(name, -1)
  if not dstScope.scoped:
    return -1
  let resolved = resolveGuardTwoStep(dst, dstScope, name, rename, clash)
  if clash.len > 0:
    return -1
  dstMap[name] = resolved
  resolved

func checkEntails(
    src, dst: FsmModel,
    srcScope, dstScope: PartScope,
    dstMap: var Table[string, int],
    rename: FsmNameProc,
    srcLabel, dstLabel: string,
    clash: var string,
): Option[string] =
  ## Verifies that every active-scope guard constraint of `src` is logically
  ## entailed by `dst`'s guard constraints under `rename`.
  if not src.hasConstraints:
    return none(string)
  for group in src.exclusives:
    if not groupInScope(src, srcScope, group):
      continue
    let members = group.members()
    if members.len < 2:
      continue
    for i in 0 ..< members.len:
      let n1 = rename(src.guards[members[i]])
      let g1 = lookupDstGuard(dst, dstScope, dstMap, n1, rename, clash)
      if clash.len > 0:
        return none(string)
      for j in i + 1 ..< members.len:
        let n2 = rename(src.guards[members[j]])
        let g2 = lookupDstGuard(dst, dstScope, dstMap, n2, rename, clash)
        if clash.len > 0:
          return none(string)
        var trueDst: FsmBits
        if g1 >= 0:
          trueDst.incl(g1)
        if g2 >= 0:
          trueDst.incl(g2)
        if dst.isSatisfiable(trueDst, FsmBits()):
          return some(
            "guard constraints differ: " & srcLabel & " forbids {" & n1 & ", " & n2 &
              "} simultaneously, but " & dstLabel & " allows it"
          )
  for group in src.exhaustives:
    if not groupInScope(src, srcScope, group):
      continue
    var falseDst: FsmBits
    var names: seq[string]
    for g in group:
      let n = rename(src.guards[g])
      names.add(n)
      let dg = lookupDstGuard(dst, dstScope, dstMap, n, rename, clash)
      if clash.len > 0:
        return none(string)
      if dg >= 0:
        falseDst.incl(dg)
    if dst.isSatisfiable(FsmBits(), falseDst):
      return some(
        "guard constraints differ: " & srcLabel & " requires at least one of {" &
          names.join(", ") & "}, but " & dstLabel & " allows none"
      )
  for (ga, gb) in src.implications:
    if ga == gb or not (guardInScope(src, srcScope, ga) and guardInScope(src, srcScope, gb)):
      continue
    let na = rename(src.guards[ga])
    let nb = rename(src.guards[gb])
    let dga = lookupDstGuard(dst, dstScope, dstMap, na, rename, clash)
    if clash.len > 0:
      return none(string)
    let dgb = lookupDstGuard(dst, dstScope, dstMap, nb, rename, clash)
    if clash.len > 0:
      return none(string)
    var trueDst, falseDst: FsmBits
    if dga >= 0:
      trueDst.incl(dga)
    if dgb >= 0:
      falseDst.incl(dgb)
    if dst.isSatisfiable(trueDst, falseDst):
      return some(
        "guard constraints differ: " & srcLabel & " requires " & na & " => " & nb &
          ", but " & dstLabel & " allows " & na & " without " & nb
      )
  none(string)

func checkConstraintsMatch(
    a, b: FsmModel,
    scopeA, scopeB: PartScope,
    rename: FsmNameProc,
    prefix: string,
): Option[string] =
  if not a.hasConstraints and not b.hasConstraints:
    return none(string)
  var clash = ""
  var cMapA = projectScopedConstrained(a, scopeA, rename, clash)
  if clash.len > 0:
    return some(prefix & "in first machine: " & clash)
  var cMapB = projectScopedConstrained(b, scopeB, rename, clash)
  if clash.len > 0:
    return some(prefix & "in second machine: " & clash)
  let d1 = checkEntails(a, b, scopeA, scopeB, cMapB, rename, "first machine", "second machine", clash)
  if clash.len > 0:
    return some(prefix & "in second machine: " & clash)
  if d1.isSome:
    return some(prefix & d1.get())
  let d2 = checkEntails(b, a, scopeB, scopeA, cMapA, rename, "second machine", "first machine", clash)
  if clash.len > 0:
    return some(prefix & "in first machine: " & clash)
  if d2.isSome:
    return some(prefix & d2.get())
  none(string)

func bindMissingConstrained(
    m: FsmModel,
    state: int,
    scope: PartScope,
    rename: FsmNameProc,
    allGuards: seq[string],
    mapping: var Table[string, int],
    clash: var string,
) =
  ## For any projected guard name in `allGuards`, binds any matching guard of
  ## `m` (preferring in-scope guards first, falling back to out-of-scope
  ## constrained guards only if no in-scope guard has that name), and detects
  ## collisions against both already-bound direct guards and other constrained guards.
  if not m.hasConstraints or allGuards.len == 0:
    return
  let constrained = constrainedGuards(m)
  for name in allGuards:
    var found = mapping.getOrDefault(name, -1)
    if scope.scoped:
      var inScopeAny = -1
      for guard in 0 ..< m.guards.len:
        if not guardInScope(m, scope, guard):
          continue
        if rename(m.guards[guard]) == name:
          if guard in constrained:
            if found >= 0 and found != guard:
              clash =
                "guards " & m.guards[found] & " and " & m.guards[guard] & " in " &
                m.states[state] & " both map to `" & name & "`"
              return
            found = guard
          elif inScopeAny < 0:
            inScopeAny = guard
      if found < 0 and inScopeAny < 0:
        for guard in constrained:
          if guardInScope(m, scope, guard):
            continue
          if rename(m.guards[guard]) == name:
            if found >= 0 and found != guard:
              clash =
                "guards " & m.guards[found] & " and " & m.guards[guard] & " in " &
                m.states[state] & " both map to `" & name & "`"
              return
            found = guard
    else:
      for guard in constrained:
        if rename(m.guards[guard]) == name:
          if found >= 0 and found != guard:
            clash =
              "guards " & m.guards[found] & " and " & m.guards[guard] & " in " &
              m.states[state] & " both map to `" & name & "`"
            return
          found = guard
    if found >= 0:
      mapping[name] = found

func factsAndFalse(
    mapping: Table[string, int],
    allGuards, chosen: seq[string],
): tuple[truth, falsity: FsmBits] =
  for name in allGuards:
    if name in mapping:
      let guard = mapping.getOrDefault(name)
      if name in chosen:
        result.truth.incl(guard)
      else:
        result.falsity.incl(guard)

func effectNames(
    m: FsmModel, effects: seq[int], rename: FsmNameProc, ordered: bool
): seq[string] =
  for effect in effects:
    let name = rename(m.effects[effect])
    if name.len > 0:
      if ordered:
        result.add(name)
      elif name notin result:
        result.add(name)
  if not ordered:
    result.sort()

func equivalent*(
    a, b: FsmModel, view = sameNames(), strict = false
): Option[string] =
  ## Returns `none` when `a` and `b` are equivalent under `view`, or `some(msg)`
  ## describing the first counterexample found.
  if view.trigger.isNil or view.guard.isNil or view.effect.isNil:
    raiseAssert "FsmNameView requires non-nil `trigger`, `guard`, and `effect` procs"
  validateModel(a)
  validateModel(b)
  if a.hasConstraints and not a.isValidFacts(FsmBits(), FsmBits()):
    return some("first machine has globally contradictory guard constraints")
  if b.hasConstraints and not b.isValidFacts(FsmBits(), FsmBits()):
    return some("second machine has globally contradictory guard constraints")
  let needScoped =
    hasCrossPartGuardCollision(a, view.guard) or hasCrossPartGuardCollision(b, view.guard)
  if not needScoped:
    let cDiff = checkConstraintsMatch(a, b, (false, FsmBits()), (false, FsmBits()), view.guard, "at start, ")
    if cDiff.isSome:
      return cDiff
  let startA = effectNames(a, a.startEffectsOf(), view.effect, strict)
  let startB = effectNames(b, b.startEffectsOf(), view.effect, strict)
  if startA != startB:
    let openB = if strict: "[" else: "{"
    let closeB = if strict: "]" else: "}"
    return some(
      "at start, initial effects differ: " & openB & startA.join(", ") & closeB &
        " vs " & openB & startB.join(", ") & closeB
    )

  let startPair = (a.initial, b.initial)
  var queue = @[startPair]
  var parents = {startPair: (startPair, "")}.toTable
  var checkedScopes: Table[(FsmBits, FsmBits), bool]
  var head = 0

  func pathText(
      parents: Table[(int, int), ((int, int), string)], pair: (int, int)
  ): string =
    var labels: seq[string]
    var at = pair
    while at != startPair:
      let (before, label) = parents.getOrDefault(at)
      labels.add(label)
      at = before
    for i in countdown(labels.high, 0):
      result &= labels[i] & (if i > 0: ", " else: "")

  while head < queue.len:
    let (x, y) = queue[head]
    inc head
    template where(): string =
      if (x, y) == startPair:
        "at start"
      else:
        "after " & pathText(parents, (x, y))

    if (x in a.final) != (y in b.final):
      return some(where & ", " & a.states[x] & " and " & b.states[y] & " differ on finality")
    if x in a.final:
      continue

    var clash = ""
    let triggersA = triggerMap(a, x, a.stateTriggers[x] + a.ambient[x], view.trigger, clash)
    if clash.len > 0:
      return some(where & ", in first machine: " & clash)
    let triggersB = triggerMap(b, y, b.stateTriggers[y] + b.ambient[y], view.trigger, clash)
    if clash.len > 0:
      return some(where & ", in second machine: " & clash)

    let namesA = sortedKeys(triggersA)
    let namesB = sortedKeys(triggersB)
    if namesA != namesB:
      return some(
        where & ", accepted triggers differ: {" & namesA.join(", ") & "} vs {" &
          namesB.join(", ") & "}"
      )

    if strict:
      let localA = sortedKeys(triggerMap(a, x, a.stateTriggers[x], view.trigger, clash))
      let localB = sortedKeys(triggerMap(b, y, b.stateTriggers[y], view.trigger, clash))
      if localA != localB:
        return some(
          where & ", local triggers differ: {" & localA.join(", ") & "} vs {" &
            localB.join(", ") & "}"
        )
      let ambA = sortedKeys(triggerMap(a, x, a.ambient[x], view.trigger, clash))
      let ambB = sortedKeys(triggerMap(b, y, b.ambient[y], view.trigger, clash))
      if ambA != ambB:
        return some(
          where & ", ambient triggers differ: {" & ambA.join(", ") & "} vs {" &
            ambB.join(", ") & "}"
        )

    for name in namesA:
      let ta = triggersA.getOrDefault(name)
      let tb = triggersB.getOrDefault(name)
      let directA = directGuards(a, x, ta)
      let directB = directGuards(b, y, tb)
      var mapA = projectGuards(a, x, constraintClosure(a, directA), view.guard, clash)
      if clash.len > 0:
        return some(where & ", in first machine: " & clash)
      var mapB = projectGuards(b, y, constraintClosure(b, directB), view.guard, clash)
      if clash.len > 0:
        return some(where & ", in second machine: " & clash)
      var guards: seq[string]
      for g in directA:
        let gn = view.guard(a.guards[g])
        if gn notin guards:
          guards.add(gn)
      for g in directB:
        let gn = view.guard(b.guards[g])
        if gn notin guards:
          guards.add(gn)
      guards.sort()
      let scopeA =
        if needScoped: activePartsOf(a, x, ta) else: (false, FsmBits())
      let scopeB =
        if needScoped: activePartsOf(b, y, tb) else: (false, FsmBits())
      if needScoped:
        let sk = (scopeA.parts, scopeB.parts)
        if sk notin checkedScopes:
          let cDiff = checkConstraintsMatch(a, b, scopeA, scopeB, view.guard, where & ", ")
          if cDiff.isSome:
            return cDiff
          checkedScopes[sk] = true
      bindMissingConstrained(a, x, scopeA, view.guard, guards, mapA, clash)
      if clash.len > 0:
        return some(where & ", in first machine: " & clash)
      bindMissingConstrained(b, y, scopeB, view.guard, guards, mapB, clash)
      if clash.len > 0:
        return some(where & ", in second machine: " & clash)
      if guards.len > FsmMaxComparedGuards:
        raiseAssert "states " & a.states[x] & " and " & b.states[y] & " have " &
          $guards.len & " distinct guards on " & name & " (limit is " &
          $FsmMaxComparedGuards & ")"

      var indexes: set[GuardIndex]
      for i in 0 ..< guards.len:
        indexes.incl(GuardIndex(i))
      for chosenIndexes in subsets(indexes, FsmMaxComparedGuards):
        var chosen: seq[string]
        for i in chosenIndexes:
          chosen.add(guards[i])
        let (trueA, falseA) = factsAndFalse(mapA, guards, chosen)
        let (trueB, falseB) = factsAndFalse(mapB, guards, chosen)
        let satA = a.isSatisfiable(trueA, falseA)
        let satB = b.isSatisfiable(trueB, falseB)
        if not satA and not satB:
          continue
        template label(): string =
          name & (if chosen.len > 0: "[" & chosen.join(", ") & "]" else: "")
        if satA != satB:
          return some(
            where & ", " & label & " is allowed by guard constraints in only one machine"
          )
        let ra = selectTransition(a, x, ta, trueA)
        let rb = selectTransition(b, y, tb, trueB)

        if (ra < 0) != (rb < 0):
          return some(where & ", " & label & " fires in only one machine")
        if ra < 0:
          continue
        let trA = a.transitions[x][ra]
        let trB = b.transitions[y][rb]
        if strict and trA.internal != trB.internal:
          return some(
            where & ", " & label & " is internal in only one machine"
          )
        let effectsA = effectNames(a, a.stepEffects(x, trA), view.effect, strict)
        let effectsB = effectNames(b, b.stepEffects(y, trB), view.effect, strict)
        if effectsA != effectsB:
          let openB = if strict: "[" else: "{"
          let closeB = if strict: "]" else: "}"
          return some(
            where & ", " & label & " runs " & openB & effectsA.join(", ") & closeB &
              " vs " & openB & effectsB.join(", ") & closeB
          )
        let next = (trA.target, trB.target)
        if next notin parents:
          parents[next] = ((x, y), label)
          queue.add(next)
  none(string)

func equivalent*[S1, T1, G1, E1, S2, T2, G2, E2](
    a: FsmMachine[S1, T1, G1, E1],
    b: FsmMachine[S2, T2, G2, E2],
    view = sameNames(),
    strict = false,
): Option[string] =
  ## Compares two typed `FsmMachine` values for behavioral equivalence, ignoring
  ## internal state names. Returns `none(string)` when equivalent or
  ## `some(counterexample)` giving the shortest diverging trace.
  equivalent(toModel(a), toModel(b), view, strict)
