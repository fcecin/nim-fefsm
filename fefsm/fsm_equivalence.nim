## Behavioral equivalence of two machines (`compare`, `equivalent`).
##
## `equivalent` answers yes or no. `compare` returns a `FsmEquivalenceResult`, which
## also tells what differs, the steps to the difference, and if the inputs were
## `invalid`, so that there was nothing to compare.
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
import ./private/[modelops, subsets, texts]

const FsmMaxComparedGuards* = FsmMaxCandidateGuards
  ## Maximum distinct guards across both machines for a single `(statePair, trigger)`.

type
  FsmNameProc* = proc(name: string): string {.noSideEffect, gcsafe, raises: [].}
    ## Maps an element name for comparison. Returning `""` hides an effect.

  FsmNameView* = object
    ## Renaming functions for triggers, guards, and effects during comparison. A
    ## proc that is `nil` keeps the names as they are.
    trigger*, guard*, effect*: FsmNameProc

  FsmEquivalenceResult* = object
    ## Outcome of `compare`. `trace` and `message` are empty when `equal`.
    equal*: bool
    invalid*: bool
      ## The inputs give no comparison, so `equal` is false and says nothing about
      ## the behavior: the view maps two names of one machine to one name, or no
      ## guard assignment satisfies the constraints of a machine. `message` names
      ## the machine and the reason. False for machines that only differ.
    trace*: seq[string]
      ## The steps from the start of both machines to the difference, each one
      ## as `Trigger` or `Trigger[Guards that hold]`. The last step is the one
      ## that the machines take in different ways. When they differ in a state
      ## or in the guard constraints, the trace ends there, and it is empty
      ## for a difference at the start.
    message*: string ## What differs, after the steps to it.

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

func clashText(what, first, second, name: string): string =
  ## Two names of one machine that the view maps to the one name `name`.
  what & " " & first & " and " & second & " both map to `" & name & "`"

func clashInStateText(what, first, second, state, name: string): string =
  ## As `clashText`, for names that meet in `state`.
  what & " " & first & " and " & second & " in " & state & " both map to `" & name & "`"

func triggerMap(
    m: FsmModel, state: int, bits: FsmBits, rename: FsmNameProc, clash: var string
): Table[string, int] =
  for trigger in bits:
    let name = rename(m.triggers[trigger])
    let other = result.getOrDefault(name, -1)
    if other >= 0:
      clash = clashInStateText(
        "triggers", m.triggers[other], m.triggers[trigger], m.states[state], name
      )
      return
    result[name] = trigger

func sortedKeys(t: Table[string, int]): seq[string] =
  for k in t.keys:
    result.add(k)
  result.sort()

func constraintClosure(m: FsmModel, seed: FsmBits): FsmBits =
  ## Closes `seed` under `m`'s constraint graph (guards linked by `exclusive`,
  ## `exhaustive`, or `implies`).
  result = seed
  if not m.hasConstraints or seed.isEmpty:
    return
  var changed = true
  while changed:
    changed = false
    for clause in m.exclusives:
      if not (clause * result).isEmpty:
        let next = result + clause
        if next != result:
          result = next
          changed = true
    for clause in m.exhaustives:
      if not (clause * result).isEmpty:
        let next = result + clause
        if next != result:
          result = next
          changed = true
    for (a, b) in m.implications:
      if (a in result) xor (b in result):
        result.incl(a)
        result.incl(b)
        changed = true

func projectGuards(
    m: FsmModel, state: int, ids: FsmBits, rename: FsmNameProc, clash: var string
): Table[string, int] =
  for guard in ids:
    let name = rename(m.guards[guard])
    let prev = result.getOrDefault(name, -1)
    if prev >= 0 and prev != guard:
      clash =
        clashInStateText("guards", m.guards[prev], m.guards[guard], m.states[state], name)
      return
    result[name] = guard

type PartScope = tuple[scoped: bool, parts: FsmBits]
  ## The parts of a composed product whose guards count in a comparison. A
  ## scope that is not `scoped` takes the guards of the whole machine.

const wholeMachine: PartScope = (false, FsmBits())

func guardInScope(m: FsmModel, scope: PartScope, g: int): bool {.inline.} =
  not scope.scoped or (g < m.guardPart.len and m.guardPart[g] in scope.parts)

func clauseInScope(m: FsmModel, scope: PartScope, clause: FsmBits): bool =
  if not scope.scoped:
    return true
  for g in clause:
    if not guardInScope(m, scope, g):
      return false
  true

func constrainedGuards(m: FsmModel, scope = wholeMachine): FsmBits =
  if not m.hasConstraints:
    return
  for clause in m.exclusives:
    if clauseInScope(m, scope, clause):
      result = result + clause
  for clause in m.exhaustives:
    if clauseInScope(m, scope, clause):
      result = result + clause
  for (a, b) in m.implications:
    if guardInScope(m, scope, a) and guardInScope(m, scope, b):
      result.incl(a)
      result.incl(b)

func activePartsOf(m: FsmModel, state, trigger: int): PartScope =
  ## Exact part scope for `(state, trigger)` using composed-product provenance
  ## (`guardPart`, `triggerPart`, `partsStepped`). Uncomposed single machines
  ## (`triggerPart.len == 0 and guardPart.len == 0`) are unscoped so all their
  ## constraints apply regardless of whether enum strings contain `.`.
  if m.triggerPart.len == 0 and m.guardPart.len == 0:
    return wholeMachine
  result.scoped = true
  if trigger in 0 ..< m.triggerPart.len:
    result.parts.incl(m.triggerPart[trigger])
  for tr in m.transitions[state]:
    if trigger in tr.triggers:
      result.parts = result.parts + tr.partsStepped

func hasCrossPartGuardCollision(m: FsmModel, rename: FsmNameProc): bool =
  ## True when two guards belonging to distinct parts of a composed product map
  ## to the same projected name under `rename` (requiring per-step part scoping
  ## of guard lookups). It does not decide how guard constraints are compared:
  ## `sharedConstrainedNames` does, so a shared name of unconstrained guards
  ## has no effect on the verdict.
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

type ConstraintPick = object
  ## Which guard constraints of a machine a comparison takes. `shared` holds
  ## the guards whose projected name does not tell one guard (see
  ## `sharedConstrainedNames`). With `onShared` the comparison takes only the
  ## constraints on such a guard, and without it only the other constraints.
  shared: FsmBits
  onShared: bool

func sharedConstrainedNames(m: FsmModel, rename: FsmNameProc): seq[string] =
  ## The projected names that two constrained guards of distinct parts of a
  ## composed product share. Such a name does not tell one guard, so the
  ## constraints on it can be compared only in the part scope of a step. Each
  ## other constraint is compared one time for the whole machine. A name that
  ## only unconstrained guards share needs no scope: no constraint is on it.
  if m.guardPart.len == 0 or not m.hasConstraints:
    return
  var partOf: Table[string, int]
  for g in constrainedGuards(m):
    if g >= m.guardPart.len:
      continue
    let name = rename(m.guards[g])
    let part = partOf.getOrDefault(name, -1)
    if part < 0:
      partOf[name] = m.guardPart[g]
    elif part != m.guardPart[g] and name notin result:
      result.add(name)

func guardsNamed(m: FsmModel, names: openArray[string], rename: FsmNameProc): FsmBits =
  ## The guards of `m` whose projected name is in `names`.
  if names.len == 0:
    return
  for g in 0 ..< m.guards.len:
    if rename(m.guards[g]) in names:
      result.incl(g)

func takes(pick: ConstraintPick, clause: FsmBits): bool {.inline.} =
  (not (clause * pick.shared).isEmpty) == pick.onShared

func takes(pick: ConstraintPick, a, b: int): bool {.inline.} =
  (a in pick.shared or b in pick.shared) == pick.onShared

func resolveGuardTwoStep(
    m: FsmModel,
    scope: PartScope,
    name: string,
    rename: FsmNameProc,
    allowOutOfScope: bool,
    clash: var string,
): int =
  ## Two-step guard lookup for projected `name`:
  ## 1. Check all guards of `m` in `scope` (constrained or unconstrained). If any
  ##    in-scope guard matches `name`, return its id (or report clash if two
  ##    constrained in-scope guards map to `name`); never fall back to another part.
  ## 2. Only when `allowOutOfScope` is true (comparing an unscoped monolith
  ##    against a scoped product) and no in-scope guard has `name`, check
  ##    constrained guards outside `scope`.
  result = -1
  let constrained = constrainedGuards(m)
  var foundAny = -1
  var foundConstrained = -1
  for g in 0 ..< m.guards.len:
    if not guardInScope(m, scope, g):
      continue
    if rename(m.guards[g]) == name:
      if g in constrained:
        if foundConstrained >= 0 and foundConstrained != g:
          clash = clashText("guards", m.guards[foundConstrained], m.guards[g], name)
          return -1
        foundConstrained = g
      elif foundAny < 0:
        foundAny = g
  if foundConstrained >= 0:
    return foundConstrained
  if foundAny >= 0:
    return foundAny
  if allowOutOfScope:
    for g in constrained:
      if guardInScope(m, scope, g):
        continue
      if rename(m.guards[g]) == name:
        if result >= 0 and result != g:
          clash = clashText("guards", m.guards[result], m.guards[g], name)
          return -1
        result = g

func projectScopedConstrained(
    m: FsmModel, scope: PartScope, rename: FsmNameProc, skip: FsmBits, clash: var string
): Table[string, int] =
  let ids = constrainedGuards(m, scope)
  for guard in ids:
    if guard in skip:
      continue
    let name = rename(m.guards[guard])
    let prev = result.getOrDefault(name, -1)
    if prev >= 0 and prev != guard:
      clash = clashText("guards", m.guards[prev], m.guards[guard], name)
      return
    result[name] = guard

func lookupDstGuard(
    dst: FsmModel,
    srcScope, dstScope: PartScope,
    dstMap: var Table[string, int],
    name: string,
    rename: FsmNameProc,
    clash: var string,
): int =
  if name in dstMap:
    return dstMap.getOrDefault(name, -1)
  if not dstScope.scoped:
    return -1
  let resolved =
    resolveGuardTwoStep(dst, dstScope, name, rename, allowOutOfScope = not srcScope.scoped, clash)
  if clash.len > 0:
    return -1
  dstMap[name] = resolved
  resolved

type ConstraintSide = object
  ## What a comparison of guard constraints takes from one machine.
  label: string ## The machine in a message: `first machine`.
  scope: PartScope
  pick: ConstraintPick

func checkEntails(
    src, dst: FsmModel,
    srcSide, dstSide: ConstraintSide,
    dstMap: var Table[string, int],
    rename: FsmNameProc,
    clash: var string,
): Option[string] =
  ## Verifies that every guard constraint of `src` that `srcSide` takes is
  ## logically entailed by `dst`'s guard constraints under `rename`.
  if not src.hasConstraints:
    return none(string)

  template lookup(name: string): int =
    let id = lookupDstGuard(dst, srcSide.scope, dstSide.scope, dstMap, name, rename, clash)
    if clash.len > 0:
      return none(string)
    id

  for clause in src.exclusives:
    if not clauseInScope(src, srcSide.scope, clause) or not srcSide.pick.takes(clause):
      continue
    let members = clause.members()
    if members.len < 2:
      continue
    for i in 0 ..< members.len:
      let nameI = rename(src.guards[members[i]])
      let guardI = lookup(nameI)
      for j in i + 1 ..< members.len:
        let nameJ = rename(src.guards[members[j]])
        let guardJ = lookup(nameJ)
        var trueDst: FsmBits
        if guardI >= 0:
          trueDst.incl(guardI)
        if guardJ >= 0:
          trueDst.incl(guardJ)
        if dst.isSatisfiable(trueDst, FsmBits()):
          return some(
            "guard constraints differ: " & srcSide.label & " forbids " &
              braced([nameI, nameJ]) & " simultaneously, but " & dstSide.label & " allows it"
          )
  for clause in src.exhaustives:
    if not clauseInScope(src, srcSide.scope, clause) or not srcSide.pick.takes(clause):
      continue
    var falseDst: FsmBits
    var names: seq[string]
    for g in clause:
      let name = rename(src.guards[g])
      names.add(name)
      let dstGuard = lookup(name)
      if dstGuard >= 0:
        falseDst.incl(dstGuard)
    if dst.isSatisfiable(FsmBits(), falseDst):
      return some(
        "guard constraints differ: " & srcSide.label & " requires at least one of " &
          braced(names) & ", but " & dstSide.label & " allows none"
      )
  for (ga, gb) in src.implications:
    if ga == gb or not guardInScope(src, srcSide.scope, ga) or
        not guardInScope(src, srcSide.scope, gb) or not srcSide.pick.takes(ga, gb):
      continue
    let na = rename(src.guards[ga])
    let nb = rename(src.guards[gb])
    let dga = lookup(na)
    let dgb = lookup(nb)
    var trueDst, falseDst: FsmBits
    if dga >= 0:
      trueDst.incl(dga)
    if dgb >= 0:
      falseDst.incl(dgb)
    if dst.isSatisfiable(trueDst, falseDst):
      return some(
        "guard constraints differ: " & srcSide.label & " requires " & na & " => " & nb &
          ", but " & dstSide.label & " allows " & na & " without " & nb
      )
  none(string)

func checkConstraintsMatch(
    a, b: FsmModel,
    scopeA, scopeB: PartScope,
    pickA, pickB: ConstraintPick,
    rename: FsmNameProc,
    prefix: string,
    invalid: var bool,
): Option[string] =
  ## Compares the picked guard constraints of the two machines: each one of a
  ## machine must follow from the constraints of the other. `prefix` tells
  ## where the comparison is, for a message. Sets `invalid` when `rename` gives two
  ## guards of a machine one name.
  if not a.hasConstraints and not b.hasConstraints:
    return none(string)
  var clash = ""
  template clashIn(which: string): Option[string] =
    invalid = true
    some(prefix & "in " & which & " machine: " & clash)

  # The comparison of the constraints with no shared name looks a guard up by
  # its name in the whole machine, so it leaves out the guards of a shared name.
  let skipA = if pickA.onShared: FsmBits() else: pickA.shared
  let skipB = if pickB.onShared: FsmBits() else: pickB.shared
  var mapA = projectScopedConstrained(a, scopeA, rename, skipA, clash)
  if clash.len > 0:
    return clashIn("first")
  var mapB = projectScopedConstrained(b, scopeB, rename, skipB, clash)
  if clash.len > 0:
    return clashIn("second")
  let sideA = ConstraintSide(label: "first machine", scope: scopeA, pick: pickA)
  let sideB = ConstraintSide(label: "second machine", scope: scopeB, pick: pickB)
  let onlyInA = checkEntails(a, b, sideA, sideB, mapB, rename, clash)
  if clash.len > 0:
    return clashIn("second")
  if onlyInA.isSome:
    return some(prefix & onlyInA.get())
  let onlyInB = checkEntails(b, a, sideB, sideA, mapA, rename, clash)
  if clash.len > 0:
    return clashIn("first")
  if onlyInB.isSome:
    return some(prefix & onlyInB.get())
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
  ## For any projected guard name in `allGuards`, binds any matching constrained
  ## guard of `m` (strictly in-scope when `scope.scoped`, so inactive parts
  ## never leak constraints across `withoutParts()`), and detects collisions
  ## against both already-bound direct guards and other constrained guards.
  if not m.hasConstraints or allGuards.len == 0:
    return
  let constrained = constrainedGuards(m)
  for name in allGuards:
    var found = mapping.getOrDefault(name, -1)
    if scope.scoped:
      for guard in 0 ..< m.guards.len:
        if not guardInScope(m, scope, guard):
          continue
        if rename(m.guards[guard]) == name:
          if guard in constrained:
            if found >= 0 and found != guard:
              clash = clashInStateText(
                "guards", m.guards[found], m.guards[guard], m.states[state], name
              )
              return
            found = guard
    else:
      for guard in constrained:
        if rename(m.guards[guard]) == name:
          if found >= 0 and found != guard:
            clash = clashInStateText(
              "guards", m.guards[found], m.guards[guard], m.states[state], name
            )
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

func listed(names: seq[string], ordered: bool): string =
  ## Effect names as a list `[A, B]` when their order counts, and as a set
  ## `{A, B}` when it does not.
  if ordered:
    "[" & names.join(", ") & "]"
  else:
    braced(names)

type
  StatePair = (int, int) ## A state of the first machine and one of the second.

  Comparison = object
    ## One run of `compare`: what its inputs give one time, and its
    ## breadth-first search over the pairs of states that the same steps reach.
    view: FsmNameView
    strict: bool
    needScoped: bool
      ## Guards of two parts share a projected name, so each step looks its
      ## guards up in the scope of the parts that take the step.
    sharedNames: seq[string] ## See `sharedConstrainedNames`, for both machines.
    sharedA, sharedB: FsmBits ## The guards of each machine with such a name.
    startPair: StatePair
    queue: seq[StatePair]
    parents: Table[StatePair, (StatePair, string)]
      ## For each pair that the search reached, the pair before it and the
      ## label of the step between them. The start pair is its own parent.
    checkedScopes: Table[(FsmBits, FsmBits), bool]
      ## The part scopes in which the constraints on shared names are compared.
    trace: seq[string] ## The steps to the difference, once the search has one.
    invalid: bool ## The difference is a mistake in the inputs (`refused`).

  TriggerCase = object
    ## One trigger name that both states of a pair accept, ready for the walk
    ## over its guard assignments.
    name: string
    triggerA, triggerB: int ## The trigger of each machine with this name.
    guards: seq[string]
      ## The projected names of the guards on the trigger in either machine,
      ## sorted.
    mapA, mapB: Table[string, int] ## The guard of each machine for a name.

func stepsTo(cmp: Comparison, pair: StatePair): seq[string] =
  ## The labels of the steps from the start pair to `pair`.
  var at = pair
  while at != cmp.startPair:
    let (before, label) = cmp.parents.getOrDefault(at)
    result.add(label)
    at = before
  result.reverse()

func where(cmp: Comparison, pair: StatePair): string =
  ## Where `pair` is, for a message: `at start`, or `after` the labels of the
  ## steps from the start pair to it.
  if pair == cmp.startPair:
    "at start"
  else:
    "after " & cmp.stepsTo(pair).join(", ")

func refused(cmp: var Comparison, message: string): Option[string] =
  ## Ends the comparison for inputs that cannot be compared.
  cmp.invalid = true
  some(message)

func compareOutcomes(
    cmp: var Comparison, a, b: FsmModel, pair: StatePair, tc: TriggerCase
): Option[string] =
  ## Compares what each machine does on the trigger of `tc` under every
  ## assignment of its guards: whether the constraints allow the assignment,
  ## whether a transition fires, and the effects that run. Queues the pair of
  ## target states of each step that agrees.
  let (x, y) = pair
  var indexes: set[GuardIndex]
  for i in 0 ..< tc.guards.len:
    indexes.incl(GuardIndex(i))
  for chosenIndexes in subsets(indexes, FsmMaxComparedGuards):
    var chosen: seq[string]
    for i in chosenIndexes:
      chosen.add(tc.guards[i])
    let (trueA, falseA) = factsAndFalse(tc.mapA, tc.guards, chosen)
    let (trueB, falseB) = factsAndFalse(tc.mapB, tc.guards, chosen)
    let satA = a.isSatisfiable(trueA, falseA)
    let satB = b.isSatisfiable(trueB, falseB)
    if not satA and not satB:
      continue
    template label(): string =
      tc.name & (if chosen.len > 0: "[" & chosen.join(", ") & "]" else: "")

    template differs(what: string): Option[string] =
      cmp.trace.add(label)
      some(cmp.where(pair) & ", " & label & what)

    if satA != satB:
      return differs(" is allowed by guard constraints in only one machine")
    let rankA = selectTransition(a, x, tc.triggerA, trueA)
    let rankB = selectTransition(b, y, tc.triggerB, trueB)
    if (rankA < 0) != (rankB < 0):
      return differs(" fires in only one machine")
    if rankA < 0:
      continue
    let trA = a.transitions[x][rankA]
    let trB = b.transitions[y][rankB]
    if cmp.strict and trA.internal != trB.internal:
      return differs(" is internal in only one machine")
    let effectsA = effectNames(a, a.stepEffects(x, trA), cmp.view.effect, cmp.strict)
    let effectsB = effectNames(b, b.stepEffects(y, trB), cmp.view.effect, cmp.strict)
    if effectsA != effectsB:
      return differs(
        " runs " & listed(effectsA, cmp.strict) & " vs " & listed(effectsB, cmp.strict)
      )
    let next = (trA.target, trB.target)
    if next notin cmp.parents:
      cmp.parents[next] = (pair, label)
      cmp.queue.add(next)
  none(string)

func compareTrigger(
    cmp: var Comparison, a, b: FsmModel, pair: StatePair, name: string, ta, tb: int
): Option[string] =
  ## Compares the two machines on the trigger `name` at `pair`. First maps the
  ## projected name of each guard on the trigger to the guard of each machine,
  ## and compares the constraints on shared names in the part scope of the
  ## step. Then walks the guard assignments (`compareOutcomes`).
  let (x, y) = pair
  let rename = cmp.view.guard
  template inMachine(which, clash: string): Option[string] =
    cmp.refused(cmp.where(pair) & ", in " & which & " machine: " & clash)

  var clash = ""
  var tc = TriggerCase(name: name, triggerA: ta, triggerB: tb)
  let directA = guardsOn(a, x, ta)
  let directB = guardsOn(b, y, tb)
  tc.mapA = projectGuards(a, x, constraintClosure(a, directA), rename, clash)
  if clash.len > 0:
    return inMachine("first", clash)
  tc.mapB = projectGuards(b, y, constraintClosure(b, directB), rename, clash)
  if clash.len > 0:
    return inMachine("second", clash)
  for g in directA:
    let guardName = rename(a.guards[g])
    if guardName notin tc.guards:
      tc.guards.add(guardName)
  for g in directB:
    let guardName = rename(b.guards[g])
    if guardName notin tc.guards:
      tc.guards.add(guardName)
  tc.guards.sort()
  let scopeA =
    if cmp.needScoped: activePartsOf(a, x, ta) else: wholeMachine
  let scopeB =
    if cmp.needScoped: activePartsOf(b, y, tb) else: wholeMachine
  if cmp.needScoped and cmp.sharedNames.len > 0:
    let scopeKey = (scopeA.parts, scopeB.parts)
    if scopeKey notin cmp.checkedScopes:
      let constraintDiff = checkConstraintsMatch(
        a, b, scopeA, scopeB,
        ConstraintPick(shared: cmp.sharedA, onShared: true),
        ConstraintPick(shared: cmp.sharedB, onShared: true),
        rename, cmp.where(pair) & ", ", cmp.invalid,
      )
      if constraintDiff.isSome:
        return constraintDiff
      cmp.checkedScopes[scopeKey] = true
  bindMissingConstrained(a, x, scopeA, rename, tc.guards, tc.mapA, clash)
  if clash.len > 0:
    return inMachine("first", clash)
  bindMissingConstrained(b, y, scopeB, rename, tc.guards, tc.mapB, clash)
  if clash.len > 0:
    return inMachine("second", clash)
  if tc.guards.len > FsmMaxComparedGuards:
    raiseAssert "states " & a.states[x] & " and " & b.states[y] & " have " &
      $tc.guards.len & " distinct guards on " & name & " (limit is " &
      $FsmMaxComparedGuards & ")"
  cmp.compareOutcomes(a, b, pair, tc)

func comparePair(
    cmp: var Comparison, a, b: FsmModel, pair: StatePair
): Option[string] =
  ## Compares the two states of `pair`: whether both are final, the triggers
  ## that they accept, and each such trigger (`compareTrigger`).
  let (x, y) = pair

  if (x in a.final) != (y in b.final):
    return some(
      cmp.where(pair) & ", " & a.states[x] & " and " & b.states[y] & " differ on finality"
    )
  if x in a.final:
    return none(string)

  let rename = cmp.view.trigger
  var clash = ""
  let triggersA = triggerMap(a, x, a.stateTriggers[x] + a.ambient[x], rename, clash)
  if clash.len > 0:
    return cmp.refused(cmp.where(pair) & ", in first machine: " & clash)
  let triggersB = triggerMap(b, y, b.stateTriggers[y] + b.ambient[y], rename, clash)
  if clash.len > 0:
    return cmp.refused(cmp.where(pair) & ", in second machine: " & clash)

  let namesA = sortedKeys(triggersA)
  let namesB = sortedKeys(triggersB)
  if namesA != namesB:
    return some(
      cmp.where(pair) & ", accepted triggers differ: " & braced(namesA) & " vs " &
        braced(namesB)
    )

  if cmp.strict:
    # Each of these sets is a part of the accepted triggers above, so no two
    # of its names clash here.
    let localA = sortedKeys(triggerMap(a, x, a.stateTriggers[x], rename, clash))
    let localB = sortedKeys(triggerMap(b, y, b.stateTriggers[y], rename, clash))
    if localA != localB:
      return some(
        cmp.where(pair) & ", local triggers differ: " & braced(localA) & " vs " &
          braced(localB)
      )
    let ambientA = sortedKeys(triggerMap(a, x, a.ambient[x], rename, clash))
    let ambientB = sortedKeys(triggerMap(b, y, b.ambient[y], rename, clash))
    if ambientA != ambientB:
      return some(
        cmp.where(pair) & ", ambient triggers differ: " & braced(ambientA) & " vs " &
          braced(ambientB)
      )

  for name in namesA:
    let difference = cmp.compareTrigger(
      a, b, pair, name, triggersA.getOrDefault(name), triggersB.getOrDefault(name)
    )
    if difference.isSome:
      return difference
  none(string)

func setSharedNames(cmp: var Comparison, a, b: FsmModel) =
  ## Finds the guard names that need the part scope of a step.
  let rename = cmp.view.guard
  cmp.needScoped =
    hasCrossPartGuardCollision(a, rename) or hasCrossPartGuardCollision(b, rename)
  cmp.sharedNames = sharedConstrainedNames(a, rename)
  for name in sharedConstrainedNames(b, rename):
    if name notin cmp.sharedNames:
      cmp.sharedNames.add(name)
  cmp.sharedA = guardsNamed(a, cmp.sharedNames, rename)
  cmp.sharedB = guardsNamed(b, cmp.sharedNames, rename)

func compareStart(cmp: var Comparison, a, b: FsmModel): Option[string] =
  ## Compares what holds before the first step: the guard constraints and the
  ## effects of the start.
  if a.isContradictory:
    return cmp.refused("first machine has globally contradictory guard constraints")
  if b.isContradictory:
    return cmp.refused("second machine has globally contradictory guard constraints")
  # The guard constraints of the two machines must agree. A constraint is
  # compared one time, here, for the whole machine, when the name of each of
  # its guards tells one constrained guard. Only a constraint on a name that
  # constrained guards of two parts share is compared in the part scope of each
  # reachable step. Thus a part whose guard names only happen to be the names
  # of another part does not change how the other constraints are compared.
  let constraintDiff = checkConstraintsMatch(
    a, b, wholeMachine, wholeMachine,
    ConstraintPick(shared: cmp.sharedA), ConstraintPick(shared: cmp.sharedB),
    cmp.view.guard, "at start, ", cmp.invalid,
  )
  if constraintDiff.isSome:
    return constraintDiff
  let startA = effectNames(a, a.startEffectsOf(), cmp.view.effect, cmp.strict)
  let startB = effectNames(b, b.startEffectsOf(), cmp.view.effect, cmp.strict)
  if startA != startB:
    return some(
      "at start, initial effects differ: " & listed(startA, cmp.strict) & " vs " &
        listed(startB, cmp.strict)
    )
  none(string)

func findDifference(cmp: var Comparison, a, b: FsmModel): Option[string] =
  ## Searches the reachable pairs of states breadth-first, so the first pair
  ## with a difference is one with the fewest steps to it. Leaves these steps
  ## in `cmp.trace`.
  result = cmp.compareStart(a, b)
  if result.isSome:
    return
  cmp.queue = @[cmp.startPair]
  cmp.parents = {cmp.startPair: (cmp.startPair, "")}.toTable
  var head = 0
  while head < cmp.queue.len:
    let pair = cmp.queue[head]
    inc head
    result = cmp.comparePair(a, b, pair)
    if result.isSome:
      cmp.trace = cmp.stepsTo(pair) & cmp.trace
      return

func completed(view: FsmNameView): FsmNameView =
  ## `view` with each proc that is `nil` replaced by the one that keeps a name.
  result = view
  if result.trigger.isNil:
    result.trigger = keep
  if result.guard.isNil:
    result.guard = keep
  if result.effect.isNil:
    result.effect = keep

func compare*(
    a, b: FsmModel, view = FsmNameView(), strict = false
): FsmEquivalenceResult =
  ## Compares two models under `view`, and gives the counterexample as a value:
  ## the steps that lead to the first difference and what differs. `invalid` marks
  ## inputs that give no comparison.
  validateModel(a)
  validateModel(b)
  var cmp = Comparison(
    view: view.completed, strict: strict, startPair: (a.initial, b.initial)
  )
  cmp.setSharedNames(a, b)
  let difference = cmp.findDifference(a, b)
  if difference.isSome:
    FsmEquivalenceResult(
      invalid: cmp.invalid, trace: cmp.trace, message: difference.get
    )
  else:
    FsmEquivalenceResult(equal: true)

func compare*[S1, T1, G1, E1, S2, T2, G2, E2](
    a: FsmMachine[S1, T1, G1, E1],
    b: FsmMachine[S2, T2, G2, E2],
    view = FsmNameView(),
    strict = false,
): FsmEquivalenceResult =
  ## Compares two typed `FsmMachine` values, ignoring internal state names.
  fsm_equivalence.compare(toModel(a), toModel(b), view, strict)

func `$`*(r: FsmEquivalenceResult): string =
  ## `equivalent`, or the message of the difference.
  if r.equal: "equivalent" else: r.message

func equivalent*(a, b: FsmModel, view = FsmNameView(), strict = false): bool =
  ## True when `a` and `b` are equivalent under `view`. `compare` tells why they
  ## are not.
  ##
  ## Inputs that cannot be compared give false too: a view that maps two names of
  ## one machine to one name, or guard constraints that contradict each other. So
  ## `not equivalent(a, b)` does not prove that the behavior differs. For that,
  ## check that `compare(a, b)` is neither `equal` nor `invalid`.
  compare(a, b, view, strict).equal

func equivalent*[S1, T1, G1, E1, S2, T2, G2, E2](
    a: FsmMachine[S1, T1, G1, E1],
    b: FsmMachine[S2, T2, G2, E2],
    view = FsmNameView(),
    strict = false,
): bool =
  ## True when two typed `FsmMachine` values are behaviorally equivalent, ignoring
  ## internal state names. `compare` tells why they are not, and its `invalid`
  ## tells inputs that cannot be compared from machines that differ.
  fsm_equivalence.compare(toModel(a), toModel(b), view, strict).equal
