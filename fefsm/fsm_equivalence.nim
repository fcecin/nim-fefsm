## Behavioral equivalence of two machines (`compare`, `equivalent`).
##
## `equivalent` answers yes or no. `compare` returns a `FsmEquivalenceResult`, which
## also tells what differs, the shortest counterexample trace, and if the inputs were
## `invalid`, so that there was nothing to compare.
##
## Two machines are equivalent under a `FsmNameView` when they produce the same
## start effects, have logically equivalent guard constraints, and walking reachable
## state pairs from `(a.initial, b.initial)` agree on finality, accepted triggers,
## firing behavior, and effects for every valid guard assignment. State names do not
## matter, so a composed `FsmProduct` can be proven equivalent to a monolithic
## machine.
##
## A `FsmNameView` must keep distinct names distinguishable wherever merging them
## would alter or mask behavior: if two distinct used guards of one machine, two
## triggers accepted by one state, or two distinct non-hidden effects fired in one
## step map to the same projected name, `compare` reports `invalid = true`. Use
## `withoutParts(rename = ...)` when comparing a product whose parts share a guard,
## trigger, or same-step effect name.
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
import ./private/[constraints, modelops, subsets, texts]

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
      ## the behavior: the view maps two used guards of one machine, two triggers
      ## accepted by one state, or two distinct non-hidden effects of one step to
      ## one name, guard constraints contradict each other, or a pair exceeds the
      ## guard/SAT bound.
      ## `message` names the machine and the reason. False for machines that only
      ## differ.
    trace*: seq[string]
      ## Shortest sequence of steps from the start of both machines to the first
      ## difference, each as `Trigger` or `Trigger[Guards that hold]`.
    message*: string ## What differs, after the steps to it.

func keep(name: string): string =
  name

func dropPart(name: string): string =
  let at = name.find('.')
  if at < 0: name else: name[at + 1 .. ^1]

func renameOrDrop(name: string, renames: seq[(string, string)]): string =
  for (src, dst) in renames:
    if name == src:
      return dst
  dropPart(name)

func isOccurrence(suffix: string): bool =
  ## True for what `compose` adds to the name of a guard, such as `#2`, `#2#2` in a
  ## nested product, or `#2@2` where two names would clash. Each other `#` is a part
  ## of the name of the guard, as in `C#` or `C#1`.
  var i = 0
  while i < suffix.len:
    if suffix[i] notin {'#', '@'}:
      return false
    inc i
    if i >= suffix.len or suffix[i] notin {'1' .. '9'}:
      return false
    let start = i
    while i < suffix.len and suffix[i] in Digits:
      inc i
    if i - start == 1 and suffix[start] == '1':
      return false
  true

func renameGuard(name: string, renames: seq[(string, string)]): string =
  ## As `renameOrDrop`, and an entry for `part.Guard` also renames its later
  ## occurrences (`part.Guard#2`, `part.Guard#3`, nested `#2#2`). An exact
  ## per-occurrence entry takes precedence because matching begins from the full name.
  for (src, dst) in renames:
    if name == src:
      return dst
  var at = name.rfind('#')
  while at > 0:
    if isOccurrence(name[at .. ^1]):
      for (src, dst) in renames:
        if name[0 ..< at] == src:
          return dst & name[at .. ^1]
    at = name.rfind('#', last = at - 1)
  dropPart(name)

func withoutParts*(
    hidden: openArray[string] = [],
    rename: openArray[(string, string)] = [],
): FsmNameView =
  ## View for comparing a composed `FsmProduct` against a single machine: strips
  ## `part.` prefixes and optionally hides all effects from parts in `hidden`.
  ## `rename` overrides specific qualified names (e.g. `{"worker.Ready": "WorkerReady"}`)
  ## before stripping prefixes, so products whose parts share a guard, trigger, or
  ## same-step effect name stay injective. An entry for a guard also renames its
  ## later occurrences (`worker.Ready#2` -> `WorkerReady#2`).
  ##
  ## The view sees only names, so it treats text before the first `.` as a part
  ## prefix in the single machine too. When a name of that machine contains a `.`
  ## of its own (such as the enum string `"net.Go"`), pass an identity entry to
  ## preserve it: `{"net.Go": "net.Go"}`.
  let parts = @hidden
  let renames = @rename
  FsmNameView(
    trigger: proc(name: string): string {.noSideEffect, gcsafe, raises: [].} =
      renameOrDrop(name, renames),
    guard: proc(name: string): string {.noSideEffect, gcsafe, raises: [].} =
      renameGuard(name, renames),
    effect: proc(name: string): string {.noSideEffect, gcsafe, raises: [].} =
      for (src, dst) in renames:
        if name == src:
          return dst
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

func usedGuards(m: FsmModel): FsmBits =
  ## All guards referenced by any transition or guard constraint of `m`.
  ## Unused enum values (e.g. when two parts share a single Nim guard enum) are
  ## excluded so they never cause false name collisions.
  for s in 0 ..< m.transitions.len:
    for tr in m.transitions[s]:
      for g in tr.guards:
        result.incl(g)
      for g in tr.negated:
        result.incl(g)
  for clause in m.exclusives:
    result = result + clause
  for clause in m.exhaustives:
    result = result + clause
  for (a, b) in m.implications:
    result.incl(a)
    result.incl(b)

func projectUsedGuards(
    m: FsmModel, rename: FsmNameProc, clash: var string
): Table[string, int] =
  ## Maps each projected guard name to its unique guard id in `m`. Sets `clash`
  ## if two distinct used guards of `m` map to the same projected name.
  for guard in usedGuards(m):
    let name = rename(m.guards[guard])
    let prev = result.getOrDefault(name, -1)
    if prev >= 0 and prev != guard:
      clash = clashText("guards", m.guards[prev], m.guards[guard], name)
      return
    result[name] = guard

func onLaterGuard(m: FsmModel, clause: FsmBits): bool {.inline.} =
  ## True for a constraint that `compose` copied to a later guard occurrence
  ## (`occurrences > 1`). It is no independent constraint of its own; the step
  ## outcome walk enforces it only where both machines know that guard.
  not (clause * m.laterGuards).isEmpty

func checkEntails(
    src, dst: FsmModel,
    srcLabel, dstLabel: string,
    dstMap: Table[string, int],
    rename: FsmNameProc,
    satLimit: var bool,
): Option[string] =
  ## Verifies that every guard constraint of `src` (excluding lifted later-occurrence
  ## copies) is logically entailed by `dst`'s guard constraints under `rename`.
  if not src.hasConstraints:
    return none(string)

  for clause in src.exclusives:
    if src.onLaterGuard(clause):
      continue
    let members = clause.members()
    if members.len < 2:
      continue
    for i in 0 ..< members.len:
      let nameI = rename(src.guards[members[i]])
      let guardI = dstMap.getOrDefault(nameI, -1)
      for j in i + 1 ..< members.len:
        let nameJ = rename(src.guards[members[j]])
        let guardJ = dstMap.getOrDefault(nameJ, -1)
        var trueDst: FsmBits
        if guardI >= 0:
          trueDst.incl(guardI)
        if guardJ >= 0:
          trueDst.incl(guardJ)
        case dst.tryIsSatisfiable(trueDst, FsmBits())
        of satTooLarge:
          satLimit = true
          return some(satLimitText)
        of satPossible:
          return some(
            "guard constraints differ: " & srcLabel & " forbids " &
              braced([nameI, nameJ]) & " simultaneously, but " & dstLabel & " allows it"
          )
        of satImpossible:
          discard

  for clause in src.exhaustives:
    if src.onLaterGuard(clause):
      continue
    var falseDst: FsmBits
    var names: seq[string]
    for g in clause:
      let name = rename(src.guards[g])
      names.add(name)
      let dstGuard = dstMap.getOrDefault(name, -1)
      if dstGuard >= 0:
        falseDst.incl(dstGuard)
    case dst.tryIsSatisfiable(FsmBits(), falseDst)
    of satTooLarge:
      satLimit = true
      return some(satLimitText)
    of satPossible:
      return some(
        "guard constraints differ: " & srcLabel & " requires at least one of " &
          braced(names) & ", but " & dstLabel & " allows none"
      )
    of satImpossible:
      discard

  for (ga, gb) in src.implications:
    if ga == gb or src.onLaterGuard(toBits([ga, gb])):
      continue
    let na = rename(src.guards[ga])
    let nb = rename(src.guards[gb])
    let dga = dstMap.getOrDefault(na, -1)
    let dgb = dstMap.getOrDefault(nb, -1)
    var trueDst, falseDst: FsmBits
    if dga >= 0:
      trueDst.incl(dga)
    if dgb >= 0:
      falseDst.incl(dgb)
    case dst.tryIsSatisfiable(trueDst, falseDst)
    of satTooLarge:
      satLimit = true
      return some(satLimitText)
    of satPossible:
      return some(
        "guard constraints differ: " & srcLabel & " requires " & na & " => " & nb &
          ", but " & dstLabel & " allows " & na & " without " & nb
      )
    of satImpossible:
      discard

  none(string)

func effectNames(
    m: FsmModel,
    effects: seq[int],
    rename: FsmNameProc,
    ordered: bool,
    clash: var string,
): seq[string] =
  var seen: Table[string, int]
  for effect in effects:
    let name = rename(m.effects[effect])
    if name.len > 0:
      let prev = seen.getOrDefault(name, -1)
      if prev >= 0 and prev != effect:
        clash = clashText("effects", m.effects[prev], m.effects[effect], name)
        return
      seen[name] = effect
      if ordered or prev < 0:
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
    ## One run of `compare`: injective guard maps, Hopcroft-Karp union-find over
    ## `(a.states + b.states)`, and breadth-first search over state pairs.
    view: FsmNameView
    strict: bool
    mapA, mapB: Table[string, int] ## Projected guard name -> unique guard id.
    startPair: StatePair
    offsetB: int ## `a.states.len`, offsetting `b`'s state ids in union-find.
    ufParent: seq[int]
    queue: seq[StatePair]
    parents: Table[StatePair, (StatePair, string)]
      ## For each reached pair, the parent pair and step label. Start pair is its own parent.
    trace: seq[string] ## Steps to the first difference.
    invalid: bool ## True when the inputs cannot be compared (`refused`).

  TriggerCase = object
    ## One trigger name that both states of a pair accept, ready for the walk
    ## over its guard assignments.
    name: string
    triggerA, triggerB: int
    guards: seq[string] ## Projected names of guards on the trigger in either machine, sorted.
    idsA, idsB: seq[int] ## Parallel to `guards`: guard id in `a`/`b`, or `-1`.

func findRoot(uf: var seq[int], x: int): int =
  result = x
  while uf[result] != result:
    result = uf[result]
  var cur = x
  while uf[cur] != result:
    let next = uf[cur]
    uf[cur] = result
    cur = next

func joins(cmp: var Comparison, pair: StatePair): bool =
  ## Hopcroft-Karp equivalence class merge: returns true iff `pair` joins two
  ## previously distinct state classes. Bounds explored pairs to `|S1| + |S2| - 1`.
  let ra = cmp.ufParent.findRoot(pair[0])
  let rb = cmp.ufParent.findRoot(cmp.offsetB + pair[1])
  if ra == rb:
    return false
  cmp.ufParent[rb] = ra
  true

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

func compareStates(
    cmp: var Comparison, a, b: FsmModel, pair: StatePair
): Option[string] =
  ## Compares the two states of `pair` without taking a step: finality and
  ## accepted trigger sets. Checking on enqueue guarantees the first difference
  ## found is strictly shortest.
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
  none(string)

func sharedFacts(
    own, other: openArray[int], chosenMask: int
): tuple[holding, failing: FsmBits] =
  ## The facts of `chosenMask` on guards known to both machines, mapped to the
  ## guard ids of `own`.
  for i in 0 ..< own.len:
    if own[i] >= 0 and other[i] >= 0:
      if (chosenMask and (1 shl i)) != 0:
        result.holding.incl(own[i])
      else:
        result.failing.incl(own[i])

func compareOutcomes(
    cmp: var Comparison, a, b: FsmModel, pair: StatePair, tc: TriggerCase
): Option[string] =
  ## Compares what each machine does on `tc` under every guard assignment. The walk
  ## over the assignments flips guard ids and looks up no name. An assignment under
  ## which both machines fire still maps the names of the effects and looks up the
  ## pair of target states.
  let (x, y) = pair
  let n = tc.guards.len
  var chosenMask = 0
  var trueA, falseA, trueB, falseB: FsmBits
  for i in 0 ..< n:
    if tc.idsA[i] >= 0:
      falseA.incl(tc.idsA[i])
    if tc.idsB[i] >= 0:
      falseB.incl(tc.idsB[i])

  template evalCurrent() =
    block stepBlock:
      let outA = a.tryIsSatisfiable(trueA, falseA)
      let outB = b.tryIsSatisfiable(trueB, falseB)
      if outA == satTooLarge or outB == satTooLarge:
        return cmp.refused(cmp.where(pair) & ", " & satLimitText)
      let satA = outA == satPossible
      let satB = outB == satPossible
      if not satA and not satB:
        break stepBlock

      template label(): string =
        block lbl:
          var outLabel: string
          if chosenMask == 0:
            outLabel = tc.name
          else:
            var names: seq[string]
            for i in 0 ..< n:
              if (chosenMask and (1 shl i)) != 0:
                names.add(tc.guards[i])
            outLabel = tc.name & "[" & names.join(", ") & "]"
          outLabel

      template differs(what: string): Option[string] =
        cmp.trace.add(label)
        some(cmp.where(pair) & ", " & label & what)

      if satA != satB:
        # A machine can refuse an assignment only because of a later guard
        # occurrence (`G#2`) that the other machine does not have. When the
        # refusing machine accepts the shared-guard facts, another assignment of
        # that private guard is valid and gets compared in the same walk.
        let (holding, failing) =
          if satA:
            sharedFacts(tc.idsB, tc.idsA, chosenMask)
          else:
            sharedFacts(tc.idsA, tc.idsB, chosenMask)
        let shared =
          if satA:
            b.tryIsSatisfiable(holding, failing)
          else:
            a.tryIsSatisfiable(holding, failing)
        case shared
        of satPossible:
          break stepBlock
        of satTooLarge:
          return cmp.refused(cmp.where(pair) & ", " & satLimitText)
        of satImpossible:
          return differs(" is allowed by guard constraints in only one machine")
      let rankA = selectTransition(a, x, tc.triggerA, trueA)
      let rankB = selectTransition(b, y, tc.triggerB, trueB)
      if (rankA < 0) != (rankB < 0):
        return differs(" fires in only one machine")
      if rankA < 0:
        break stepBlock
      let trA = a.transitions[x][rankA]
      let trB = b.transitions[y][rankB]
      if cmp.strict and trA.internal != trB.internal:
        return differs(" is internal in only one machine")
      var clash = ""
      let effectsA =
        effectNames(a, a.stepEffects(x, trA), cmp.view.effect, cmp.strict, clash)
      if clash.len > 0:
        cmp.trace.add(label)
        return cmp.refused(cmp.where(pair) & ", " & label & ", in first machine: " & clash)
      let effectsB =
        effectNames(b, b.stepEffects(y, trB), cmp.view.effect, cmp.strict, clash)
      if clash.len > 0:
        cmp.trace.add(label)
        return cmp.refused(cmp.where(pair) & ", " & label & ", in second machine: " & clash)
      if effectsA != effectsB:
        return differs(
          " runs " & listed(effectsA, cmp.strict) & " vs " & listed(effectsB, cmp.strict)
        )
      let next = (trA.target, trB.target)
      if next notin cmp.parents and cmp.joins(next):
        let stepLabel = label
        cmp.parents[next] = (pair, stepLabel)
        let stateDiff = cmp.compareStates(a, b, next)
        if stateDiff.isSome:
          cmp.trace.add(stepLabel)
          return stateDiff
        cmp.queue.add(next)

  evalCurrent()
  for flip in grayFlips(n):
    let bit = 1 shl flip
    let idA = tc.idsA[flip]
    let idB = tc.idsB[flip]
    if (chosenMask and bit) != 0:
      chosenMask = chosenMask and not bit
      if idA >= 0:
        trueA.excl(idA)
        falseA.incl(idA)
      if idB >= 0:
        trueB.excl(idB)
        falseB.incl(idB)
    else:
      chosenMask = chosenMask or bit
      if idA >= 0:
        falseA.excl(idA)
        trueA.incl(idA)
      if idB >= 0:
        falseB.excl(idB)
        trueB.incl(idB)
    evalCurrent()
  none(string)

func compareTrigger(
    cmp: var Comparison, a, b: FsmModel, pair: StatePair, name: string, ta, tb: int
): Option[string] =
  let (x, y) = pair
  let rename = cmp.view.guard
  var tc = TriggerCase(name: name, triggerA: ta, triggerB: tb)
  for g in guardsOn(a, x, ta):
    let guardName = rename(a.guards[g])
    if guardName notin tc.guards:
      tc.guards.add(guardName)
  for g in guardsOn(b, y, tb):
    let guardName = rename(b.guards[g])
    if guardName notin tc.guards:
      tc.guards.add(guardName)
  tc.guards.sort()
  if tc.guards.len > FsmMaxComparedGuards:
    return cmp.refused(
      cmp.where(pair) & ", states " & a.states[x] & " and " & b.states[y] & " have " &
        $tc.guards.len & " distinct guards on " & name & " (limit is " &
        $FsmMaxComparedGuards & ")"
    )
  tc.idsA.setLen(tc.guards.len)
  tc.idsB.setLen(tc.guards.len)
  for i, guardName in tc.guards:
    tc.idsA[i] = cmp.mapA.getOrDefault(guardName, -1)
    tc.idsB[i] = cmp.mapB.getOrDefault(guardName, -1)
  cmp.compareOutcomes(a, b, pair, tc)

func comparePair(
    cmp: var Comparison, a, b: FsmModel, pair: StatePair
): Option[string] =
  ## Compares each trigger that the two states of `pair` accept (`compareTrigger`).
  ## `compareStates` already checked finality and accepted trigger sets.
  let (x, y) = pair
  if x in a.final:
    return none(string)

  var clash = ""
  let rename = cmp.view.trigger
  let triggersA = triggerMap(a, x, a.stateTriggers[x] + a.ambient[x], rename, clash)
  let triggersB = triggerMap(b, y, b.stateTriggers[y] + b.ambient[y], rename, clash)
  for name in sortedKeys(triggersA):
    let difference = cmp.compareTrigger(
      a, b, pair, name, triggersA.getOrDefault(name), triggersB.getOrDefault(name)
    )
    if difference.isSome:
      return difference
  none(string)

func compareStart(cmp: var Comparison, a, b: FsmModel): Option[string] =
  ## Checks guard-view injectivity, constraint satisfiability and equivalence,
  ## and initial start effects.
  var clash = ""
  cmp.mapA = projectUsedGuards(a, cmp.view.guard, clash)
  if clash.len > 0:
    return cmp.refused("at start, in first machine: " & clash)
  cmp.mapB = projectUsedGuards(b, cmp.view.guard, clash)
  if clash.len > 0:
    return cmp.refused("at start, in second machine: " & clash)
  case a.constraintOutcome
  of satImpossible:
    return cmp.refused("first machine has globally contradictory guard constraints")
  of satTooLarge:
    return cmp.refused("first machine: " & satLimitText)
  of satPossible:
    discard
  case b.constraintOutcome
  of satImpossible:
    return cmp.refused("second machine has globally contradictory guard constraints")
  of satTooLarge:
    return cmp.refused("second machine: " & satLimitText)
  of satPossible:
    discard
  if a.hasConstraints or b.hasConstraints:
    var satLimit = false
    let onlyInA = checkEntails(a, b, "first machine", "second machine", cmp.mapB, cmp.view.guard, satLimit)
    if onlyInA.isSome:
      if satLimit:
        return cmp.refused("at start, " & onlyInA.get())
      return some("at start, " & onlyInA.get())
    let onlyInB = checkEntails(b, a, "second machine", "first machine", cmp.mapA, cmp.view.guard, satLimit)
    if onlyInB.isSome:
      if satLimit:
        return cmp.refused("at start, " & onlyInB.get())
      return some("at start, " & onlyInB.get())
  let startA = effectNames(a, a.startEffectsOf(), cmp.view.effect, cmp.strict, clash)
  if clash.len > 0:
    return cmp.refused("at start, in first machine: " & clash)
  let startB = effectNames(b, b.startEffectsOf(), cmp.view.effect, cmp.strict, clash)
  if clash.len > 0:
    return cmp.refused("at start, in second machine: " & clash)
  if startA != startB:
    return some(
      "at start, initial effects differ: " & listed(startA, cmp.strict) & " vs " &
        listed(startB, cmp.strict)
    )
  none(string)

func findDifference(cmp: var Comparison, a, b: FsmModel): Option[string] =
  ## Searches reachable state pairs breadth-first with Hopcroft-Karp union-find.
  ## Checking state-level equality on enqueue ensures the first difference found
  ## has the shortest possible counterexample trace.
  result = cmp.compareStart(a, b)
  if result.isSome:
    return
  result = cmp.compareStates(a, b, cmp.startPair)
  if result.isSome:
    return
  discard cmp.joins(cmp.startPair)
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
  ## Compares two models under `view`, returning a `FsmEquivalenceResult` with
  ## the shortest counterexample trace when unequal, or `invalid = true` when
  ## inputs cannot be compared.
  validateModel(a)
  validateModel(b)
  let totalStates = a.states.len + b.states.len
  var uf = newSeq[int](totalStates)
  for i in 0 ..< totalStates:
    uf[i] = i
  var cmp = Comparison(
    view: view.completed,
    strict: strict,
    startPair: (a.initial, b.initial),
    offsetB: a.states.len,
    ufParent: uf,
  )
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
  fsm_equivalence.compare(
    fsm_erasure.toModel(a), fsm_erasure.toModel(b), view, strict
  )

func `$`*(r: FsmEquivalenceResult): string =
  ## `equivalent`, or the message of the difference.
  if r.equal: "equivalent" else: r.message

func equivalent*(a, b: FsmModel, view = FsmNameView(), strict = false): bool =
  ## True when `a` and `b` are equivalent under `view`. `compare` tells why they
  ## are not.
  ##
  ## Inputs that cannot be compared give false too: a view that maps two used guards
  ## of one machine, two triggers of one state, or two distinct non-hidden effects
  ## of one step to one name, guard constraints that contradict each other, or
  ## exceeding `FsmMaxComparedGuards`. So `not equivalent(a, b)` does not prove
  ## that the machines differ; check that `compare(a, b)` is neither `equal`
  ## nor `invalid`. Guard constraints that are not equivalent are a difference too.
  compare(a, b, view, strict).equal

func equivalent*[S1, T1, G1, E1, S2, T2, G2, E2](
    a: FsmMachine[S1, T1, G1, E1],
    b: FsmMachine[S2, T2, G2, E2],
    view = FsmNameView(),
    strict = false,
): bool =
  ## True when two typed `FsmMachine` values are behaviorally equivalent, ignoring
  ## internal state names.
  fsm_equivalence.compare(
    fsm_erasure.toModel(a), fsm_erasure.toModel(b), view, strict
  ).equal
