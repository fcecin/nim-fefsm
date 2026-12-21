## Core machine representation and execution primitives (`step`, `start`,
## `resolve`).
##
## A `FsmMachine[S, T, G, E]` is a pure value parameterized by four enum types:
##
## * `S` — states
## * `T` — triggers (event discriminants)
## * `G` — guards (`FsmNoGuard` if unused)
## * `E` — effects (`FsmNoEffect` if unused)
##
## Transitions are evaluated in declaration order (first match wins). Each
## transition may carry positive guards (`guards`), negated guards (`negated`),
## and transition effects (`effects`). States and named `FsmGroup`s may carry
## `entry` and `exit` effects. A machine may also carry `startEffects` (on the
## initial transition into `initial`) and guard constraints (`exclusives`,
## `exhaustives`, `implications`).
##
## ### Execution order
##
## * `start(ctx, state)` sets `state = m.initial`, runs `startEffects`, then
##   `entry` effects of every group containing `initial` (outer-to-inner),
##   then `entry` effects of `initial`.
## * `step(ctx, state, event)` resolves the first matching transition:
##   * **Unhandled:** `state` stays unchanged, no effects run, and optional
##     `unhandled(ctx, state, event)` observes it.
##   * **Internal transition:** `state` stays unchanged; only transition
##     effects run (no state or group exit/entry effects).
##   * **Normal transition** (`source --> target`):
##     1. `source` exit effects
##     2. Exit effects of left groups (`source` is in the group and `target` is
##        not, inner-to-outer)
##     3. `state = target`
##     4. Transition effects
##     5. Entry effects of entered groups (`target` is in the group and `source`
##        is not, outer-to-inner)
##     6. `target` entry effects
##
## ### Context hooks
##
## `step`, `start`, and `resolve` dispatch to context hooks via `mixin`:
##
## * `holds(ctx, guard, event): bool` or `holds(ctx, guard): bool`
## * `runEffect(ctx, effect, event)` for transition effects (falls back to
##   2-arg `runEffect(ctx, effect)` when no 3-arg overload exists)
## * `runEffect(ctx, effect)` for start, state entry/exit, and group
##   entry/exit effects — these never receive an event, enforcing that entry,
##   exit, and start effects do not depend on which transition arrived
## * `unhandled(ctx, state, event)` (optional, must return `void`)

{.push raises: [].}

import std/[atomics, hashes, options]
import ./private/[constraints, hooks, idents, origins]

when not defined(gcArc) and not defined(gcOrc) and not defined(gcAtomicArc) and not defined(nimdoc):
  {.error: "fefsm requires --mm:orc or --mm:arc (Nim 2.x default memory manager)".}

export constraints.FsmMaxSatNodes

type
  FsmNoGuard* = enum
    ## Sentinel guard type for machines without guards.
    noGuard

  FsmNoEffect* = enum
    ## Sentinel effect type for machines without effects.
    noEffect

  FsmTransition*[S, T, G, E] = object
    ## A single transition rule out of `source`.
    source*: S
    triggers*: set[T]
    guards*: set[G] ## Guards that must hold.
    negated*: set[G] ## Guards that must not hold (`!G`).
    target*: S
    effects*: set[E] ## Effects executed when this transition fires.
    internal*: bool
      ## Internal transitions (`From -- Trigger / {Effects}`) run only their
      ## transition effects without exiting or entering the state or its
      ## groups. `target` always equals `source`.

  FsmCodeOrigin* = object
    ## Source location of a transition declaration. Two origins are equal when
    ## `file` and `line` are, and `$` shows these two. `path` and `column` add
    ## detail for tools.
    file*: string ## Name of the file without its directory.
    line*: int
    path*: string
      ## Full path of the file, or `""` if unknown. `-d:release` and `-d:danger`
      ## builds leave it empty, so that no directory of the builder gets into the
      ## binary. `-d:fefsmFullPaths` keeps it there too.
    column*: int ## 1-based column as the compiler reports it, or `0` if unknown.

  FsmGroup*[S, E] = object
    ## A named set of states with boundary-crossing entry/exit effects.
    ## Entry effects run when transitioning from outside `states` into `states`
    ## (or on `start` if `initial in states`); exit effects run when leaving
    ## `states` for a state outside `states`. Transitions between two states
    ## inside `states` do not trigger group exit or entry.
    name*: string
    states*: set[S]
    entries*: set[E]
    exits*: set[E]

  FsmMachine*[S, T, G, E] = object
    ## Pure value holding a state machine's structure, groups, and constraints.
    initial*: S
    startEffects*: set[E]
    final*: set[S]
    ambient*: set[T]
      ## External triggers accepted in every non-final state (unless overridden
      ## by `setAmbient`). Unless a state explicitly includes a trigger in its
      ## local `triggers(state)` via `setTriggers`, an ambient trigger cannot be
      ## emitted by an async activity and does not count as progress out of a trap.
    groups: seq[FsmGroup[S, E]]
    exclusives*: seq[set[G]] ## At most one guard in each set can hold at once.
    exhaustives*: seq[set[G]] ## At least one guard in each set must hold.
    implications*: seq[(G, G)] ## `(a, b)` means `a` implies `b`.
    rows: array[S, seq[FsmTransition[S, T, G, E]]]
    origins: array[S, seq[FsmCodeOrigin]]
    declaredTriggers: array[S, set[T]]
    declared: set[S]
    triggered: array[S, set[T]]
    stateAmbient: array[S, set[T]]
    ambientDeclared: set[S]
    entries: array[S, set[E]]
    exits: array[S, set[E]]

  FsmSharedBox[S, T, G, E] = object
    refs: Atomic[int]
    data: FsmMachine[S, T, G, E]

  FsmSharedMachine*[S, T, G, E] = object
    ## Immutable, atomically reference-counted shared handle to a `FsmMachine`.
    ## Safe to copy across drivers and threads without copying transition tables.
    box: ptr FsmSharedBox[S, T, G, E]

  FsmFiredTransition*[S, T, G, E] = object
    ## Outcome of `step` or `resolve`.
    transition*: FsmTransition[S, T, G, E]
    trigger*: T
    rank*: int
      ## Index of the fired transition within `source`'s transition list,
      ## or `-1` when the event was unhandled.

  FsmStateEffects*[S, E] = object
    ## State or group entry/exit effects (`S.entry / {E}` or `group.exit / {E}`).
    states*: set[S]
    groupName*: string ## Non-empty when targeting a declared `FsmGroup`.
    exit*: bool
    effects*: set[E]

const
  FsmMaxCascadeSteps* = 512
    ## Maximum number of counted steps in a single cascade (shared by
    ## `fefsm/fsm_composition` and `fefsm/fsm_driver`'s default scheduler limit).
    ## A step counts if it fires a transition or evaluates a guard.
    ## Large enough for deep cascades, and small enough that a cascade that
    ## never ends is found fast. `compose` explores a cascade with a stack on
    ## the heap, so the bound does not depend on the call depth of the Nim VM.

  FsmMaxCandidateGuards* = 16
    ## Maximum distinct guards across transitions of a single `(state, trigger)` pair
    ## (2^16 = 65,536 truth assignments). Exceeding this limit stops `verify`,
    ## `equivalent`, and `compose` guard enumeration.

const
  fefsmCheckConstraints {.booldefine.} = false
    ## `-d:fefsmCheckConstraints` keeps the check of the guard constraints in
    ## `-d:release` and `-d:danger` builds.

  checksConstraints =
    fefsmCheckConstraints or
    not (defined(release) or defined(danger) or defined(fefsmNoConstraintCheck))
    ## Whether `resolve` compares the guard results with the guard constraints.

func `==`*(a, b: FsmCodeOrigin): bool =
  ## True when both origins name the same line of a file of the same name.
  a.file == b.file and a.line == b.line

func hash*(origin: FsmCodeOrigin): Hash =
  ## Hashes the file name and the line, the two fields that `==` compares, so
  ## equal origins are one key of a `HashSet` or a `Table`.
  !$(hashes.hash(origin.file) !& hashes.hash(origin.line))

func `$`*(origin: FsmCodeOrigin): string =
  ## Formats the file name and the line: `(file: "door.nim", line: 12)`.
  result = "(file: "
  result.addQuoted(origin.file)
  result &= ", line: " & $origin.line & ")"

# The reference count of a shared machine. The machine does not change after
# `newFsmSharedMachine`, so the count is the only memory that threads write.

func initSharedRef(p: ptr Atomic[int]) {.inline.} =
  ## Relaxed: no other thread can see the box yet.
  {.cast(noSideEffect).}:
    p[].store(1, moRelaxed)

func incSharedRef(p: ptr Atomic[int]) {.inline.} =
  ## Relaxed: the caller holds a reference, so the box cannot go away, and
  ## nothing else depends on the order of this write.
  {.cast(noSideEffect).}:
    discard p[].fetchAdd(1, moRelaxed)

func decSharedRef(p: ptr Atomic[int]): int {.inline.} =
  ## The count before the decrement. Acquire and release: the thread that drops
  ## the last reference frees the box, and it must come after each use of the
  ## box in the other threads.
  {.cast(noSideEffect).}:
    p[].fetchSub(1, moAcquireRelease)

func `=destroy`*[S, T, G, E](x: FsmSharedMachine[S, T, G, E]) =
  when nimvm:
    discard
  else:
    if x.box != nil:
      if decSharedRef(addr x.box.refs) == 1:
        {.cast(noSideEffect).}:
          `=destroy`(x.box[].data)
          deallocShared(x.box)

func `=dup`*[S, T, G, E](
    src: FsmSharedMachine[S, T, G, E]
): FsmSharedMachine[S, T, G, E] =
  when nimvm:
    discard
  else:
    if src.box != nil:
      incSharedRef(addr src.box.refs)
    result.box = src.box

func `=copy`*[S, T, G, E](
    dest: var FsmSharedMachine[S, T, G, E], src: FsmSharedMachine[S, T, G, E]
) =
  when nimvm:
    discard
  else:
    if dest.box == src.box:
      return
    `=destroy`(dest)
    wasMoved(dest)
    if src.box != nil:
      incSharedRef(addr src.box.refs)
    dest.box = src.box

func isNil*[S, T, G, E](s: FsmSharedMachine[S, T, G, E]): bool {.inline.} =
  ## True when `s` is an uninitialized (default-valued) shared handle.
  s.box == nil

func newFsmSharedMachine*[S, T, G, E](
    m: FsmMachine[S, T, G, E]
): FsmSharedMachine[S, T, G, E] =
  ## Wraps `m` in an immutable, thread-safe shared handle for zero-copy driver creation.
  when nimvm:
    raiseAssert "FsmSharedMachine is a runtime shared handle; use FsmMachine at compile time"
  else:
    {.cast(noSideEffect).}:
      let box = cast[ptr FsmSharedBox[S, T, G, E]](
        allocShared0(sizeof(FsmSharedBox[S, T, G, E]))
      )
      initSharedRef(addr box.refs)
      box.data = m
      result = FsmSharedMachine[S, T, G, E](box: box)

func machineOf*[S, T, G, E](
    s: FsmSharedMachine[S, T, G, E]
): lent FsmMachine[S, T, G, E] {.inline.} =
  ## Read-only view of the underlying `FsmMachine`.
  if s.box == nil:
    raiseAssert "cannot read machineOf from an uninitialized FsmSharedMachine"
  s.box[].data

func groups*[S, T, G, E](
    m: FsmMachine[S, T, G, E]
): lent seq[FsmGroup[S, E]] {.inline.} =
  ## Declared groups of `m` in parent-before-child containment order.
  m.groups

func init*[S, T, G, E](
    M: type FsmMachine[S, T, G, E],
    initial: S,
    final: set[S] = {},
    ambient: set[T] = {},
    startEffects: set[E] = {},
): M =
  ## Creates an empty machine with the given initial state, final states,
  ## ambient triggers, and start effects.
  when E is FsmNoEffect:
    if startEffects != {}:
      raiseAssert "start effects cannot be non-empty when machine uses FsmNoEffect"
  M(initial: initial, final: final, ambient: ambient, startEffects: startEffects)

func groupIndex*[S, T, G, E](m: FsmMachine[S, T, G, E], name: string): int =
  ## Index of the group named `name` (Nim identifier matching: first character
  ## case-sensitive, remaining characters style-insensitive), or `-1`.
  for i, group in m.groups:
    if nimIdentEq(group.name, name):
      return i
  -1

func addGroup*[S, T, G, E](
    m: var FsmMachine[S, T, G, E],
    name: string,
    states: set[S],
    entries: set[E] = {},
    exits: set[E] = {},
) =
  ## Declares a named group spanning `states`.
  ## Groups must form a laminar containment forest (pairwise disjoint or
  ## strictly nested). Parent groups are automatically placed before their
  ## nested children so entry is always outside-in and exit is always inside-out.
  ##
  ## A group cannot have the name of a value of `S`, so `Name.entry` means one
  ## thing: the entry effects of a state or the ones of a group.
  if name.len == 0:
    raiseAssert "a group must have a non-empty name"
  if states == {}:
    raiseAssert "group `" & name & "` must contain at least one state"
  when E is FsmNoEffect:
    if entries != {} or exits != {}:
      raiseAssert "group `" & name & "` has effects, but machine uses FsmNoEffect"
  if m.groupIndex(name) >= 0:
    raiseAssert "machine already has a group named `" & name & "`"
  for state in S:
    if nimIdentEq($state, name):
      raiseAssert "group `" & name & "` collides with state `" & $state & "`"
  var insertAt = m.groups.len
  for i, existing in m.groups:
    let overlap = existing.states * states
    if overlap != {}:
      if existing.states == states:
        raiseAssert "group `" & name & "` has the same state set as group `" &
          existing.name & "`"
      if not (states < existing.states) and not (existing.states < states):
        raiseAssert "group `" & name & "` partially overlaps group `" &
          existing.name & "`; groups must be disjoint or strictly nested"
      if existing.states < states and i < insertAt:
        insertAt = i
  system.insert(
    m.groups,
    FsmGroup[S, E](name: name, states: states, entries: entries, exits: exits),
    insertAt,
  )

func addExclusive*[S, T, G, E](m: var FsmMachine[S, T, G, E], guards: set[G]) =
  ## Declares that at most one guard in `guards` can hold simultaneously.
  when G is FsmNoGuard:
    raiseAssert "cannot add guard constraints to a machine with FsmNoGuard"
  if guards.card < 2:
    raiseAssert "`exclusive` requires at least two guards"
  m.exclusives.add(guards)

func addExhaustive*[S, T, G, E](m: var FsmMachine[S, T, G, E], guards: set[G]) =
  ## Declares that at least one guard in `guards` must hold at all times.
  when G is FsmNoGuard:
    raiseAssert "cannot add guard constraints to a machine with FsmNoGuard"
  if guards.card < 1:
    raiseAssert "`exhaustive` requires at least one guard"
  m.exhaustives.add(guards)

func addOneOf*[S, T, G, E](m: var FsmMachine[S, T, G, E], guards: set[G]) =
  ## Declares that exactly one guard in `guards` holds at all times
  ## (both mutually exclusive and exhaustive).
  when G is FsmNoGuard:
    raiseAssert "cannot add guard constraints to a machine with FsmNoGuard"
  if guards.card < 2:
    raiseAssert "`oneOf` requires at least two guards"
  m.exclusives.add(guards)
  m.exhaustives.add(guards)

func addImplies*[S, T, G, E](m: var FsmMachine[S, T, G, E], antecedent, consequent: G) =
  ## Declares that whenever `antecedent` holds, `consequent` must also hold.
  when G is FsmNoGuard:
    raiseAssert "cannot add guard constraints to a machine with FsmNoGuard"
  if antecedent == consequent:
    raiseAssert "`implies` requires two distinct guards"
  m.implications.add((antecedent, consequent))

func hasConstraints*[S, T, G, E](m: FsmMachine[S, T, G, E]): bool {.inline.} =
  ## True if the machine declares any guard constraints.
  m.exclusives.len > 0 or m.exhaustives.len > 0 or m.implications.len > 0

func isValidFacts*[S, T, G, E](
    m: FsmMachine[S, T, G, E], candidate: set[G], facts: set[G]
): bool =
  ## True when `facts` (a subset of `candidate`) can be extended to a full
  ## truth assignment satisfying all guard constraints of `m`.
  when G is FsmNoGuard:
    true
  else:
    solveGuardConstraints(
      m.exclusives, m.exhaustives, m.implications, facts, candidate - facts
    )

func addAt*[S, T, G, E](
    m: var FsmMachine[S, T, G, E],
    arrows: openArray[FsmTransition[S, T, G, E]],
    origin: FsmCodeOrigin,
) =
  ## Appends `arrows` to their respective source states with explicit `origin`.
  for arrow in arrows:
    when G is FsmNoGuard:
      if arrow.guards != {} or arrow.negated != {}:
        raiseAssert "transition out of " & $arrow.source &
          " has a guard, but machine uses FsmNoGuard"
    when E is FsmNoEffect:
      if arrow.effects != {}:
        raiseAssert "transition out of " & $arrow.source &
          " has an effect, but machine uses FsmNoEffect"
    if arrow.internal and arrow.target != arrow.source:
      raiseAssert "internal transition out of " & $arrow.source & " has target " &
        $arrow.target & "; internal transitions must keep their source state"
    m.rows[arrow.source].add(arrow)
    m.origins[arrow.source].add(origin)
    m.triggered[arrow.source] = m.triggered[arrow.source] + arrow.triggers

template add*[S, T, G, E](
    m: var FsmMachine[S, T, G, E], arrows: seq[FsmTransition[S, T, G, E]]
) =
  ## Appends transitions, recording the call site as their `FsmCodeOrigin`.
  fsm_core.addAt(m, arrows, callSite(FsmCodeOrigin))

template add*[S, T, G, E](
    m: var FsmMachine[S, T, G, E], arrow: FsmTransition[S, T, G, E]
) =
  ## Appends a single transition, recording the call site as its `FsmCodeOrigin`.
  fsm_core.addAt(m, [arrow], callSite(FsmCodeOrigin))

func add*[S, T, G, E](m: var FsmMachine[S, T, G, E], effects: FsmStateEffects[S, E]) =
  ## Attaches state or group entry/exit effects.
  when E is FsmNoEffect:
    if effects.effects != {}:
      raiseAssert "state/group effects cannot be non-empty when machine uses FsmNoEffect"
  if effects.groupName.len > 0:
    let idx = m.groupIndex(effects.groupName)
    if idx < 0:
      raiseAssert "unknown group `" & effects.groupName & "`"
    if effects.exit:
      m.groups[idx].exits = m.groups[idx].exits + effects.effects
    else:
      m.groups[idx].entries = m.groups[idx].entries + effects.effects
  else:
    for state in effects.states:
      if effects.exit:
        m.exits[state] = m.exits[state] + effects.effects
      else:
        m.entries[state] = m.entries[state] + effects.effects

func setTriggers*[S, T, G, E](
    m: var FsmMachine[S, T, G, E], states: set[S], triggers: set[T]
) =
  ## Declares the local (progress-making, activity-emittable) triggers for each
  ## state in `states`.
  for state in states:
    m.declaredTriggers[state] = triggers
  m.declared = m.declared + states

func setTriggers*[S, T, G, E](
    m: var FsmMachine[S, T, G, E], state: S, triggers: set[T]
) =
  ## Declares the local triggers for `state`.
  fsm_core.setTriggers(m, {state}, triggers)

func setAmbient*[S, T, G, E](
    m: var FsmMachine[S, T, G, E], states: set[S], triggers: set[T]
) =
  ## Overrides the ambient triggers for each state in `states`.
  for state in states:
    m.stateAmbient[state] = triggers
  m.ambientDeclared = m.ambientDeclared + states

func setAmbient*[S, T, G, E](
    m: var FsmMachine[S, T, G, E], state: S, triggers: set[T]
) =
  ## Overrides the ambient triggers for `state`.
  fsm_core.setAmbient(m, {state}, triggers)

func ambientOf*[S, T, G, E](m: FsmMachine[S, T, G, E], state: S): set[T] {.inline.} =
  ## Ambient triggers accepted in `state` (always empty for final states).
  if state in m.final:
    {}
  elif state in m.ambientDeclared:
    m.stateAmbient[state]
  else:
    m.ambient

func transitions*[S, T, G, E](
    m: FsmMachine[S, T, G, E], source: S
): lent seq[FsmTransition[S, T, G, E]] =
  ## Transitions out of `source` in priority order.
  m.rows[source]

iterator transitions*[S, T, G, E](
    m: FsmMachine[S, T, G, E]
): FsmTransition[S, T, G, E] =
  ## Yields every transition in `m`, one source state after the other in enum order.
  for source in S:
    for arrow in m.rows[source]:
      yield arrow

func origin*[S, T, G, E](
    m: FsmMachine[S, T, G, E], source: S, rank: int
): FsmCodeOrigin =
  ## Source location of transition `rank` out of `source`.
  m.origins[source][rank]

func isFinal*[S, T, G, E](m: FsmMachine[S, T, G, E], state: S): bool {.inline.} =
  ## True when `state` is a final state.
  state in m.final

func isDeclared*[S, T, G, E](m: FsmMachine[S, T, G, E], state: S): bool =
  ## True when `setTriggers` explicitly declared triggers for `state`.
  state in m.declared

func isAmbientDeclared*[S, T, G, E](m: FsmMachine[S, T, G, E], state: S): bool =
  ## True when `setAmbient` explicitly overrode ambient triggers for `state`.
  state in m.ambientDeclared

func declaredAmbient*[S, T, G, E](m: FsmMachine[S, T, G, E], state: S): set[T] =
  ## The triggers that `setAmbient` gave to `state`, or `{}` without such an
  ## override. Unlike `ambientOf`, this includes an override on a final state,
  ## which accepts no event: `verify` reports it as `FinalTriggers`.
  if state in m.ambientDeclared:
    m.stateAmbient[state]
  else:
    {}

func triggers*[S, T, G, E](m: FsmMachine[S, T, G, E], state: S): set[T] {.inline.} =
  ## Local triggers of `state` (progress-making and activity-emittable).
  ## Uses `setTriggers` when explicitly declared (allowing a state like `Idle`
  ## to treat an otherwise-ambient trigger as local); otherwise defaults to all
  ## transition triggers of `state` excluding `ambientOf(state)`.
  if state in m.declared:
    m.declaredTriggers[state]
  else:
    m.triggered[state] - m.ambientOf(state)

func accepts*[S, T, G, E](m: FsmMachine[S, T, G, E], state: S): set[T] {.inline.} =
  ## All triggers accepted in `state` (`triggers(state) + ambientOf(state)`).
  m.triggers(state) + m.ambientOf(state)

func entryEffects*[S, T, G, E](m: FsmMachine[S, T, G, E], state: S): set[E] =
  ## State-level entry effects of `state` (excluding group effects).
  m.entries[state]

func exitEffects*[S, T, G, E](m: FsmMachine[S, T, G, E], state: S): set[E] =
  ## State-level exit effects of `state` (excluding group effects).
  m.exits[state]

func lifecycleEffects*[S, T, G, E](m: FsmMachine[S, T, G, E]): set[E] =
  ## All effects used on start, state entry/exit, or group entry/exit.
  ## These effects execute without an event and therefore cannot inspect event
  ## payloads.
  result = m.startEffects
  for state in S:
    result = result + m.entries[state] + m.exits[state]
  for group in m.groups:
    result = result + group.entries + group.exits

func states*[S, T, G, E](m: FsmMachine[S, T, G, E]): set[S] =
  ## All states referenced by `m` (initial, final, declared triggers/ambient,
  ## groups, transitions, and state effects). Unused values of enum `S` are
  ## excluded.
  result = {m.initial} + m.final + m.declared + m.ambientDeclared
  for group in m.groups:
    result = result + group.states
  for state in S:
    if m.rows[state].len > 0 or m.entries[state] != {} or m.exits[state] != {}:
      result.incl(state)
    for arrow in m.rows[state]:
      result.incl(arrow.target)

func guardsOf*[S, T, G, E](
    m: FsmMachine[S, T, G, E], source: S, trigger: T
): set[G] =
  ## All guards (positive or negated) referenced by transitions of `trigger`
  ## out of `source`.
  for arrow in m.rows[source]:
    if trigger in arrow.triggers:
      result = result + arrow.guards + arrow.negated

func matches*[S, T, G, E](
    arrow: FsmTransition[S, T, G, E], facts: set[G]
): bool {.inline.} =
  ## True when `facts` satisfies both positive and negated guards of `arrow`.
  arrow.guards <= facts and (arrow.negated * facts == {})

func select*[S, T, G, E](
    m: FsmMachine[S, T, G, E], source: S, trigger: T, facts: set[G] = {}
): int =
  ## Rank of the first transition out of `source` matching `trigger` and
  ## `facts`, or `-1`.
  for rank, arrow in m.rows[source]:
    if trigger in arrow.triggers and arrow.matches(facts):
      return rank
  -1

func transition*[S, T, G, E](
    m: FsmMachine[S, T, G, E], source: S, trigger: T, facts: set[G] = {}
): Option[FsmTransition[S, T, G, E]] =
  ## First transition out of `source` matching `trigger` and `facts`, if any.
  ## Import `std/options` to read the result.
  let rank = m.select(source, trigger, facts)
  if rank < 0:
    return options.none(FsmTransition[S, T, G, E])
  options.some(m.rows[source][rank])

func handled*[S, T, G, E](fired: FsmFiredTransition[S, T, G, E]): bool {.inline.} =
  ## True when a transition fired (`rank >= 0`).
  fired.rank >= 0

func source*[S, T, G, E](fired: FsmFiredTransition[S, T, G, E]): S {.inline.} =
  ## State before the step.
  fired.transition.source

func target*[S, T, G, E](fired: FsmFiredTransition[S, T, G, E]): S {.inline.} =
  ## State after the step.
  fired.transition.target

template evalGuard(ctx, guard, event: typed): bool =
  mixin holds
  when compiles(holds(ctx, guard, event)):
    holds(ctx, guard, event)
  elif compiles(holds(ctx, guard)):
    holds(ctx, guard)
  elif not declared(holds):
    {.
      error:
        "missing `holds(ctx, guard)` hook; bind the machine with `implement` or define `proc holds(ctx, guard): bool`"
    .}
  elif compiles((proc(c: var typeof(ctx), g: typeof(guard), ev: typeof(event)): bool = holds(c, g, ev))) or
      compiles((proc(c: var typeof(ctx), g: typeof(guard)): bool = holds(c, g))):
    {.
      error:
        "`holds` cannot take a `var` context because `step`/`resolve` passes an immutable context to guards"
    .}
  else:
    holds(ctx, guard, event)

template execTransitionEffect(ctx, effect, event: typed) =
  mixin runEffect, fefsmEventType
  when declared(fefsmEventType) and compiles(fefsmEventType(typeof(ctx), typeof(effect))):
    when typeof(event) isnot fefsmEventType(typeof(ctx), typeof(effect)):
      refuseWrongEvent(
        fefsmEventType,
        typeof(ctx),
        typeof(effect),
        fefsmEventType(typeof(ctx), typeof(effect)),
        typeof(event),
      )
  when compiles(runEffect(ctx, effect, event)):
    runEffect(ctx, effect, event)
  elif compiles(runEffect(ctx, effect)):
    runEffect(ctx, effect)
  elif not declared(runEffect):
    {.
      error:
        "missing `runEffect(ctx, effect)` hook; bind the machine with `implement` or define `proc runEffect(ctx, effect)`"
    .}
  elif compiles((proc(c: var typeof(ctx), e: typeof(effect), ev: typeof(event)) = runEffect(c, e, ev))) or
      compiles((proc(c: var typeof(ctx), e: typeof(effect)) = runEffect(c, e))):
    {.
      error:
        "step requires a mutable `var` context variable because `runEffect` takes `var`"
    .}
  else:
    runEffect(ctx, effect, event)

template execLifecycleEffect(ctx, effect: typed; hasThreeArg: static bool) =
  mixin runEffect
  when compiles(runEffect(ctx, effect)):
    runEffect(ctx, effect)
  elif not declared(runEffect):
    {.
      error:
        "missing `runEffect(ctx, effect)` hook for start/state/group effects; bind the machine with `implement` or define `proc runEffect(ctx, effect)`"
    .}
  elif compiles((proc(c: var typeof(ctx), e: typeof(effect)) = runEffect(c, e))):
    {.
      error:
        "start/step requires a mutable `var` context variable because 2-argument `runEffect` takes `var`"
    .}
  elif compiles(
    (proc(c: typeof(ctx), e: typeof(effect)) {.raises: [Exception].} = runEffect(c, e))
  ) or compiles(
    (proc(c: var typeof(ctx), e: typeof(effect)) {.raises: [Exception].} = runEffect(c, e))
  ):
    runEffect(ctx, effect)
  elif hasThreeArg:
    raiseAssert "start, state, and group effects require a 2-argument proc `runEffect(ctx, effect)`"
  else:
    refuseMissingLifecycleEffect(runEffect, ctx, effect)
    raiseAssert "start, state, and group effects require a 2-argument proc `runEffect(ctx, effect)`"

template checkConstraintsAtRuntime[S, T, G, E](
    m: FsmMachine[S, T, G, E], source: S, trigger: T, asked, facts: set[G]
) =
  when G isnot FsmNoGuard and checksConstraints:
    if fsm_core.hasConstraints(m) and not fsm_core.isValidFacts(m, asked, facts):
      raiseAssert "guard constraint violated in state " & $source & " on trigger " &
        $trigger & ": evaluated guards " & system.`$`(asked) & " with holding facts " &
        system.`$`(facts)

proc resolve*[S, T, G, E, C, Ev](
    m: FsmMachine[S, T, G, E], ctx: C, source: S, event: Ev, accepted: set[T]
): FsmFiredTransition[S, T, G, E] {.inline.} =
  ## Finds the first transition out of `source` that `event` would fire without
  ## mutating state or running effects. Each needed guard is evaluated at most
  ## once via `holds`. Final states never fire transitions. In debug builds,
  ## verifies that observed guard results do not violate declared guard
  ## constraints (disable with `-d:fefsmNoConstraintCheck`). `-d:release` and
  ## `-d:danger` builds have the check only with `-d:fefsmCheckConstraints`.
  let trigger: T = when Ev is T: event else: event.trigger
  if source notin m.final and trigger in accepted:
    var asked, facts: set[G]
    for rank, arrow in m.rows[source]:
      if trigger notin arrow.triggers:
        continue
      when G isnot FsmNoGuard:
        if (arrow.guards * arrow.negated) != {}:
          continue
        let needed = arrow.guards + arrow.negated
        if needed != {}:
          var fires = true
          for guard in needed:
            if guard notin asked:
              asked.incl(guard)
              if evalGuard(ctx, guard, event):
                facts.incl(guard)
            let wantHold = guard in arrow.guards
            let wantNotHold = guard in arrow.negated
            if (wantHold and guard notin facts) or (wantNotHold and guard in facts):
              fires = false
              break
          if not fires:
            continue
      checkConstraintsAtRuntime(m, source, trigger, asked, facts)
      return
        FsmFiredTransition[S, T, G, E](transition: arrow, trigger: trigger, rank: rank)
    checkConstraintsAtRuntime(m, source, trigger, asked, facts)
  FsmFiredTransition[S, T, G, E](
    transition: FsmTransition[S, T, G, E](
      source: source, triggers: {trigger}, target: source, internal: true
    ),
    trigger: trigger,
    rank: -1,
  )

proc resolve*[S, T, G, E, C, Ev](
    m: FsmMachine[S, T, G, E], ctx: C, source: S, event: Ev
): FsmFiredTransition[S, T, G, E] {.inline.} =
  ## Finds the transition `event` would fire out of `source` using `m.accepts(source)`.
  fsm_core.resolve(m, ctx, source, event, m.accepts(source))

template seeUnhandled(ctx, state, event: typed) =
  refuseUnhandledResult(ctx, state, event)
  refuseUnfitUnhandled(ctx, state, event)
  callUnhandled(ctx, state, event)

template stepImpl(m, ctx, state, event, accepted: typed): untyped =
  let source = state
  let fired = fsm_core.resolve(m, ctx, source, event, accepted)
  if not fsm_core.handled(fired):
    seeUnhandled(ctx, source, event)
    return fired
  if fired.transition.internal:
    when E isnot FsmNoEffect:
      for effect in fired.transition.effects:
        execTransitionEffect(ctx, effect, event)
    return fired
  let target = fsm_core.target(fired)
  when E isnot FsmNoEffect:
    mixin runEffect
    const hasStepThreeArg =
      compiles(runEffect(ctx, default(E), event)) or
      compiles(
        (
          proc(c: typeof(ctx), e: E, ev: typeof(event)) {.raises: [Exception].} =
            runEffect(c, e, ev)
        )
      ) or compiles(
        (
          proc(c: var typeof(ctx), e: E, ev: typeof(event)) {.raises: [Exception].} =
            runEffect(c, e, ev)
        )
      )
    for effect in m.exits[source]:
      execLifecycleEffect(ctx, effect, hasStepThreeArg)
    for i in countdown(m.groups.high, 0):
      if source in m.groups[i].states and target notin m.groups[i].states:
        for effect in m.groups[i].exits:
          execLifecycleEffect(ctx, effect, hasStepThreeArg)
  state = target
  when E isnot FsmNoEffect:
    for effect in fired.transition.effects:
      execTransitionEffect(ctx, effect, event)
    for i in 0 .. m.groups.high:
      if source notin m.groups[i].states and target in m.groups[i].states:
        for effect in m.groups[i].entries:
          execLifecycleEffect(ctx, effect, hasStepThreeArg)
    for effect in m.entries[target]:
      execLifecycleEffect(ctx, effect, hasStepThreeArg)
  fired

proc step*[S, T, G, E, C, Ev](
    m: FsmMachine[S, T, G, E], ctx: C, state: var S, event: Ev, accepted: set[T]
): FsmFiredTransition[S, T, G, E] {.inline.} =
  ## Advances `state` for `event` using `accepted` as the allowed trigger set.
  ## Executes exit effects (state, then left groups), updates `state`, then
  ## executes transition effects and entry effects (entered groups, then state).
  ## Internal transitions run only their transition effects. Unhandled events
  ## leave `state` unchanged and invoke the optional `unhandled` observer.
  ## Hooks invoked during `step` must not call `step` re-entrantly on the same
  ## `state` variable; queue follow-up events or use `FsmDriver.post` instead.
  stepImpl(m, ctx, state, event, accepted)

proc step*[S, T, G, E, C, Ev](
    m: FsmMachine[S, T, G, E], ctx: var C, state: var S, event: Ev, accepted: set[T]
): FsmFiredTransition[S, T, G, E] {.inline.} =
  ## Value-context overload of `step` allowing `var` hooks on stack-allocated objects.
  stepImpl(m, ctx, state, event, accepted)

proc step*[S, T, G, E, C, Ev](
    m: FsmMachine[S, T, G, E], ctx: C, state: var S, event: Ev
): FsmFiredTransition[S, T, G, E] {.inline.} =
  ## Advances `state` for `event` using `m.accepts(state)`.
  fsm_core.step(m, ctx, state, event, m.accepts(state))

proc step*[S, T, G, E, C, Ev](
    m: FsmMachine[S, T, G, E], ctx: var C, state: var S, event: Ev
): FsmFiredTransition[S, T, G, E] {.inline.} =
  ## Value-context overload of `step` using `m.accepts(state)`.
  fsm_core.step(m, ctx, state, event, m.accepts(state))

template startImpl(m, ctx, state: typed) =
  state = m.initial
  when E isnot FsmNoEffect:
    mixin runEffect
    const hasStartThreeArg =
      compiles((proc(c: typeof(ctx), e: E, ev: T) {.raises: [Exception].} = runEffect(c, e, ev))) or
      compiles((proc(c: var typeof(ctx), e: E, ev: T) {.raises: [Exception].} = runEffect(c, e, ev)))
    for effect in m.startEffects:
      execLifecycleEffect(ctx, effect, hasStartThreeArg)
    for i in 0 .. m.groups.high:
      if m.initial in m.groups[i].states:
        for effect in m.groups[i].entries:
          execLifecycleEffect(ctx, effect, hasStartThreeArg)
    for effect in m.entries[m.initial]:
      execLifecycleEffect(ctx, effect, hasStartThreeArg)

proc start*[S, T, G, E, C](
    m: FsmMachine[S, T, G, E], ctx: C, state: var S
) {.inline.} =
  ## Takes the initial transition into `m.initial`: sets `state = m.initial`,
  ## runs `startEffects`, then entry effects of groups containing `m.initial`,
  ## then entry effects of `m.initial`. Does not pass any event to effects.
  startImpl(m, ctx, state)

proc start*[S, T, G, E, C](
    m: FsmMachine[S, T, G, E], ctx: var C, state: var S
) {.inline.} =
  ## Value-context overload of `start` allowing `var` hooks on stack-allocated objects.
  startImpl(m, ctx, state)
