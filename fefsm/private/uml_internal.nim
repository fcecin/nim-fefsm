## Internal constructors of guard terms, labels, arrow sources and state marks,
## used by `fefsm/fsm_uml` and `fefsm/fsm_declaration`. `fsm_uml` re-exports
## the types and nothing else of this module.
##
## Invariants:
## * The macros emit calls of these routines as bound symbols, so a module of the
##   user sees neither their names nor this module, and `build` / `addText` /
##   `machine` require no `notation(...)` in scope.
## * `!`, `/`, `entry` and `exit` take the values of each enum. Such an operator
##   must not reach a module of the user, where it would match the enums of any
##   other library. `notation` and `useNotation` declare the ones for raw arrows
##   outside of macros.

{.push raises: [].}

type
  FsmGuardTerm*[G] = object
    ## A positive (`G`) or negated (`!G`) guard term.
    guard*: G
    negated*: bool

  FsmArrowGuardLabel*[T, G] = object
    ## A label with guards and no effects: `Trigger[Guard, !Other]`.
    triggers*: set[T]
    guards*: set[G]
    negated*: set[G]

  FsmArrowEffectLabel*[T, E] = object
    ## A label with effects and no guards: `Trigger / {Effects}`.
    triggers*: set[T]
    effects*: set[E]

  FsmArrowLabel*[T, G, E] = object
    triggers*: set[T]
    guards*: set[G]
    negated*: set[G]
    effects*: set[E]

  FsmArrowSource*[S, T, G, E] = object
    sources*: set[S]
    label*: FsmArrowLabel[T, G, E]

  FsmStateMark*[S] = object
    ## The entry or the exit of states, or of the group `groupName`.
    states*: set[S]
    groupName*: string
    exit*: bool

func fefsmGuardTerm*[G: enum](g: G): FsmGuardTerm[G] {.inline.} =
  FsmGuardTerm[G](guard: g, negated: false)

func fefsmGuardTerm*[G: enum](term: FsmGuardTerm[G]): FsmGuardTerm[G] {.inline.} =
  term

func fefsmGuardLabel*[T: enum, G: enum](
    triggers: set[T], guards: varargs[FsmGuardTerm[G]]
): FsmArrowGuardLabel[T, G] =
  result.triggers = triggers
  for term in system.items(guards):
    if term.negated:
      system.incl(result.negated, term.guard)
    else:
      system.incl(result.guards, term.guard)

func fefsmGuardLabel*[T: enum, G: enum](
    trigger: T, guards: varargs[FsmGuardTerm[G]]
): FsmArrowGuardLabel[T, G] =
  uml_internal.fefsmGuardLabel({trigger}, guards)

func `!`*[G: enum](g: G): FsmGuardTerm[G] {.inline.} =
  FsmGuardTerm[G](guard: g, negated: true)

func `/`*[T: enum, E: enum](trigger: T, effects: set[E]): FsmArrowEffectLabel[T, E] =
  FsmArrowEffectLabel[T, E](triggers: {trigger}, effects: effects)

func `/`*[T: enum, E: enum](
    triggers: set[T], effects: set[E]
): FsmArrowEffectLabel[T, E] =
  FsmArrowEffectLabel[T, E](triggers: triggers, effects: effects)

func entry*[S: enum](state: S): FsmStateMark[S] =
  FsmStateMark[S](states: {state})

func entry*[S: enum](states: set[S]): FsmStateMark[S] =
  FsmStateMark[S](states: states)

func exit*[S: enum](state: S): FsmStateMark[S] =
  FsmStateMark[S](states: {state}, exit: true)

func exit*[S: enum](states: set[S]): FsmStateMark[S] =
  FsmStateMark[S](states: states, exit: true)

func fefsmSource*[S, T, G, E](
    source: S, label: FsmArrowLabel[T, G, E]
): FsmArrowSource[S, T, G, E] =
  FsmArrowSource[S, T, G, E](sources: {source}, label: label)

func fefsmSource*[S, T, G, E](
    sources: set[S], label: FsmArrowLabel[T, G, E]
): FsmArrowSource[S, T, G, E] =
  FsmArrowSource[S, T, G, E](sources: sources, label: label)

func fefsmSource*[S, T, G, E](
    source: S, label: FsmArrowGuardLabel[T, G]
): FsmArrowSource[S, T, G, E] =
  FsmArrowSource[S, T, G, E](
    sources: {source},
    label: FsmArrowLabel[T, G, E](
      triggers: label.triggers, guards: label.guards, negated: label.negated
    ),
  )

func fefsmSource*[S, T, G, E](
    sources: set[S], label: FsmArrowGuardLabel[T, G]
): FsmArrowSource[S, T, G, E] =
  FsmArrowSource[S, T, G, E](
    sources: sources,
    label: FsmArrowLabel[T, G, E](
      triggers: label.triggers, guards: label.guards, negated: label.negated
    ),
  )

func fefsmSource*[S, T, G, E](
    source: S, label: FsmArrowEffectLabel[T, E]
): FsmArrowSource[S, T, G, E] =
  FsmArrowSource[S, T, G, E](
    sources: {source},
    label: FsmArrowLabel[T, G, E](triggers: label.triggers, effects: label.effects),
  )

func fefsmSource*[S, T, G, E](
    sources: set[S], label: FsmArrowEffectLabel[T, E]
): FsmArrowSource[S, T, G, E] =
  FsmArrowSource[S, T, G, E](
    sources: sources,
    label: FsmArrowLabel[T, G, E](triggers: label.triggers, effects: label.effects),
  )

func fefsmSource*[S, T, G, E](source: S, trigger: T): FsmArrowSource[S, T, G, E] =
  FsmArrowSource[S, T, G, E](
    sources: {source}, label: FsmArrowLabel[T, G, E](triggers: {trigger})
  )

func fefsmSource*[S, T, G, E](
    sources: set[S], trigger: T
): FsmArrowSource[S, T, G, E] =
  FsmArrowSource[S, T, G, E](
    sources: sources, label: FsmArrowLabel[T, G, E](triggers: {trigger})
  )

func fefsmSource*[S, T, G, E](
    source: S, triggers: set[T]
): FsmArrowSource[S, T, G, E] =
  FsmArrowSource[S, T, G, E](
    sources: {source}, label: FsmArrowLabel[T, G, E](triggers: triggers)
  )

func fefsmSource*[S, T, G, E](
    sources: set[S], triggers: set[T]
): FsmArrowSource[S, T, G, E] =
  FsmArrowSource[S, T, G, E](
    sources: sources, label: FsmArrowLabel[T, G, E](triggers: triggers)
  )

func fefsmAsSet*[X: enum](value: X): set[X] {.inline.} =
  {value}

func fefsmAsSet*[X: enum](values: set[X]): set[X] {.inline.} =
  values

func fefsmSetUnion*[X: enum](a, b: set[X]): set[X] {.inline.} =
  system.`+`(a, b)

func fefsmSetDiff*[X: enum](a, b: set[X]): set[X] {.inline.} =
  system.`-`(a, b)

func fefsmSetInter*[X: enum](a, b: set[X]): set[X] {.inline.} =
  system.`*`(a, b)
