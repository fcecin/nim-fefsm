## Internal constructors of guard terms, labels and state marks, used by
## `fefsm/fsm_uml` and `fefsm/fsm_declaration`. `fsm_uml` re-exports the types and
## nothing else of this module.
##
## Invariants:
## * The macros emit calls of these routines as bound symbols, so a module of the
##   user sees neither their names nor this module.
## * `!`, `/`, `entry` and `exit` take the values of each enum. Such an operator
##   must not reach a module of the user, where it would match the enums of any
##   other library. `notation` and `useNotation` declare the ones for the types of
##   one machine.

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
  for term in guards:
    if term.negated:
      result.negated.incl(term.guard)
    else:
      result.guards.incl(term.guard)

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
