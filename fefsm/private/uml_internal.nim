## Internal UML guard-term and guard-label constructors used by `fefsm/fsm_uml`
## and `fefsm/fsm_declaration`. Public modules re-export `FsmGuardTerm` and
## `FsmArrowGuardLabel` without exposing internal `fefsm*` helper functions.

{.push raises: [].}

type
  FsmGuardTerm*[G] = object
    ## A positive (`G`) or negated (`!G` / `not G`) guard term.
    guard*: G
    negated*: bool

  FsmArrowGuardLabel*[T, G] = object
    triggers*: set[T]
    guards*: set[G]
    negated*: set[G]

func fefsmGuardTerm*[G: enum](g: G): FsmGuardTerm[G] {.inline.} =
  FsmGuardTerm[G](guard: g, negated: false)

func fefsmGuardTerm*[G: enum](term: FsmGuardTerm[G]): FsmGuardTerm[G] {.inline.} =
  term

func fefsmGuardLabel*[T: enum, G: enum](
    trigger: T, guards: varargs[FsmGuardTerm[G]]
): FsmArrowGuardLabel[T, G] =
  result.triggers = {trigger}
  for term in guards:
    if term.negated:
      result.negated.incl(term.guard)
    else:
      result.guards.incl(term.guard)

func fefsmGuardLabel*[T: enum, G: enum](
    triggers: set[T], guards: varargs[FsmGuardTerm[G]]
): FsmArrowGuardLabel[T, G] =
  result.triggers = triggers
  for term in guards:
    if term.negated:
      result.negated.incl(term.guard)
    else:
      result.guards.incl(term.guard)
