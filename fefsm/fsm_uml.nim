## UML arrow notation for transitions, groups, guard constraints, and
## machine builders (`notation`, `useNotation`, `build`, `addText`).
##
## Arrow syntax:
##
## * `From -- Trigger[Guard, !Other] / {Effects} --> To` — normal transition
## * `From -- Trigger[Guard] / {Effects}` — internal transition (no state/group exit or entry)
## * `initial S / {Effects}` — start transition with start effects
## * `group name = {A, B}` — named group spanning a set of states
## * `S.entry / {Effects}`, `S.exit / {Effects}` — state entry/exit effects
## * `name.entry / {Effects}`, `name.exit / {Effects}` — group boundary effects
## * `exclusive {A, B}`, `exhaustive {A, B}`, `oneOf {A, B}`, `implies A, B` — guard constraints
## * `triggers S, {T, U}`, `ambient S, {T}` — per-state trigger contracts
##
## `machine`, `build`, and `addText` read this syntax without calling `notation`.
## Raw arrows written directly outside of them need operators for their enums:
## `notation` declares them beside the types of a machine, and `useNotation` in
## a module that imports these types.

{.push raises: [].}

import std/[macros, strutils]
import ./fsm_core
import ./private/[nodes, origins, parts, subsets, uml_internal]

export uml_internal.FsmGuardTerm, uml_internal.FsmArrowGuardLabel,
  uml_internal.FsmArrowEffectLabel, uml_internal.FsmArrowLabel,
  uml_internal.FsmArrowSource, uml_internal.FsmStateMark

type
  FsmStartArrow*[S, E] = object
    target*: S
    effects*: set[E]

func `/`*[T, G, E](label: FsmArrowGuardLabel[T, G], effects: set[E]): FsmArrowLabel[T, G, E] =
  FsmArrowLabel[T, G, E](
    triggers: label.triggers,
    guards: label.guards,
    negated: label.negated,
    effects: effects,
  )

func `/`*[T, G, E: enum](label: FsmArrowGuardLabel[T, G], effect: E): FsmArrowLabel[T, G, E] =
  FsmArrowLabel[T, G, E](
    triggers: label.triggers,
    guards: label.guards,
    negated: label.negated,
    effects: {effect},
  )

func groupEntry*[S: enum](name: string): FsmStateMark[S] =
  ## Marks group-boundary entry effects: `groupEntry[S]("waiting") / {E}`.
  if system.len(name) == 0:
    raiseAssert "group name must not be empty"
  FsmStateMark[S](groupName: name, exit: false)

func groupExit*[S: enum](name: string): FsmStateMark[S] =
  ## Marks group-boundary exit effects: `groupExit[S]("waiting") / {E}`.
  if system.len(name) == 0:
    raiseAssert "group name must not be empty"
  FsmStateMark[S](groupName: name, exit: true)

func `/`*[S, E](mark: FsmStateMark[S], effects: set[E]): FsmStateEffects[S, E] =
  FsmStateEffects[S, E](
    states: mark.states, groupName: mark.groupName, exit: mark.exit, effects: effects
  )

func `/`*[S, E: enum](mark: FsmStateMark[S], effect: E): FsmStateEffects[S, E] =
  FsmStateEffects[S, E](
    states: mark.states, groupName: mark.groupName, exit: mark.exit, effects: {effect}
  )

func initial*[S: enum, E: enum](label: FsmArrowEffectLabel[S, E]): FsmStartArrow[S, E] =
  # Nim reads `initial A / {Setup}` as `initial(A / {Setup})`. The `/` gives the
  # label type for a state too, so here the initial state is in `triggers`.
  if system.card(label.triggers) != 1:
    raiseAssert "initial transition must target exactly one state"
  for state in setMembers(label.triggers):
    result.target = state
  result.effects = label.effects

func add*[S, T, G, E](m: var FsmMachine[S, T, G, E], arrow: FsmStartArrow[S, E]) =
  when E is FsmNoEffect:
    if not setEmpty(arrow.effects):
      raiseAssert "start effects cannot be non-empty when machine uses FsmNoEffect"
  m.initial = arrow.target
  m.startEffects = arrow.effects

func `-->`*[S, T, G, E](
    source: FsmArrowSource[S, T, G, E], target: S
): seq[FsmTransition[S, T, G, E]] =
  for state in setMembers(source.sources):
    system.add(
      result,
      FsmTransition[S, T, G, E](
        source: state,
        triggers: source.label.triggers,
        guards: source.label.guards,
        negated: source.label.negated,
        target: target,
        effects: source.label.effects,
      ),
    )

func internal*[S, T, G, E](
    source: FsmArrowSource[S, T, G, E]
): seq[FsmTransition[S, T, G, E]] =
  for state in setMembers(source.sources):
    system.add(
      result,
      FsmTransition[S, T, G, E](
        source: state,
        triggers: source.label.triggers,
        guards: source.label.guards,
        negated: source.label.negated,
        target: state,
        effects: source.label.effects,
        internal: true,
      ),
    )

template add*[S, T, G, E](
    m: var FsmMachine[S, T, G, E], source: FsmArrowSource[S, T, G, E]
) =
  fsm_core.addAt(m, internal(source), callSite(FsmCodeOrigin))

func guardLabelOf[T, G, Term](
    triggers: set[T], first: Term, more: openArray[FsmGuardTerm[G]]
): FsmArrowGuardLabel[T, G] =
  ## The label of `triggers` with the guard or the guard term `first`, and then
  ## the terms `more`. It has no overload, so the operators below, which are
  ## generic code in the module of the caller, always call this one.
  result.triggers = triggers
  when Term is FsmGuardTerm[G]:
    if first.negated:
      system.incl(result.negated, first.guard)
    else:
      system.incl(result.guards, first.guard)
  else:
    system.incl(result.guards, first)
  for term in system.items(more):
    if term.negated:
      system.incl(result.negated, term.guard)
    else:
      system.incl(result.guards, term.guard)

template guardOperators(T, G: typedesc) =
  ## The operators on the guards `G`, and on the triggers `T` with a guard.
  when not compiles(fefsmHasOperators(FsmGuardTerm[G])):
    func fefsmHasOperators(label: typedesc[FsmGuardTerm[G]]) {.used.} =
      discard

    func `!`[X: G](guard: X): FsmGuardTerm[G] {.used.} =
      FsmGuardTerm[G](guard: guard, negated: true)

    # The conversion of `varargs` below. The compiler finds it by its name in
    # the module of the caller, so `fefsmGuardTerm` of this library cannot do it.
    func fefsmAsTerm(guard: G): FsmGuardTerm[G] {.used.} =
      FsmGuardTerm[G](guard: guard)

    func fefsmAsTerm(term: FsmGuardTerm[G]): FsmGuardTerm[G] {.used.} =
      term

  when not compiles(fefsmHasOperators(FsmArrowGuardLabel[T, G])):
    func fefsmHasOperators(label: typedesc[FsmArrowGuardLabel[T, G]]) {.used.} =
      discard

    # The first guard has a parameter of its own, so `Trigger[]` does not match.
    func `[]`[X: T, Y: G or FsmGuardTerm[G]](
        trigger: X, guard: Y, more: varargs[FsmGuardTerm[G], fefsmAsTerm]
    ): FsmArrowGuardLabel[T, G] {.used.} =
      guardLabelOf({trigger}, guard, more)

    func `[]`[X: T, Y: G or FsmGuardTerm[G]](
        triggers: set[X], guard: Y, more: varargs[FsmGuardTerm[G], fefsmAsTerm]
    ): FsmArrowGuardLabel[T, G] {.used.} =
      guardLabelOf(triggers, guard, more)

template effectOperators(L, E: typedesc) =
  ## The operator `/` between `L`, the triggers or the states, and `E`.
  when not compiles(fefsmHasOperators(FsmArrowEffectLabel[L, E])):
    func fefsmHasOperators(label: typedesc[FsmArrowEffectLabel[L, E]]) {.used.} =
      discard

    func `/`[X: L](left: X, effect: E): FsmArrowEffectLabel[L, E] {.used.} =
      FsmArrowEffectLabel[L, E](triggers: {left}, effects: {effect})

    func `/`[X: L](left: X, effects: set[E]): FsmArrowEffectLabel[L, E] {.used.} =
      FsmArrowEffectLabel[L, E](triggers: {left}, effects: effects)

    func `/`[X: L](left: set[X], effect: E): FsmArrowEffectLabel[L, E] {.used.} =
      FsmArrowEffectLabel[L, E](triggers: left, effects: {effect})

    func `/`[X: L](left: set[X], effects: set[E]): FsmArrowEffectLabel[L, E] {.used.} =
      FsmArrowEffectLabel[L, E](triggers: left, effects: effects)

template markOperators(S: typedesc) =
  ## The `entry` and `exit` marks of the states `S`.
  when not compiles(fefsmHasOperators(FsmStateMark[S])):
    func fefsmHasOperators(label: typedesc[FsmStateMark[S]]) {.used.} =
      discard

    func entry[X: S](state: X): FsmStateMark[S] {.used.} =
      FsmStateMark[S](states: {state})

    func entry[X: S](states: set[X]): FsmStateMark[S] {.used.} =
      FsmStateMark[S](states: states)

    func exit[X: S](state: X): FsmStateMark[S] {.used.} =
      FsmStateMark[S](states: {state}, exit: true)

    func exit[X: S](states: set[X]): FsmStateMark[S] {.used.} =
      FsmStateMark[S](states: states, exit: true)

template typedOperators(S, T, G, E: typedesc) =
  ## Declares `!`, `[]`, `/`, `entry` and `exit` for the types of one machine, in
  ## the module of the caller.
  ##
  ## * They are not exported. Two modules can have machines that share an enum,
  ##   and a third module that imports both would see two equal operators.
  ## * `[X: G]` takes only values of `G`, and it is another signature than `G`.
  ##   So the caller can still declare a routine such as `entry(state: S)`.
  ## * `fefsmHasOperators` marks the types that have their operators, because
  ##   two machines of one module can share an enum too.
  when G isnot FsmNoGuard:
    guardOperators(T, G)
  when E isnot FsmNoEffect:
    effectOperators(T, E)
    effectOperators(S, E)
    markOperators(S)

template arrowOperators(S, T, G, E: untyped) =
  ## The operator `--` between each form of source and each form of label.
  func `--`*(source: S, label: FsmArrowLabel[T, G, E]): FsmArrowSource[S, T, G, E] =
    FsmArrowSource[S, T, G, E](sources: {source}, label: label)

  func `--`*(sources: set[S], label: FsmArrowLabel[T, G, E]): FsmArrowSource[S, T, G, E] =
    FsmArrowSource[S, T, G, E](sources: sources, label: label)

  func `--`*(source: S, label: FsmArrowGuardLabel[T, G]): FsmArrowSource[S, T, G, E] =
    FsmArrowSource[S, T, G, E](
      sources: {source},
      label: FsmArrowLabel[T, G, E](
        triggers: label.triggers, guards: label.guards, negated: label.negated
      ),
    )

  func `--`*(sources: set[S], label: FsmArrowGuardLabel[T, G]): FsmArrowSource[S, T, G, E] =
    FsmArrowSource[S, T, G, E](
      sources: sources,
      label: FsmArrowLabel[T, G, E](
        triggers: label.triggers, guards: label.guards, negated: label.negated
      ),
    )

  func `--`*(source: S, label: FsmArrowEffectLabel[T, E]): FsmArrowSource[S, T, G, E] =
    FsmArrowSource[S, T, G, E](
      sources: {source},
      label: FsmArrowLabel[T, G, E](triggers: label.triggers, effects: label.effects),
    )

  func `--`*(sources: set[S], label: FsmArrowEffectLabel[T, E]): FsmArrowSource[S, T, G, E] =
    FsmArrowSource[S, T, G, E](
      sources: sources,
      label: FsmArrowLabel[T, G, E](triggers: label.triggers, effects: label.effects),
    )

  func `--`*(source: S, trigger: T): FsmArrowSource[S, T, G, E] =
    FsmArrowSource[S, T, G, E](
      sources: {source}, label: FsmArrowLabel[T, G, E](triggers: {trigger})
    )

  func `--`*(sources: set[S], trigger: T): FsmArrowSource[S, T, G, E] =
    FsmArrowSource[S, T, G, E](
      sources: sources, label: FsmArrowLabel[T, G, E](triggers: {trigger})
    )

  func `--`*(source: S, triggers: set[T]): FsmArrowSource[S, T, G, E] =
    FsmArrowSource[S, T, G, E](
      sources: {source}, label: FsmArrowLabel[T, G, E](triggers: triggers)
    )

  func `--`*(sources: set[S], triggers: set[T]): FsmArrowSource[S, T, G, E] =
    FsmArrowSource[S, T, G, E](
      sources: sources, label: FsmArrowLabel[T, G, E](triggers: triggers)
    )

macro localArrowOperators(S, T, G, E: untyped): untyped =
  ## `arrowOperators` without the export markers, for `useNotation`.
  result = getAst(arrowOperators(S, T, G, E))
  for operator in result:
    if operator.kind == nnkFuncDef:
      operator[0] = patternTarget(operator[0])
      operator.addPragma(ident"used")

template markArrows(S, T, G, E: typedesc) =
  ## Tells `useNotation` that the scope has the `--` of these types.
  func fefsmHasOperators(label: typedesc[FsmArrowSource[S, T, G, E]]) {.used.} =
    discard

template notation*(S, T, G, E: typedesc) =
  ## Declares the arrow operators for a machine over `(S, T, G, E)`: the
  ## exported `--`, and for the calling module also `!`, `[]`, `/`, `entry` and
  ## `exit` on exactly these types. A machine with `FsmNoGuard` gets no guard
  ## operator, and one with `FsmNoEffect` no effect operator.
  ##
  ## Call it one time, at the top level of the module that declares the types.
  ## A module that imports the types calls `useNotation`, and so does a module
  ## that writes standalone raw arrows over the enums of a `machine` block:
  ## `machine` declares no arrow operators.
  typedOperators(S, T, G, E)
  arrowOperators(S, T, G, E)
  markArrows(S, T, G, E)

template notation*[S, T, G, E](M: typedesc[FsmMachine[S, T, G, E]]) =
  ## Shorthand for `notation(S, T, G, E)` taking a `FsmMachine` type alias.
  fsm_uml.notation(S, T, G, E)

template useNotation*(S, T, G, E: typedesc) =
  ## Declares the operators of `notation` for the calling scope only: `--`, `!`,
  ## `[]`, `/`, `entry` and `exit` on exactly these types, with no export. Use it
  ## to write arrows over the enums of a machine that another module declares:
  ##
  ## ```nim
  ## import fefsm, doors
  ## useNotation(DoorMachine) # or useNotation(door) or useNotation(S, T, G, E)
  ##
  ## var other = DoorMachine.init(initial = Closed)
  ## other.add(Closed -- Open[!Locked] / {Creak} --> Ajar)
  ## ```
  ##
  ## It works in a block and in the body of a proc too, but not in a generic proc,
  ## where Nim looks the operators up before it expands the template. It adds
  ## nothing where the types have their operators.
  typedOperators(S, T, G, E)
  when not compiles(fefsmHasOperators(FsmArrowSource[S, T, G, E])):
    localArrowOperators(S, T, G, E)
    markArrows(S, T, G, E)

template useNotation*[S, T, G, E](M: typedesc[FsmMachine[S, T, G, E]]) =
  ## Shorthand for `useNotation(S, T, G, E)` taking a `FsmMachine` type.
  fsm_uml.useNotation(S, T, G, E)

template useNotation*[S, T, G, E](m: FsmMachine[S, T, G, E]) =
  ## Shorthand for `useNotation(S, T, G, E)` taking a `FsmMachine` value.
  ## Does not evaluate `m` at run time.
  fsm_uml.useNotation(S, T, G, E)

func isInitialLine(node: NimNode): bool =
  ## True for `initial State` and `initial State / {Effects}`. A call of a proc
  ## `initial` with one argument is no such line.
  node.kind in {nnkCommand, nnkCall} and node.len == 2 and node[0].eqIdent("initial") and
    (node.kind == nnkCommand or (node[1].kind == nnkInfix and node[1][0].eqIdent("/")))

func isBoundary(name: NimNode): bool =
  name.eqIdent("entry") or name.eqIdent("exit")

func isArrow(node: NimNode): bool =
  if node.kind != nnkInfix:
    return false
  if node[0].eqIdent("-->") or node[0].eqIdent("--"):
    return true
  if node[0].eqIdent("/"):
    let mark = slashRoot(node)
    return
      (mark.kind == nnkDotExpr and mark[1].isBoundary) or
      (mark.kind == nnkCall and mark.len == 2 and mark[0].isBoundary)
  false

type
  MachineParam = enum
    ## The type parameters of `FsmMachine[S, T, G, E]`, in their order.
    mpState
    mpTrigger
    mpGuard
    mpEffect

  ArrowNames = object
    ## The enum types of a machine type, and the value names of each one.
    types: array[MachineParam, NimNode]
    values: array[MachineParam, seq[string]]

proc arrowNamesOf(M: NimNode): ArrowNames =
  let args = machineArgs(M)
  for param in MachineParam:
    result.types[param] = args[ord(param)]
  for param in MachineParam:
    result.values[param] = enumNames(result.types[param], M)

proc named(
    names: ArrowNames, n: NimNode, param: MachineParam, locals: openArray[string] = []
): NimNode =
  ## Qualifies the value names of `param` in `n`, except the ones in `locals`.
  let known = names.values[param]
  let unqualified = @locals
  qualifiedBy(
    n,
    names.types[param],
    proc(name: string): bool {.raises: [].} =
      not unqualified.hasName(name) and known.hasName(name),
  )

proc emptySet(names: ArrowNames, param: MachineParam, place: NimNode): NimNode =
  ## The empty set of the type of `param`. `{}` alone does not tell the compiler
  ## which operator to take.
  result = nnkCall.newTree(
    nnkBracketExpr.newTree(bindSym"set", names.types[param]), nnkCurly.newTree()
  )
  result.copyLineInfo(place)

func isEmptySet(n: NimNode): bool =
  var cur = n
  while cur.kind == nnkPar and cur.len == 1:
    cur = cur[0]
  cur.kind == nnkCurly and cur.len == 0

proc namedEffectSet(
    names: ArrowNames, n: NimNode, locals: openArray[string] = []
): NimNode =
  if n.isEmptySet:
    return names.emptySet(mpEffect, n)
  result = newCall(bindSym"fefsmEffectSet", names.named(n, mpEffect, locals))
  result.copyLineInfo(n)

proc namedTriggers(
    names: ArrowNames, n: NimNode, locals: openArray[string]
): NimNode =
  if n.isEmptySet:
    names.emptySet(mpTrigger, n)
  else:
    names.named(n, mpTrigger, locals)

const chainedSlashError =
  "chained `/` is not allowed because effects are an unordered set; write `/ {A, B}`"

proc splitStartSlash(
    names: ArrowNames, n: NimNode, locals: openArray[string] = []
): tuple[state, effects: NimNode] =
  let (root, parts) = splitSlash(n)
  if parts.len > 1:
    error(chainedSlashError, n)
  result.state = names.named(root, mpState, locals)
  if parts.len == 1:
    result.effects = names.namedEffectSet(parts[0], locals)

proc namedGuardTerm(
    names: ArrowNames, guard: NimNode, locals: openArray[string] = []
): NimNode =
  ## Converts `G` or `!G` into an explicit `FsmGuardTerm` expression.
  refuseNotGuard(guard)
  if guard.kind == nnkPrefix and guard[0].eqIdent("!"):
    result = newCall(bindSym"!", names.named(guard[1], mpGuard, locals))
  else:
    result = newCall(bindSym"fefsmGuardTerm", names.named(guard, mpGuard, locals))
  result.copyLineInfo(guard)

proc namedLabel(
    names: ArrowNames, n: NimNode, locals: openArray[string] = []
): NimNode =
  if n.kind == nnkInfix and n[0].eqIdent("/"):
    if n[1].kind == nnkInfix and n[1][0].eqIdent("/"):
      error(chainedSlashError, n)
    result = copyNimNode(n)
    result.add(
      bindSym"/",
      names.namedLabel(n[1], locals),
      names.namedEffectSet(n[2], locals),
    )
  elif n.kind == nnkBracketExpr:
    if n.len < 2:
      error("empty guard list `[]` is not allowed", n)
    result = newCall(bindSym"fefsmGuardLabel", names.namedTriggers(n[0], locals))
    result.copyLineInfo(n)
    for guard in n[1 ..^ 1]:
      result.add(names.namedGuardTerm(guard, locals))
  else:
    result = names.namedTriggers(n, locals)

proc namedGroupMark(names: ArrowNames, group, kind: NimNode): NimNode =
  ## `groupEntry[S]("group")` or `groupExit[S]("group")`, as `kind` says.
  let mark =
    if kind.eqIdent("exit"):
      bindSym"groupExit"
    else:
      bindSym"groupEntry"
  newCall(nnkBracketExpr.newTree(mark, names.types[mpState]), newLit($group))

proc namedMark(names: ArrowNames, markNode: NimNode, scope: Scope): NimNode =
  ## The entry or exit mark of a state (`S.entry`, `entry(S)`) or of a group
  ## (`groupName.entry`), and the same with `exit`.
  let dotForm = markNode.kind == nnkDotExpr
  # In `S.entry` the marked name is before the dot, and in `entry(S)` it is
  # the argument.
  let subject = if dotForm: markNode[0] else: markNode[1]
  let kind = if dotForm: markNode[1] else: markNode[0]
  if subject.kind == nnkIdent and scope.groups.hasName($subject):
    if not dotForm:
      error(
        "write the " & $kind & " effects of a group as `" & $subject & "." & $kind &
          " / {Effects}`",
        markNode,
      )
    result = names.namedGroupMark(subject, kind)
  else:
    let mark =
      if kind.eqIdent("exit"): bindSym"exit" else: bindSym"entry"
    let states =
      if subject.isEmptySet:
        names.emptySet(mpState, subject)
      else:
        names.named(subject, mpState, scope.locals)
    result = newCall(mark, states)
  result.copyLineInfo(markNode)

proc withEffects(
    names: ArrowNames, mark: NimNode, effects: seq[NimNode], place: NimNode,
    locals: openArray[string],
): NimNode =
  ## `mark / {Effects}` (rejects chained `/`).
  if effects.len > 1:
    error(chainedSlashError, place)
  result = mark
  if effects.len == 1:
    result = nnkInfix.newTree(
      bindSym"/", result, names.namedEffectSet(effects[0], locals)
    )
    result.copyLineInfo(place)

proc sourceCall(names: ArrowNames, source, label, place: NimNode): NimNode =
  ## Emits `fefsmSource[S, T, G, E](source, label)` so `build` and `addText`
  ## require no `notation(...)` in scope.
  result = newCall(
    nnkBracketExpr.newTree(
      bindSym"fefsmSource",
      names.types[mpState],
      names.types[mpTrigger],
      names.types[mpGuard],
      names.types[mpEffect],
    ),
    source,
    label,
  )
  result.copyLineInfo(place)

proc namedArrow(names: ArrowNames, n: NimNode, scope: Scope): NimNode =
  let nonGroupLocals = scope.nonGroupLocals
  if n[0].eqIdent("-->"):
    let source = n[1]
    if source.kind != nnkInfix or not source[0].eqIdent("--"):
      return n
    let boundSource = names.sourceCall(
      names.named(source[1], mpState, scope.locals),
      names.namedLabel(source[2], nonGroupLocals),
      source,
    )
    result = copyNimNode(n)
    result.add(bindSym"-->", boundSource, names.named(n[2], mpState, nonGroupLocals))
  elif n[0].eqIdent("--"):
    result = names.sourceCall(
      names.named(n[1], mpState, scope.locals),
      names.namedLabel(n[2], nonGroupLocals),
      n,
    )
  else:
    # `S.entry / {E}`, `entry(S) / E` or `groupName.entry / {E}`.
    let (markNode, effectParts) = splitSlash(n)
    result = names.withEffects(
      names.namedMark(markNode, scope), effectParts, n, nonGroupLocals
    )

proc nameSetArg(
    names: ArrowNames,
    node: NimNode,
    first: int,
    param: MachineParam,
    locals: openArray[string],
): NimNode =
  ## The arguments of a directive from index `first` on, as one qualified set
  ## of `param` names: `exclusive {A, B}`, `exclusive A, B` and `exhaustive
  ## Ready` all give a set. A single argument that is no name of `param` is a
  ## set expression, and it stays as it is.
  if node.len == first + 1:
    let arg = node[first]
    var bare = arg
    while bare.kind == nnkPar and bare.len == 1:
      bare = bare[0]
    let known = names.values[param]
    if bare.kind == nnkIdent and not locals.hasName($bare) and known.hasName($bare):
      result = nnkCurly.newTree(names.named(arg, param, locals))
      result.copyLineInfo(arg)
      return result
    if bare.kind == nnkDotExpr and bare[1].kind == nnkIdent and known.hasName($bare[1]):
      result = newCall(bindSym"fefsmAsSet", names.named(arg, param, locals))
      result.copyLineInfo(arg)
      return result
    return names.named(arg, param, locals)
  result = nnkCurly.newTree()
  result.copyLineInfo(node[first])
  for child in node[first ..^ 1]:
    result.add(names.named(child, param, locals))

func isGroupLine(node: NimNode): bool =
  ## True for `group name = {States}`, as a statement of a `build` block or a
  ## line of `addText`. `machine` has a matcher of its own (`isGroupDirective`
  ## of the contract parser), which reads the head with no regard to its case.
  node.kind in {nnkCommand, nnkCall} and node.len == 2 and node[0].kind == nnkIdent and
    node[0].eqIdent("group") and node[1].kind == nnkExprEqExpr and
    node[1][0].kind == nnkIdent

proc bindStmt(scope: var Scope, stmt: NimNode) =
  ## Adds to `scope` what one statement of a block declares for the statements
  ## after it: a group, the names of a `let`, `var` or `const` section, or
  ## the declarations of a `when` statement.
  scope.bindNames(statementNames(stmt))
  if stmt.isGroupLine:
    scope.bindGroup($stmt[1][0])
  elif stmt.kind in {nnkLetSection, nnkVarSection, nnkConstSection}:
    scope.bindSection(stmt, constTuples = true)
  elif stmt.kind == nnkTypeSection:
    for def in stmt:
      if def.kind == nnkTypeDef and def.len >= 1:
        scope.bindNames(patternNames(def[0]))
  elif stmt.kind == nnkWhenStmt:
    for inner in branchStmts(stmt):
      scope.bindStmt(inner)
  elif stmt.kind == nnkPragmaBlock and stmt.len >= 2:
    if stmt[^1].kind == nnkStmtList:
      for inner in stmt[^1]:
        scope.bindStmt(inner)
    else:
      scope.bindStmt(stmt[^1])

proc rewriteDirective(
    node, machine, placeNode: NimNode, names: ArrowNames, scope: Scope
): NimNode =
  ## Rewrites a block directive (`group`, `exclusive`, `exhaustive`, `oneOf`,
  ## `implies`, `triggers`, `ambient`) for both `build` and `addText`.
  ## Returns `nil` when `node` is not a recognized directive. `placeNode` is the
  ## place of a line of `addText`, and nil in `build`.
  if node.kind notin {nnkCommand, nnkCall} or node.len < 2 or node[0].kind != nnkIdent:
    return nil
  refuseRegion(node, inText = not placeNode.isNil)
  let head = $node[0]
  let nonGroupLocals = scope.nonGroupLocals
  let place = if placeNode.isNil: node else: placeNode
  if node.isGroupLine:
    let groupName = $node[1][0]
    if names.values[mpState].hasName(groupName):
      error("group `" & groupName & "` collides with state `" & groupName & "`", node)
    let states = names.named(node[1][1], mpState, scope.locals)
    let groupIdent = ident(groupName)
    return newStmtList(
      nnkLetSection.newTree(
        nnkIdentDefs.newTree(groupIdent, newEmptyNode(), states)
      ).withPlace(place),
      newCall(bindSym"addGroup", machine, newLit(groupName), groupIdent).withPlace(place),
    )
  let constraintAdder =
    if head.eqIdent("exclusive"): bindSym"addExclusive"
    elif head.eqIdent("exhaustive"): bindSym"addExhaustive"
    elif head.eqIdent("oneOf"): bindSym"addOneOf"
    else: nil
  if not constraintAdder.isNil:
    return newCall(
      constraintAdder, machine, names.nameSetArg(node, 1, mpGuard, nonGroupLocals)
    ).withPlace(place)
  if head.eqIdent("implies") and node.len == 3:
    return newCall(
      bindSym"addImplies",
      machine,
      names.named(node[1], mpGuard, nonGroupLocals),
      names.named(node[2], mpGuard, nonGroupLocals),
    ).withPlace(place)
  let contractSetter =
    if head.eqIdent("triggers"): bindSym"setTriggers"
    elif head.eqIdent("ambient"): bindSym"setAmbient"
    else: nil
  if not contractSetter.isNil and node.len >= 3:
    return newCall(
      contractSetter,
      machine,
      names.named(node[1], mpState, scope.locals),
      names.nameSetArg(node, 2, mpTrigger, nonGroupLocals),
    ).withPlace(place)
  nil

proc refuseHeaderLine(node: NimNode) =
  ## Stops at a line of a `build` block that says what the header says: `initial`,
  ## `final`, or the machine-wide `ambient`.
  template refuse(parameter: string) =
    error(
      "`" & parameter & "` belongs in the `build(" & parameter &
        " = ...)` header, not inside the block",
      node,
    )

  if node.isInitialLine:
    refuse("initial")
  if node.kind == nnkCommand:
    if node[0].eqIdent("final"):
      refuse("final")
    if node[0].eqIdent("ambient") and node.len == 2:
      refuse("ambient")

proc addArrows(node, machine: NimNode, names: ArrowNames, scope: Scope): NimNode =
  ## Rewrites the body of `build`: each arrow and each directive becomes a call
  ## on `machine`, and the Nim control flow around them stays.
  refuseHeaderLine(node)
  if node.isArrow():
    result = newCall(bindSym"add", machine, names.namedArrow(node, scope))
    result.copyLineInfo(node)
    return result
  let directive = rewriteDirective(node, machine, nil, names, scope)
  if not directive.isNil:
    return directive
  if node.kind == nnkCommand and node[0].eqIdent("group"):
    refuseGroupSyntax(node)
  case node.kind
  of nnkStmtList, nnkStmtListExpr:
    var inner = scope
    result = copyNimNode(node)
    for child in node:
      result.add(addArrows(child, machine, names, inner))
      inner.bindStmt(child)
  of nnkIfStmt, nnkWhenStmt, nnkTryStmt:
    result = copyNimNode(node)
    for child in node:
      result.add(addArrows(child, machine, names, scope))
  of nnkCaseStmt:
    result = copyNimNode(node)
    if node.len > 0:
      var inner = scope
      inner.bindNames(conditionNames(node[0]))
      result.add(node[0])
      for i in 1 ..< node.len:
        result.add(addArrows(node[i], machine, names, inner))
  of nnkForStmt:
    var inner = scope
    inner.bindNames(loopNames(node))
    result = copyNimNode(node)
    for i, child in node:
      result.add(
        if i == node.len - 1:
          addArrows(child, machine, names, inner)
        else:
          child
      )
  of nnkElifBranch, nnkOfBranch, nnkElse, nnkWhileStmt, nnkBlockStmt,
      nnkPragmaBlock, nnkExceptBranch, nnkFinally:
    var inner = scope
    if node.kind in {nnkElifBranch, nnkWhileStmt} and node.len > 0:
      inner.bindNames(conditionNames(node[0]))
    elif node.kind == nnkExceptBranch:
      inner.bindNames(exceptNames(node))
    result = copyNimNode(node)
    for i, child in node:
      result.add(
        if i == node.len - 1:
          addArrows(child, machine, names, inner)
        else:
          child
      )
  else:
    result = node

proc rewriteTextLine(
    node, machine, place: NimNode, names: ArrowNames, scope: Scope
): NimNode =
  ## Rewrites a line that only `addText` takes: `initial`, `final`, the
  ## machine-wide `ambient`, and `group name.entry / {Effects}`. Returns `nil` for
  ## each other line.
  let locals = scope.nonGroupLocals
  if node.isInitialLine:
    let (state, effects) = names.splitStartSlash(node[1], locals)
    let label = infix(
      state,
      "/",
      if effects.isNil: names.emptySet(mpEffect, place) else: effects,
    )
    label[0] = bindSym"/"
    return newCall(bindSym"add", machine, newCall(bindSym"initial", label)).withPlace(place)
  if node.kind != nnkCommand:
    return nil
  if node[0].eqIdent("final"):
    return newAssignment(
      newDotExpr(machine, ident"final"), names.nameSetArg(node, 1, mpState, scope.locals)
    ).withPlace(place)
  if node[0].eqIdent("ambient") and node.len == 2:
    return newAssignment(
      newDotExpr(machine, ident"ambient"), names.nameSetArg(node, 1, mpTrigger, locals)
    ).withPlace(place)
  if node[0].eqIdent("group") and node.len == 2 and node[1].isArrow:
    let (mark, effects) = splitSlash(node[1])
    if mark.kind == nnkDotExpr and mark[0].kind == nnkIdent:
      return newCall(
        bindSym"add",
        machine,
        names.withEffects(names.namedGroupMark(mark[0], mark[1]), effects, place, locals),
      ).withPlace(place)
  nil

macro addTextOf(m: untyped, M: typedesc, text: static string): untyped =
  let names = arrowNamesOf(M)
  let target = genSym(nskParam, "machine")
  let helper = genSym(nskProc, "addTextHelper")
  var scope: Scope
  let body = newStmtList()
  let lines = text.splitLines()
  for i, line in lines:
    let code = line.strip()
    if code.len == 0 or code.startsWith("#"):
      continue
    var stmt: NimNode
    try:
      stmt = parseExpr(code)
    except ValueError as problem:
      error(
        "line " & $(i + 1) & " is not valid arrow notation: " & problem.msg,
        m,
      )
    stmt = stmt.withPlace(m)
    let textLine = rewriteTextLine(stmt, target, m, names, scope)
    if not textLine.isNil:
      body.add(textLine)
      continue
    let directive = rewriteDirective(stmt, target, m, names, scope)
    if not directive.isNil:
      if stmt.isGroupLine:
        scope.bindGroup($stmt[1][0])
      body.add(directive)
      continue
    if stmt.isArrow:
      stmt = names.namedArrow(stmt, scope)
    body.add(newCall(bindSym"add", target, stmt).withPlace(m))
  result = quote do:
    block:
      proc `helper`(`target`: var `M`) =
        `body`
      `helper`(`m`)

macro addText*(m: untyped, text: static string): untyped =
  ## Parses lines of arrow notation, as `$m` and `lines` give them, and adds them
  ## to `m`. So a machine survives a round trip through its text:
  ##
  ## ```nim
  ## const text = $door
  ## var copy = DoorMachine.init(initial = Closed)
  ## copy.addText(text)
  ## ```
  ##
  ## Arrows, groups, effects and guard constraints add to what `m` has. A line that
  ## declares one thing sets it: `initial State / {Effects}` (without effects the
  ## machine has none on start), `final {States}`, `ambient {Triggers}`,
  ## `triggers State, {Triggers}` and `ambient State, {Triggers}`. Empty lines and
  ## lines that begin with `#` count for nothing.
  ##
  ## The text is a constant, because each name in it becomes Nim code. So a name
  ## must be a plain Nim identifier, and not a custom string of an enum value.
  newCall(bindSym"addTextOf", m, newCall(bindSym"typeof", m), newLit(text))

macro build*(M: typedesc, args: varargs[untyped]): untyped =
  ## Builds a machine of type `M` from a block of arrows, groups, constraints,
  ## trigger contracts, and standard Nim control flow.
  if args.len == 0 or args[^1].kind != nnkStmtList:
    error("`build` requires a block of transitions", M)
  let names = arrowNamesOf(M)
  # A `return` leaves the caller's proc, as usual outside `build`.
  refuseEarlyExit(args[^1], canReturn = true)
  let machine = genSym(nskVar, "machine")
  let initCall = newCall(bindSym"init", M)
  let place = if args.len > 1: args[0] else: M
  initCall.copyLineInfo(place)
  var trailingStartEffects: NimNode
  for i in 0 ..< args.len - 1:
    let arg = args[i]
    # Match named arguments to the same positions as `init`. Leave unknown
    # arguments untouched so the compiler can diagnose them at the call site.
    let named = arg.kind == nnkExprEqExpr
    var position = i
    if named:
      position = -1
      for index, key in ["initial", "final", "ambient", "startEffects"]:
        if arg[0].eqIdent(key):
          position = index
          break
    let value = if named: arg[1] else: arg
    var qualified: NimNode
    case position
    of 0, 1:
      if position == 0 and value.kind == nnkInfix and value[0].eqIdent("/"):
        let (state, effects) = names.splitStartSlash(value)
        qualified = state
        trailingStartEffects = nnkExprEqExpr.newTree(ident"startEffects", effects)
      else:
        qualified = names.named(value, mpState)
    of 2:
      qualified = names.named(value, mpTrigger)
    of 3:
      qualified = names.namedEffectSet(value)
    else:
      initCall.add(arg)
      continue
    if named:
      initCall.add(nnkExprEqExpr.newTree(arg[0], qualified))
    else:
      initCall.add(qualified)
  if not trailingStartEffects.isNil:
    initCall.add(trailingStartEffects)
  let body = addArrows(args[^1], machine, names, Scope())
  let machineVar = nnkVarSection.newTree(
    nnkIdentDefs.newTree(machine, newEmptyNode(), initCall)
  )
  machineVar.copyLineInfo(place)
  result = nnkBlockStmt.newTree(
    newEmptyNode(), newStmtList(machineVar, body, machine)
  )
