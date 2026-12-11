## UML arrow notation for transitions, regions, guard constraints, and
## machine builders (`notation`, `build`, `verified`, `addText`).
##
## Arrow syntax:
##
## * `From -- Trigger[Guard, !Other] / {Effects} --> To` — normal transition
## * `From -- Trigger[Guard] / {Effects}` — internal transition (no state/region exit or entry)
## * `initial S / {Effects}` — start transition with start effects
## * `region name = {A, B}` — named region spanning a set of states
## * `S.entry / {Effects}`, `S.exit / {Effects}` — state entry/exit effects
## * `name.entry / {Effects}`, `name.exit / {Effects}` — region boundary effects
## * `exclusive {A, B}`, `exhaustive {A, B}`, `oneOf {A, B}`, `implies A, B` — guard constraints
## * `triggers S, {T, U}`, `ambient S, {T}` — per-state trigger contracts

{.push raises: [].}

import std/[macros, strutils]
import ./[fsm_core, fsm_verification]
import ./private/parts

type
  FsmGuardTerm*[G] = object
    ## A positive (`G`) or negated (`!G` / `not G`) guard term.
    guard*: G
    negated*: bool

  FsmArrowLabel*[T, G, E] = object
    triggers*: set[T]
    guards*: set[G]
    negated*: set[G]
    effects*: set[E]

  FsmArrowGuardLabel*[T, G] = object
    triggers*: set[T]
    guards*: set[G]
    negated*: set[G]

  FsmArrowEffectLabel*[T, E] = object
    triggers*: set[T]
    effects*: set[E]

  FsmArrowSource*[S, T, G, E] = object
    sources*: set[S]
    label*: FsmArrowLabel[T, G, E]

  FsmStateMark*[S] = object
    states*: set[S]
    regionName*: string
    exit*: bool

  FsmStartArrow*[S, E] = object
    target*: S
    effects*: set[E]

func fefsmGuardTerm*[G: enum](g: G): FsmGuardTerm[G] {.inline.} =
  FsmGuardTerm[G](guard: g, negated: false)

func fefsmGuardTerm*[G: enum](term: FsmGuardTerm[G]): FsmGuardTerm[G] {.inline.} =
  term

func `!`*[G: enum](g: G): FsmGuardTerm[G] {.inline.} =
  ## Negates a guard in an arrow label: `A -- T[!Ready] --> B`.
  FsmGuardTerm[G](guard: g, negated: true)

func `not`*[G: enum](g: G): FsmGuardTerm[G] {.inline.} =
  ## Negates a guard in an arrow label: `A -- T[not Ready] --> B`.
  FsmGuardTerm[G](guard: g, negated: true)

func fefsmGuardLabel*[T: enum, G: enum](
    trigger: T, guards: varargs[FsmGuardTerm[G]]
): FsmArrowGuardLabel[T, G] =
  ## Builds a guard label from explicit `FsmGuardTerm`s (used by `machine` and `build`).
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

func `[]`*[T: enum, G: enum](trigger: T, guards: varargs[G]): FsmArrowGuardLabel[T, G] =
  result.triggers = {trigger}
  for guard in guards:
    result.guards.incl(guard)

func `[]`*[T: enum, G: enum](
    triggers: set[T], guards: varargs[G]
): FsmArrowGuardLabel[T, G] =
  result.triggers = triggers
  for guard in guards:
    result.guards.incl(guard)

func `[]`*[T: enum, G: enum](
    trigger: T, guards: varargs[FsmGuardTerm[G], fefsmGuardTerm]
): FsmArrowGuardLabel[T, G] =
  result.triggers = {trigger}
  for term in guards:
    if term.negated:
      result.negated.incl(term.guard)
    else:
      result.guards.incl(term.guard)

func `[]`*[T: enum, G: enum](
    triggers: set[T], guards: varargs[FsmGuardTerm[G], fefsmGuardTerm]
): FsmArrowGuardLabel[T, G] =
  result.triggers = triggers
  for term in guards:
    if term.negated:
      result.negated.incl(term.guard)
    else:
      result.guards.incl(term.guard)

func `/`*[T: enum, E: enum](trigger: T, effects: set[E]): FsmArrowEffectLabel[T, E] =
  FsmArrowEffectLabel[T, E](triggers: {trigger}, effects: effects)

func `/`*[T: enum, E: enum](trigger: T, effect: E): FsmArrowEffectLabel[T, E] =
  FsmArrowEffectLabel[T, E](triggers: {trigger}, effects: {effect})

func `/`*[T: enum, E: enum](triggers: set[T], effects: set[E]): FsmArrowEffectLabel[T, E] =
  FsmArrowEffectLabel[T, E](triggers: triggers, effects: effects)

func `/`*[T: enum, E: enum](triggers: set[T], effect: E): FsmArrowEffectLabel[T, E] =
  FsmArrowEffectLabel[T, E](triggers: triggers, effects: {effect})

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

func `/`*[T, G, E](label: FsmArrowLabel[T, G, E], effects: set[E]): FsmArrowLabel[T, G, E] =
  result = label
  result.effects = result.effects + effects

func `/`*[T, G, E: enum](label: FsmArrowLabel[T, G, E], effect: E): FsmArrowLabel[T, G, E] =
  result = label
  result.effects.incl(effect)

func `/`*[T, E](
    label: FsmArrowEffectLabel[T, E], effects: set[E]
): FsmArrowEffectLabel[T, E] =
  result = label
  result.effects = result.effects + effects

func `/`*[T, E: enum](
    label: FsmArrowEffectLabel[T, E], effect: E
): FsmArrowEffectLabel[T, E] =
  result = label
  result.effects.incl(effect)

func entry*[S: enum](state: S): FsmStateMark[S] =
  FsmStateMark[S](states: {state})

func entry*[S: enum](states: set[S]): FsmStateMark[S] =
  FsmStateMark[S](states: states)

func exit*[S: enum](state: S): FsmStateMark[S] =
  FsmStateMark[S](states: {state}, exit: true)

func exit*[S: enum](states: set[S]): FsmStateMark[S] =
  FsmStateMark[S](states: states, exit: true)

func regionEntry*[S: enum](name: string): FsmStateMark[S] =
  ## Marks region-boundary entry effects: `regionEntry[S]("waiting") / {E}`.
  if name.len == 0:
    raiseAssert "region name must not be empty"
  FsmStateMark[S](regionName: name, exit: false)

func regionExit*[S: enum](name: string): FsmStateMark[S] =
  ## Marks region-boundary exit effects: `regionExit[S]("waiting") / {E}`.
  if name.len == 0:
    raiseAssert "region name must not be empty"
  FsmStateMark[S](regionName: name, exit: true)

func `/`*[S, E](mark: FsmStateMark[S], effects: set[E]): FsmStateEffects[S, E] =
  FsmStateEffects[S, E](
    states: mark.states, regionName: mark.regionName, exit: mark.exit, effects: effects
  )

func `/`*[S, E: enum](mark: FsmStateMark[S], effect: E): FsmStateEffects[S, E] =
  FsmStateEffects[S, E](
    states: mark.states, regionName: mark.regionName, exit: mark.exit, effects: {effect}
  )

func `/`*[S, E](se: FsmStateEffects[S, E], effects: set[E]): FsmStateEffects[S, E] =
  result = se
  result.effects = result.effects + effects

func `/`*[S, E: enum](se: FsmStateEffects[S, E], effect: E): FsmStateEffects[S, E] =
  result = se
  result.effects.incl(effect)

func fefsmEffectSet*[E](effects: set[E]): set[E] {.inline.} =
  effects

func fefsmEffectSet*[E: enum](effect: E): set[E] {.inline.} =
  {effect}

func initial*[S: enum, E: enum](label: FsmArrowEffectLabel[S, E]): FsmStartArrow[S, E] =
  if label.triggers.card != 1:
    raiseAssert "initial transition must target exactly one state"
  for state in label.triggers:
    result.target = state
  result.effects = label.effects

func add*[S, T, G, E](m: var FsmMachine[S, T, G, E], arrow: FsmStartArrow[S, E]) =
  m.initial = arrow.target
  m.startEffects = arrow.effects

func `-->`*[S, T, G, E](
    source: FsmArrowSource[S, T, G, E], target: S
): seq[FsmTransition[S, T, G, E]] =
  for state in source.sources:
    result.add(
      FsmTransition[S, T, G, E](
        source: state,
        triggers: source.label.triggers,
        guards: source.label.guards,
        negated: source.label.negated,
        target: target,
        effects: source.label.effects,
      )
    )

func internal*[S, T, G, E](
    source: FsmArrowSource[S, T, G, E]
): seq[FsmTransition[S, T, G, E]] =
  for state in source.sources:
    result.add(
      FsmTransition[S, T, G, E](
        source: state,
        triggers: source.label.triggers,
        guards: source.label.guards,
        negated: source.label.negated,
        target: state,
        effects: source.label.effects,
        internal: true,
      )
    )

template add*[S, T, G, E](
    m: var FsmMachine[S, T, G, E], source: FsmArrowSource[S, T, G, E]
) =
  const info = instantiationInfo(-1)
  m.addAt(internal(source), FsmCodeOrigin(file: info.filename, line: info.line))

template notation*(S, T, G, E: typedesc) =
  ## Declares the exported `--` arrow operators for a machine over `(S, T, G, E)`.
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

func slashRoot(node: NimNode): NimNode =
  result = node
  while result.kind == nnkInfix and result[0].eqIdent("/"):
    result = result[1]

func splitSlash(node: NimNode): tuple[root: NimNode, rhs: seq[NimNode]] =
  var rev: seq[NimNode]
  var cur = node
  while cur.kind == nnkInfix and cur[0].eqIdent("/"):
    rev.add(cur[2])
    cur = cur[1]
  result.root = cur
  for i in countdown(rev.high, 0):
    result.rhs.add(rev[i])

func isStart(node: NimNode): bool =
  node.kind in {nnkCommand, nnkCall} and node.len == 2 and node[0].eqIdent("initial") and
    node[1].kind == nnkInfix and node[1][0].eqIdent("/")

func isArrow(node: NimNode): bool =
  if node.isStart:
    return true
  if node.kind != nnkInfix:
    return false
  if node[0].eqIdent("-->") or node[0].eqIdent("--"):
    return true
  if node[0].eqIdent("/"):
    let mark = slashRoot(node)
    if mark.kind == nnkDotExpr and (mark[1].eqIdent("entry") or mark[1].eqIdent("exit")):
      return true
    if mark.kind == nnkCall and mark.len == 2 and
        (mark[0].eqIdent("entry") or mark[0].eqIdent("exit")):
      return true
    if mark.kind == nnkCall and mark.len == 2 and mark[0].kind == nnkBracketExpr and
        (mark[0][0].eqIdent("regionEntry") or mark[0][0].eqIdent("regionExit")):
      return true
  false

type ArrowNames = object
  types: seq[NimNode]
  values: array[4, seq[string]]

proc arrowNamesOf(M: NimNode): ArrowNames =
  result.types = machineArgs(M)
  for i in 0 .. 3:
    result.values[i] = enumNames(result.types[i], M)

proc named(
    names: ArrowNames, n: NimNode, i: int, locals: openArray[string] = []
): NimNode =
  let known = names.values[i]
  let shadowed = @locals
  qualifiedBy(
    n,
    names.types[i],
    proc(name: string): bool {.raises: [].} =
      not shadowed.hasName(name) and known.hasName(name),
  )

proc namedEffectSet(
    names: ArrowNames, n: NimNode, locals: openArray[string] = []
): NimNode =
  if n.kind == nnkCurly and n.len == 0:
    result = nnkCall.newTree(
      nnkBracketExpr.newTree(bindSym"set", names.types[3]), nnkCurly.newTree()
    )
    result.copyLineInfo(n)
    return result
  result = newCall(bindSym"fefsmEffectSet", names.named(n, 3, locals))
  result.copyLineInfo(n)

proc splitStartSlash(
    names: ArrowNames, n: NimNode, locals: openArray[string] = []
): tuple[state, effects: NimNode] =
  let (root, parts) = splitSlash(n)
  result.state = names.named(root, 0, locals)
  for part in parts:
    let term = names.namedEffectSet(part, locals)
    result.effects =
      if result.effects.isNil: term
      else: infix(result.effects, "+", term)

proc namedGuardTerm(
    names: ArrowNames, g: NimNode, locals: openArray[string] = []
): NimNode =
  ## Converts `G`, `!G`, or `not G` into an explicit `FsmGuardTerm` expression.
  if g.kind == nnkPrefix and (g[0].eqIdent("!") or g[0].eqIdent("not")):
    result = newCall(bindSym"!", names.named(g[1], 2, locals))
    result.copyLineInfo(g)
  else:
    result = newCall(bindSym"fefsmGuardTerm", names.named(g, 2, locals))
    result.copyLineInfo(g)

proc namedLabel(
    names: ArrowNames, n: NimNode, locals: openArray[string] = []
): NimNode =
  if n.kind == nnkInfix and n[0].eqIdent("/"):
    result = copyNimNode(n)
    result.add(
      bindSym"/",
      names.namedLabel(n[1], locals),
      names.namedEffectSet(n[2], locals),
    )
  elif n.kind == nnkBracketExpr:
    if n.len < 2:
      error("empty guard list `[]` is not allowed", n)
    var hasNeg = false
    for guard in n[1 ..^ 1]:
      if guard.kind == nnkPrefix and (guard[0].eqIdent("!") or guard[0].eqIdent("not")):
        hasNeg = true
    if hasNeg:
      result = newCall(bindSym"fefsmGuardLabel", names.named(n[0], 1, locals))
      result.copyLineInfo(n)
      for guard in n[1 ..^ 1]:
        result.add(names.namedGuardTerm(guard, locals))
    else:
      result = newCall(bindSym"[]", names.named(n[0], 1, locals))
      result.copyLineInfo(n)
      for guard in n[1 ..^ 1]:
        result.add(names.named(guard, 2, locals))
  else:
    result = names.named(n, 1, locals)

proc namedArrow(
    names: ArrowNames,
    n: NimNode,
    regions: openArray[string],
    locals: openArray[string] = [],
): NimNode =
  var nonRegionLocals: seq[string]
  for loc in locals:
    if not regions.hasName(loc):
      nonRegionLocals.add(loc)
  result = copyNimNode(n)
  if n.isStart:
    let (stNode, fxNode) = names.splitStartSlash(n[1], nonRegionLocals)
    let label = copyNimNode(n[1])
    label.add(bindSym"/", stNode, fxNode)
    result.add(bindSym"initial", label)
    return result
  if n[0].eqIdent("-->"):
    let source = n[1]
    if source.kind != nnkInfix or not source[0].eqIdent("--"):
      return n
    let namedSrc = copyNimNode(source)
    namedSrc.add(
      source[0],
      names.named(source[1], 0, locals),
      names.namedLabel(source[2], nonRegionLocals),
    )
    result.add(bindSym"-->", namedSrc, names.named(n[2], 0, nonRegionLocals))
  elif n[0].eqIdent("--"):
    result.add(
      n[0],
      names.named(n[1], 0, locals),
      names.namedLabel(n[2], nonRegionLocals),
    )
  else:
    # `S.entry / {E}`, `S.entry / E1 / E2`, `regionName.entry / E`, `entry(S) / E1 / E2`, `regionEntry[S]("r") / E1 / E2`.
    let (markNode, fxParts) = splitSlash(n)
    var mark: NimNode
    if markNode.kind == nnkDotExpr and markNode[0].kind == nnkIdent and
        regions.hasName($markNode[0]):
      let fn =
        if markNode[1].eqIdent("exit"):
          bindSym"regionExit"
        else:
          bindSym"regionEntry"
      mark = newCall(nnkBracketExpr.newTree(fn, names.types[0]), newLit($markNode[0]))
      mark.copyLineInfo(markNode)
    elif markNode.kind == nnkDotExpr:
      let fn =
        if markNode[1].eqIdent("exit"): bindSym"exit" else: bindSym"entry"
      mark = newCall(fn, names.named(markNode[0], 0, locals))
      mark.copyLineInfo(markNode)
    elif markNode.kind == nnkCall and markNode.len == 2 and markNode[0].kind == nnkBracketExpr:
      # Already `regionEntry[S]("name")` / `regionExit[S]("name")`.
      mark = markNode
    elif markNode.kind == nnkCall and markNode.len == 2 and markNode[1].kind == nnkIdent and
        regions.hasName($markNode[1]):
      let fn =
        if markNode[0].eqIdent("exit"):
          bindSym"regionExit"
        else:
          bindSym"regionEntry"
      mark = newCall(nnkBracketExpr.newTree(fn, names.types[0]), newLit($markNode[1]))
      mark.copyLineInfo(markNode)
    else:
      let fn =
        if markNode[0].eqIdent("exit"): bindSym"exit" else: bindSym"entry"
      mark = newCall(fn, names.named(markNode[1], 0, locals))
      mark.copyLineInfo(markNode)
    var cur = mark
    for fx in fxParts:
      let step = nnkInfix.newTree(bindSym"/", cur, names.namedEffectSet(fx, nonRegionLocals))
      step.copyLineInfo(n)
      cur = step
    return cur

proc guardSetArg(
    names: ArrowNames, node: NimNode, locals: openArray[string] = []
): NimNode =
  ## Turns `exclusive {A, B}`, `exclusive A, B`, or `exhaustive Ready` into a qualified guard set.
  if node.len == 2:
    let arg = node[1]
    if (arg.kind == nnkIdent and not locals.hasName($arg) and names.values[2].hasName($arg)) or
        (arg.kind == nnkDotExpr and arg[1].kind == nnkIdent and names.values[2].hasName($arg[1])):
      result = nnkCurly.newTree(names.named(arg, 2, locals))
      result.copyLineInfo(arg)
      return result
    return names.named(arg, 2, locals)
  result = nnkCurly.newTree()
  result.copyLineInfo(node[1])
  for child in node[1 ..^ 1]:
    result.add(names.named(child, 2, locals))

proc triggerSetArg(
    names: ArrowNames, node: NimNode, startIdx: int, locals: openArray[string] = []
): NimNode =
  if node.len == startIdx + 1:
    let arg = node[startIdx]
    if (arg.kind == nnkIdent and not locals.hasName($arg) and names.values[1].hasName($arg)) or
        (arg.kind == nnkDotExpr and arg[1].kind == nnkIdent and names.values[1].hasName($arg[1])):
      result = nnkCurly.newTree(names.named(arg, 1, locals))
      result.copyLineInfo(arg)
      return result
    return names.named(arg, 1, locals)
  result = nnkCurly.newTree()
  result.copyLineInfo(node[startIdx])
  for child in node[startIdx ..^ 1]:
    result.add(names.named(child, 1, locals))

proc collectPatternNames(pat: NimNode, into: var seq[string]) =
  var sym = pat
  while sym.kind in {nnkPragmaExpr, nnkPostfix}:
    sym = if sym.kind == nnkPragmaExpr: sym[0] else: sym[1]
  case sym.kind
  of nnkIdent:
    if not into.hasName($sym):
      into.add($sym)
  of nnkVarTuple, nnkTupleConstr, nnkPar:
    for ch in sym:
      collectPatternNames(ch, into)
  else:
    discard

proc dropShadowedRegions(regions: var seq[string], shadowed: openArray[string]) =
  var kept: seq[string]
  for r in regions:
    if not shadowed.hasName(r):
      kept.add(r)
  regions = kept

proc collectWhenDecls(n: NimNode, regions, locals: var seq[string]) =
  ## Collects `region`/`let`/`var`/`const` names from `when` branches because
  ## Nim's `when` statement does not introduce a lexical scope.
  case n.kind
  of nnkWhenStmt:
    for br in n:
      if br.kind in {nnkElifBranch, nnkElse} and br.len > 0:
        collectWhenDecls(br[^1], regions, locals)
  of nnkStmtList, nnkStmtListExpr:
    for ch in n:
      if ch.kind in {nnkCommand, nnkCall} and ch.len == 2 and
          ch[0].kind == nnkIdent and ch[0].eqIdent("region") and
          ch[1].kind == nnkExprEqExpr and ch[1][0].kind == nnkIdent:
        let rName = $ch[1][0]
        if not regions.hasName(rName):
          regions.add(rName)
        if not locals.hasName(rName):
          locals.add(rName)
      elif ch.kind in {nnkLetSection, nnkVarSection}:
        var added: seq[string]
        for def in ch:
          if def.kind == nnkIdentDefs:
            for i in 0 ..< def.len - 2:
              collectPatternNames(def[i], added)
          elif def.kind == nnkVarTuple:
            for i in 0 ..< def.len - 1:
              collectPatternNames(def[i], added)
        for nm in added:
          if not locals.hasName(nm):
            locals.add(nm)
        dropShadowedRegions(regions, added)
      elif ch.kind == nnkConstSection:
        var added: seq[string]
        for def in ch:
          if def.kind == nnkConstDef:
            collectPatternNames(def[0], added)
          elif def.kind == nnkVarTuple:
            for i in 0 ..< def.len - 1:
              collectPatternNames(def[i], added)
        for nm in added:
          if not locals.hasName(nm):
            locals.add(nm)
        dropShadowedRegions(regions, added)
      elif ch.kind == nnkWhenStmt:
        collectWhenDecls(ch, regions, locals)
  else:
    discard

proc withoutRegions(locals, regions: openArray[string]): seq[string] =
  for loc in locals:
    if not regions.hasName(loc):
      result.add(loc)

proc rewriteDirective(
    node, machine, placeNode: NimNode,
    names: ArrowNames,
    regions, locals: openArray[string],
): NimNode =
  ## Rewrites a block directive (`region`, `exclusive`, `exhaustive`, `oneOf`,
  ## `implies`, `triggers`, `ambient`) for both `build` and `addText`.
  ## Returns `nil` when `node` is not a recognized directive.
  if node.kind notin {nnkCommand, nnkCall} or node.len < 2 or node[0].kind != nnkIdent:
    return nil
  let head = $node[0]
  let nonReg = withoutRegions(locals, regions)
  let place = if placeNode.isNil: node else: placeNode
  if head.eqIdent("region") and node.len == 2 and node[1].kind == nnkExprEqExpr and
      node[1][0].kind == nnkIdent:
    let rName = $node[1][0]
    let states = names.named(node[1][1], 0, locals)
    let rIdent = ident(rName)
    return newStmtList(
      nnkLetSection.newTree(
        nnkIdentDefs.newTree(rIdent, newEmptyNode(), states)
      ).withPlace(place),
      newCall(bindSym"addRegion", machine, newLit(rName), rIdent).withPlace(place),
    )
  if head.eqIdent("exclusive"):
    return newCall(bindSym"addExclusive", machine, guardSetArg(names, node, nonReg)).withPlace(place)
  if head.eqIdent("exhaustive"):
    return newCall(bindSym"addExhaustive", machine, guardSetArg(names, node, nonReg)).withPlace(place)
  if head.eqIdent("oneOf"):
    return newCall(bindSym"addOneOf", machine, guardSetArg(names, node, nonReg)).withPlace(place)
  if head.eqIdent("implies") and node.len == 3:
    return newCall(
      bindSym"addImplies",
      machine,
      names.named(node[1], 2, nonReg),
      names.named(node[2], 2, nonReg),
    ).withPlace(place)
  if head.eqIdent("triggers") and node.len >= 3:
    return newCall(
      bindSym"setTriggers",
      machine,
      names.named(node[1], 0, locals),
      triggerSetArg(names, node, 2, nonReg),
    ).withPlace(place)
  if head.eqIdent("ambient") and node.len >= 3:
    return newCall(
      bindSym"setAmbient",
      machine,
      names.named(node[1], 0, locals),
      triggerSetArg(names, node, 2, nonReg),
    ).withPlace(place)
  nil

proc addArrows(
    node, machine: NimNode,
    names: ArrowNames,
    regions: seq[string],
    locals: seq[string],
): NimNode =
  if node.isArrow():
    if node.isStart():
      error(
        "`initial` belongs in the `build(initial = ...)` header, not inside the block",
        node,
      )
    result = newCall(bindSym"add", machine, names.namedArrow(node, regions, locals))
    result.copyLineInfo(node)
    return result
  let dir = rewriteDirective(node, machine, nil, names, regions, locals)
  if not dir.isNil:
    return dir
  case node.kind
  of nnkStmtList, nnkStmtListExpr:
    var curRegions = regions
    var curLocals = locals
    result = copyNimNode(node)
    for child in node:
      result.add(addArrows(child, machine, names, curRegions, curLocals))
      if child.kind in {nnkCommand, nnkCall} and child.len == 2 and
          child[0].kind == nnkIdent and child[0].eqIdent("region") and
          child[1].kind == nnkExprEqExpr and child[1][0].kind == nnkIdent:
        let rName = $child[1][0]
        if not curRegions.hasName(rName):
          curRegions.add(rName)
        if not curLocals.hasName(rName):
          curLocals.add(rName)
      elif child.kind in {nnkLetSection, nnkVarSection}:
        var added: seq[string]
        for def in child:
          if def.kind == nnkIdentDefs:
            for i in 0 ..< def.len - 2:
              collectPatternNames(def[i], added)
          elif def.kind == nnkVarTuple:
            for i in 0 ..< def.len - 1:
              collectPatternNames(def[i], added)
        for nm in added:
          if not curLocals.hasName(nm):
            curLocals.add(nm)
        dropShadowedRegions(curRegions, added)
      elif child.kind == nnkConstSection:
        var added: seq[string]
        for def in child:
          if def.kind == nnkConstDef:
            collectPatternNames(def[0], added)
          elif def.kind == nnkVarTuple:
            for i in 0 ..< def.len - 1:
              collectPatternNames(def[i], added)
        for nm in added:
          if not curLocals.hasName(nm):
            curLocals.add(nm)
        dropShadowedRegions(curRegions, added)
      elif child.kind == nnkWhenStmt:
        collectWhenDecls(child, curRegions, curLocals)
  of nnkIfStmt, nnkWhenStmt, nnkTryStmt:
    result = copyNimNode(node)
    for child in node:
      result.add(addArrows(child, machine, names, regions, locals))
  of nnkCaseStmt:
    result = copyNimNode(node)
    if node.len > 0:
      result.add(node[0])
      for i in 1 ..< node.len:
        result.add(addArrows(node[i], machine, names, regions, locals))
  of nnkForStmt:
    var loopVars: seq[string]
    for i in 0 ..< node.len - 2:
      collectPatternNames(node[i], loopVars)
    var bodyLocals = locals
    for v in loopVars:
      if not bodyLocals.hasName(v):
        bodyLocals.add(v)
    var bodyRegions = regions
    dropShadowedRegions(bodyRegions, loopVars)
    result = copyNimNode(node)
    for i, child in node:
      result.add(
        if i == node.len - 1:
          addArrows(child, machine, names, bodyRegions, bodyLocals)
        else:
          child
      )
  of nnkElifBranch, nnkOfBranch, nnkElse, nnkWhileStmt, nnkBlockStmt,
      nnkExceptBranch, nnkFinally:
    result = copyNimNode(node)
    for i, child in node:
      result.add(
        if i == node.len - 1:
          addArrows(child, machine, names, regions, locals)
        else:
          child
      )
  else:
    result = node

proc copyLineInfoDeep(n, info: NimNode) =
  n.copyLineInfo(info)
  for ch in n:
    copyLineInfoDeep(ch, info)

macro addTextOf(m: untyped, M: typedesc, text: static string): untyped =
  let names = arrowNamesOf(M)
  let target = genSym(nskParam, "machine")
  let helper = genSym(nskProc, "addTextHelper")
  var regions, locals: seq[string]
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
    copyLineInfoDeep(stmt, m)
    let dir = rewriteDirective(stmt, target, m, names, regions, locals)
    if not dir.isNil:
      if stmt[0].eqIdent("region") and stmt.len == 2 and stmt[1].kind == nnkExprEqExpr and
          stmt[1][0].kind == nnkIdent:
        let rName = $stmt[1][0]
        if not regions.hasName(rName):
          regions.add(rName)
        if not locals.hasName(rName):
          locals.add(rName)
      body.add(dir)
      continue
    if stmt.isArrow:
      stmt = names.namedArrow(stmt, regions, locals)
    body.add(newCall(bindSym"add", target, stmt).withPlace(m))
  result = quote do:
    block:
      proc `helper`(`target`: var `M`) =
        `body`
      `helper`(`m`)

macro addText*(m: untyped, text: static string): untyped =
  ## Parses lines of arrow notation (as produced by `$m`) and adds them to `m`.
  newCall(bindSym"addTextOf", m, newCall(bindSym"typeof", m), newLit(text))

macro build*(M: typedesc, args: varargs[untyped]): untyped =
  ## Builds a machine of type `M` from a block of arrows, regions, constraints,
  ## trigger contracts, and standard Nim control flow.
  if args.len == 0 or args[^1].kind != nnkStmtList:
    error("`build` requires a block of transitions", M)
  let names = arrowNamesOf(M)
  let machine = genSym(nskVar, "machine")
  let initCall = newCall(bindSym"init", M)
  let callSite = if args.len > 1: args[0] else: M
  initCall.copyLineInfo(callSite)
  var trailingStartFx: NimNode
  var posIdx = 0
  for i in 0 ..< args.len - 1:
    let arg = args[i]
    if arg.kind == nnkExprEqExpr and arg[0].eqIdent("initial") and
        arg[1].kind == nnkInfix and arg[1][0].eqIdent("/"):
      let (stNode, fxNode) = names.splitStartSlash(arg[1])
      initCall.add(nnkExprEqExpr.newTree(arg[0], stNode))
      trailingStartFx = nnkExprEqExpr.newTree(ident"startEffects", fxNode)
    elif arg.kind == nnkExprEqExpr and
        (arg[0].eqIdent("initial") or arg[0].eqIdent("final")):
      initCall.add(nnkExprEqExpr.newTree(arg[0], names.named(arg[1], 0)))
    elif arg.kind == nnkExprEqExpr and arg[0].eqIdent("ambient"):
      initCall.add(nnkExprEqExpr.newTree(arg[0], names.named(arg[1], 1)))
    elif arg.kind == nnkExprEqExpr and arg[0].eqIdent("startEffects"):
      initCall.add(nnkExprEqExpr.newTree(arg[0], names.namedEffectSet(arg[1])))
    elif arg.kind != nnkExprEqExpr:
      case posIdx
      of 0:
        if arg.kind == nnkInfix and arg[0].eqIdent("/"):
          let (stNode, fxNode) = names.splitStartSlash(arg)
          initCall.add(stNode)
          trailingStartFx = nnkExprEqExpr.newTree(ident"startEffects", fxNode)
        else:
          initCall.add(names.named(arg, 0))
      of 1:
        initCall.add(names.named(arg, 0))
      of 2:
        initCall.add(names.named(arg, 1))
      of 3:
        initCall.add(names.namedEffectSet(arg))
      else:
        initCall.add(arg)
    else:
      initCall.add(arg)
    inc posIdx
  if not trailingStartFx.isNil:
    initCall.add(trailingStartFx)
  let body = addArrows(args[^1], machine, names, @[], @[])
  let varSec = nnkVarSection.newTree(
    nnkIdentDefs.newTree(machine, newEmptyNode(), initCall)
  )
  varSec.copyLineInfo(callSite)
  result = nnkBlockStmt.newTree(
    newEmptyNode(), newStmtList(varSec, body, machine)
  )

macro verified*(M: typedesc, args: varargs[untyped]): untyped =
  ## Equivalent to `verified(M.build(...))`: builds and statically verifies a
  ## constant machine at compile time.
  let made = newCall(bindSym"build", M)
  for arg in args:
    made.add(arg)
  newCall(bindSym"verified", made)
