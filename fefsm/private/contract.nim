## The contract of a `machine` block: what the block declares, the parser of
## its directives, and the validation of the names. `fefsm/fsm_declaration`
## emits the code of a machine from a `Contract`.
##
## Invariants:
## * `scan` collects guards from declarations, constraints and arrows in source
##   order. `validate` resolves states and triggers and checks name kinds.
##   An explicit `guards` line sets the enum order. Emission reads the contract.
## * The first error ends the macro, so the order of the checks in a pass is a
##   part of the behavior: it decides which message a wrong block gives.
## * Each error names a node of the block of the user, so the compiler reports
##   it at a line of the user and not at a line of this library.
## * This module binds no symbol of the library. The emission passes own each
##   `bindSym`, so a symbol is bound in the scope of `fsm_declaration`.
## * A fixed machine (`machine name:`) and a parameterized machine
##   (`machine name(params):`) share the directive parser and the validation.
##   They differ in where a directive can stand: the block of a parameterized
##   machine is Nim code with control flow, and `Scope` tracks its names.

import std/[macros, strutils]
import ./nodes
import ./parts

type
  NameKind* = enum
    ## What a name of a machine stands for.
    State = "state"
    Trigger = "trigger"
    Effect = "effect"

  Alias* = object
    ## `const name = {A, B}` or `group name = {A, B}` at the top level.
    name*: string
    value*: NimNode
    kind*: NameKind
    place*: NimNode
    isGroup*: bool

  ConstraintKind* = enum
    ## The guard-constraint directives. The text of a kind is its directive.
    ckExclusive = "exclusive"
    ckExhaustive = "exhaustive"
    ckOneOf = "oneOf"
    ckImplies = "implies"

  ConstraintStmt* = object
    kind*: ConstraintKind
    args*: seq[NimNode]
    place*: NimNode

  TriggerSet = tuple[triggers: NimNode, locals: seq[string]]
    ## A set expression of triggers, and the locals in scope where it stands.

  Contract* = object
    machineName*: string
    parameterized*: bool
    initial*: NimNode
    startEffects*: seq[NimNode]
    final*, ambient*, ambientLine*: NimNode
    ambientRaw: seq[tuple[line: NimNode, inControlFlow: bool, locals: seq[string]]]
      ## Each `ambient` line as written. `validate` tells the machine-wide form
      ## (`ambient`) from the per-state form (`ambientDecls`).
    ambientDecls*: seq[tuple[states, triggers: NimNode, locals: seq[string]]]
    extraStates: seq[NimNode]
    effects*: seq[NimNode]
    guardsLine*: NimNode
    declaredGuards*: seq[string]
    guardSites: seq[NimNode] ## First occurrence of each guard in source order.
    triggerDecls*: seq[tuple[state, triggers: NimNode, locals: seq[string]]]
    extraTriggerSets: seq[TriggerSet]
      ## The trigger sets of `triggers` lines whose state is a local.
    topTriggerStates: seq[string]
    aliases*: seq[Alias]
    groups*: seq[Alias]
    condGroups*: seq[tuple[name: string, value, place: NimNode, locals: seq[string]]]
      ## Groups that a parameterized machine declares inside control flow.
    constraints*: seq[ConstraintStmt]
    arrows*: seq[NimNode]
    states*, triggers*, guards*: seq[string]
    triggerSets: seq[TriggerSet]
      ## Every trigger set of the block, for the two checks of `validate`.

func article(kind: NameKind): string =
  if kind == Effect: "an " & $kind else: "a " & $kind

proc aliasIndex*(c: Contract, name: string): int =
  for i, alias in c.aliases:
    if alias.name.eqIdent(name):
      return i
  -1

# --- Set expressions ------------------------------------------------------------

const setSyntaxText = "set expressions support braces, aliases, and `+`, `-`, `*`"

proc leavesWithPlace(
    c: Contract,
    n: NimNode,
    into: var seq[(NimNode, NimNode)],
    path: seq[string] = @[],
    locals: openArray[string] = [],
    place: NimNode = nil,
    includeSubtracted = true,
) =
  ## Adds each name of the set expression `n` to `into`, with the node for an
  ## error about the name: the name itself, or the use of the alias that holds
  ## it. `path` holds the aliases that are open, to find a cycle. Without
  ## `includeSubtracted`, the right operand of `-` and both operands of `*`
  ## are left out, because they declare no name.
  let errorPlace = if place.isNil: n else: place
  case n.kind
  of nnkIdent:
    let i = c.aliasIndex($n)
    if i >= 0:
      if path.hasName(c.aliases[i].name):
        error("cyclic alias reference in set expression", errorPlace)
      c.leavesWithPlace(
        c.aliases[i].value, into, path & c.aliases[i].name, locals, errorPlace,
        includeSubtracted,
      )
    elif locals.hasName($n):
      return
    else:
      into.add((n, errorPlace))
  of nnkCurly:
    for child in n:
      c.leavesWithPlace(child, into, path, locals, place, includeSubtracted)
  of nnkPar:
    c.leavesWithPlace(n[0], into, path, locals, place, includeSubtracted)
  of nnkInfix:
    if $n[0] notin ["+", "-", "*"]:
      error(setSyntaxText, errorPlace)
    if includeSubtracted or $n[0] != "*":
      c.leavesWithPlace(n[1], into, path, locals, place, includeSubtracted)
      if includeSubtracted or $n[0] != "-":
        c.leavesWithPlace(n[2], into, path, locals, place, includeSubtracted)
  else:
    error(setSyntaxText, errorPlace)

proc leaves(
    c: Contract,
    n: NimNode,
    locals: openArray[string] = [],
    includeSubtracted = true,
): seq[NimNode] =
  ## The names of the set expression `n` (see `leavesWithPlace`).
  var pairs: seq[(NimNode, NimNode)]
  c.leavesWithPlace(n, pairs, locals = locals, includeSubtracted = includeSubtracted)
  for (leaf, _) in pairs:
    result.add(leaf)

proc aliasesOf(c: Contract, n: NimNode, into: var seq[int]) =
  ## Adds the index of each alias that the set expression `n` names directly.
  case n.kind
  of nnkIdent:
    let i = c.aliasIndex($n)
    if i >= 0 and i notin into:
      into.add(i)
  of nnkCurly, nnkPar:
    for child in n:
      c.aliasesOf(child, into)
  of nnkInfix:
    c.aliasesOf(n[1], into)
    c.aliasesOf(n[2], into)
  else:
    discard

proc aliasOrder*(c: Contract): seq[int] =
  ## The aliases in an order in which each one comes after the aliases that
  ## its value names.
  var done = newSeq[bool](c.aliases.len)
  var order: seq[int]
  proc visit(i: int) =
    if done[i]:
      return
    done[i] = true
    var used: seq[int]
    c.aliasesOf(c.aliases[i].value, used)
    for j in used:
      visit(j)
    order.add(i)

  for i in 0 ..< c.aliases.len:
    visit(i)
  order

proc asSet*(c: Contract, n: NimNode): NimNode =
  ## `{Name}` for a single name that is no alias, and `n` for each other node.
  if n.kind == nnkIdent and c.aliasIndex($n) < 0:
    result = nnkCurly.newTree(n)
    result.copyLineInfo(n)
  else:
    result = n

proc setOf*(line: NimNode, first: int, message: string): NimNode =
  ## The arguments of the directive `line` from index `first` on as one set:
  ## the one argument as it is, or a set of the names of a list.
  if line.len == first + 1:
    return line[first]
  result = nnkCurly.newTree()
  result.copyLineInfo(line[first])
  for name in line[first ..^ 1]:
    if name.kind != nnkIdent:
      error(message, name)
    result.add(name)

proc once(given, line: NimNode) =
  if not given.isNil:
    error("duplicate `" & $line[0] & "` declaration", line)

proc kindOf(c: Contract, name: string): (bool, NameKind) =
  ## Whether `name` is a name of the machine, and of which kind.
  if c.states.hasName(name):
    return (true, State)
  if c.triggers.hasName(name):
    return (true, Trigger)
  for effect in c.effects:
    if effect.eqIdent(name):
      return (true, Effect)
  (false, State)

proc expect*(
    c: Contract, n: NimNode, kind: NameKind, locals: openArray[string] = []
) =
  ## Stops with an error unless each name of the set expression `n` is a name
  ## of `kind` of the machine.
  var names: seq[(NimNode, NimNode)]
  c.leavesWithPlace(n, names, locals = locals)
  for (name, place) in names:
    let (known, found) = c.kindOf($name)
    if not known:
      let where =
        case kind
        of State: "`initial`, `final`, `states`, `group`, or `triggers`"
        of Trigger: "`triggers` or `ambient`"
        of Effect: "`effects`"
      error(
        "`" & $name & "` is not " & kind.article & " of `" & c.machineName &
          "` (declare " & $kind & "s in " & where & ")",
        place,
      )
    if found != kind:
      error(
        "`" & $name & "` is " & found.article & " of `" & c.machineName &
          "`, expected " & kind.article,
        place,
      )

proc qualify*(
    c: Contract, n: NimNode, prefix: NimNode, locals: openArray[string] = []
): NimNode =
  ## Qualifies each name of `n` that is no local and no alias as `Prefix.Name`.
  let unqualified = @locals
  qualifiedBy(
    n,
    prefix,
    proc(name: string): bool {.raises: [].} =
      not unqualified.hasName(name) and c.aliasIndex(name) < 0,
  )

proc qualifySetExpr*(
    c: Contract,
    n: NimNode,
    prefix: NimNode,
    locals: openArray[string] = [],
    groups: openArray[string] = [],
): NimNode =
  ## Qualifies a set expression so `{alias, State}` becomes `alias + {Prefix.State}`
  ## and `alias + State` becomes `alias + {Prefix.State}`.
  template isSetName(node: NimNode): bool =
    # An alias or a group in scope: a name that is a set by itself.
    node.kind == nnkIdent and (c.aliasIndex($node) >= 0 or groups.hasName($node))

  case n.kind
  of nnkIdent:
    if n.isSetName or locals.hasName($n):
      return n
    result = nnkCurly.newTree(newDotExpr(prefix, ident($n)).withPlace(n))
    result.copyLineInfo(n)
  of nnkPar:
    result = copyNimNode(n)
    result.add(c.qualifySetExpr(n[0], prefix, locals, groups))
  of nnkInfix:
    if $n[0] in ["+", "-", "*"]:
      result = copyNimNode(n)
      result.add(
        n[0],
        c.qualifySetExpr(n[1], prefix, locals, groups),
        c.qualifySetExpr(n[2], prefix, locals, groups),
      )
    else:
      result = c.qualify(n, prefix, locals)
  of nnkCurly:
    template isNestedSet(element: NimNode): bool =
      element.isSetName or element.kind in {nnkCurly, nnkInfix, nnkPar}

    var hasNestedSet = false
    for element in n:
      if element.isNestedSet:
        hasNestedSet = true
        break
    if not hasNestedSet:
      return c.qualify(n, prefix, locals)
    # A set literal cannot hold a set, so the literal becomes a sum: each run
    # of plain names is one literal, and each nested set is one operand.
    var sum: NimNode
    var plain = nnkCurly.newTree()
    plain.copyLineInfo(n)
    template flushPlain() =
      if plain.len > 0:
        sum =
          if sum.isNil: plain
          else: nnkInfix.newTree(ident"+", sum, plain)
        plain = nnkCurly.newTree()
        plain.copyLineInfo(n)

    for element in n:
      if element.isNestedSet:
        flushPlain()
        let operand = c.qualifySetExpr(element, prefix, locals, groups)
        sum =
          if sum.isNil: operand
          else: nnkInfix.newTree(ident"+", sum, operand)
      else:
        plain.add(c.qualify(element, prefix, locals))
    flushPlain()
    result = if sum.isNil: plain else: sum
    result.copyLineInfo(n)
  else:
    result = c.qualify(n, prefix, locals)

proc guardNameOf*(guard: NimNode): (NimNode, bool) =
  ## Unwraps `G` or `!G` into `(identNode, isNegated)`.
  const message = "a guard must be an identifier, e.g. `[Ready]` or `[!Ready]`"
  refuseNotGuard(guard)
  if guard.kind == nnkPrefix and guard[0].eqIdent("!"):
    if guard[1].kind != nnkIdent:
      error(message, guard[1])
    (guard[1], true)
  elif guard.kind == nnkIdent:
    (guard, false)
  else:
    error(message, guard)

func isDynamicEffectNode*(n: NimNode): bool =
  ## True when the effect operand `n` is Nim code that computes effects (a
  ## call, a field, an `if` expression), and not a set of effect names.
  var at = n
  while at.kind in {nnkPar, nnkStmtListExpr} and at.len == 1:
    at = at[0]
  case at.kind
  of nnkCall, nnkCommand, nnkDotExpr, nnkBracketExpr, nnkIfExpr, nnkIfStmt,
      nnkWhenStmt, nnkCaseStmt, nnkStmtListExpr:
    true
  of nnkInfix:
    at.len == 3 and (isDynamicEffectNode(at[1]) or isDynamicEffectNode(at[2]))
  else:
    false

proc qualifyCallEffects*(
    c: Contract, n: NimNode, effectType: NimNode, locals: openArray[string] = []
): NimNode =
  ## Qualifies declared effect names inside arbitrary Nim call/expression ASTs
  ## in parameterized `machine` builders without rewriting callee function names.
  var effectNames: seq[string]
  for effect in c.effects:
    effectNames.add($effect)
  proc walk(node: NimNode, shadowed: seq[string]): NimNode =
    case node.kind
    of nnkIdent:
      if not shadowed.hasName($node) and c.aliasIndex($node) < 0 and
          effectNames.hasName($node):
        result = newDotExpr(effectType, ident($node)).withPlace(node)
      else:
        result = node.copyNimNode
    of nnkDotExpr:
      result = copyNimNode(node)
      result.add(walk(node[0], shadowed), node[1])
    of nnkExprEqExpr, nnkExprColonExpr:
      result = copyNimNode(node)
      result.add(node[0], walk(node[1], shadowed))
    of nnkIdentDefs:
      result = copyNimNode(node)
      for i in 0 ..< node.len:
        if i < node.len - 2:
          result.add(node[i])
        else:
          result.add(walk(node[i], shadowed))
    of nnkLambda, nnkDo:
      # The parameters of a lambda hide effect names in its body.
      var inner = shadowed
      if node.len > 3 and node[3].kind == nnkFormalParams:
        for i in 1 ..< node[3].len:
          let defs = node[3][i]
          if defs.kind == nnkIdentDefs:
            for j in 0 ..< defs.len - 2:
              if defs[j].kind == nnkIdent:
                inner.addName($defs[j])
      result = copyNimNode(node)
      for i in 0 ..< node.len:
        result.add(walk(node[i], inner))
    of nnkCall, nnkCommand:
      result = copyNimNode(node)
      if node.len > 0:
        if node[0].kind == nnkDotExpr:
          var callee = copyNimNode(node[0])
          callee.add(walk(node[0][0], shadowed), node[0][1])
          result.add(callee)
        else:
          result.add(node[0])
        for i in 1 ..< node.len:
          result.add(walk(node[i], shadowed))
    else:
      result = copyNimNode(node)
      for child in node:
        result.add(walk(child, shadowed))

  walk(n, @locals)

# --- Directives -----------------------------------------------------------------

proc parseGuardConstraint*(line: NimNode, kind: ConstraintKind): ConstraintStmt =
  ## Reads `exclusive`, `exhaustive`, `oneOf` or `implies` with its guards.
  let head = $kind
  if kind == ckImplies:
    if line.len != 3 or line[1].kind != nnkIdent or line[2].kind != nnkIdent:
      error("`implies` requires two guard names, e.g. `implies IsAdmin, HasAuth`", line)
    return ConstraintStmt(kind: kind, args: @[line[1], line[2]], place: line)
  let guardSet =
    setOf(line, 1, "`" & head & "` takes a set or list of guards, e.g. `" & head & " A, B`")
  var names: seq[NimNode]
  var seenNames: seq[string]
  proc collectGuards(n: NimNode) =
    case n.kind
    of nnkIdent:
      if seenNames.hasName($n):
        error("duplicate guard `" & $n & "` in `" & head & "`", n)
      seenNames.add($n)
      names.add(n)
    of nnkCurly, nnkPar:
      for child in n:
        collectGuards(child)
    else:
      error("`" & head & "` requires guard names, e.g. `" & head & " {A, B}`", n)

  collectGuards(guardSet)
  if kind == ckExhaustive and names.len < 1:
    error("`exhaustive` requires at least one guard", line)
  if kind != ckExhaustive and names.len < 2:
    error("`" & head & "` requires at least two guards", line)
  ConstraintStmt(kind: kind, args: names, place: line)

proc parseFormalParams*(head: NimNode, retType: NimNode): (NimNode, seq[string]) =
  ## Converts `fetch(cache, retry: bool, retries = 3)` into `nnkFormalParams`
  ## and returns the list of parameter names.
  var formalParams = nnkFormalParams.newTree(retType)
  var paramNames: seq[string]
  var pending: seq[NimNode]
  for arg in head[1 ..^ 1]:
    case arg.kind
    of nnkIdent:
      pending.add(arg)
      paramNames.add($arg)
    of nnkExprColonExpr:
      if arg[0].kind != nnkIdent:
        error("parameter name must be an identifier, got `" & arg[0].repr & "`", arg[0])
      pending.add(arg[0])
      paramNames.add($arg[0])
      var def = nnkIdentDefs.newTree()
      for param in pending:
        def.add(param)
      if arg[1].kind == nnkExprEqExpr:
        def.add(arg[1][0], arg[1][1])
      else:
        def.add(arg[1], newEmptyNode())
      formalParams.add(def)
      pending.setLen(0)
    of nnkExprEqExpr:
      if arg[0].kind != nnkIdent:
        error("parameter name must be an identifier, got `" & arg[0].repr & "`", arg[0])
      if pending.len > 0:
        error("parameter missing type annotation before `" & arg.repr & "`", arg)
      paramNames.add($arg[0])
      formalParams.add(nnkIdentDefs.newTree(arg[0], newEmptyNode(), arg[1]))
    else:
      error("invalid parameter `" & arg.repr & "` in parameterized machine header", arg)
  if pending.len > 0:
    error("parameter `" & $pending[0] & "` requires a type annotation", pending[0])
  (formalParams, paramNames)

proc checkNoLocalRef(n: NimNode, head: string, locals: openArray[string]) =
  ## Stops with an error when the set expression `n` of directive `head` names
  ## a local. Such a directive declares names of the machine at compile time.
  case n.kind
  of nnkIdent:
    if locals.hasName($n):
      error(
        "`" & $n & "` is a local variable or parameter and cannot be used in `" & head & "`",
        n,
      )
  of nnkCurly, nnkPar:
    for child in n:
      checkNoLocalRef(child, head, locals)
  of nnkInfix:
    checkNoLocalRef(n[1], head, locals)
    checkNoLocalRef(n[2], head, locals)
  else:
    discard

func directiveHead*(rawHead: string): string =
  ## The head of a contract directive in the one form that every pass matches.
  ## The letter case of the head does not matter, so `Group busy = {A}` is the
  ## `group` directive in the parser and in each scope tracker alike.
  if rawHead.eqIdent("oneOf"): "oneOf"
  else: rawHead.toLowerAscii

func constraintKindOf*(head: string, kind: var ConstraintKind): bool =
  ## True, with `kind`, when `head` (as `directiveHead` gives it) is the head
  ## of a guard-constraint directive.
  for known in ConstraintKind:
    if head == $known:
      kind = known
      return true
  false

func isGroupDirective(line: NimNode): bool =
  ## True for `group name = {States}`, with the head as `directiveHead` reads it.
  line.kind == nnkCommand and line[0].kind == nnkIdent and
    directiveHead($line[0]) == "group" and line.len == 2 and
    line[1].kind == nnkExprEqExpr and line[1][0].kind == nnkIdent

proc scanInitial(c: var Contract, line: NimNode, locals: openArray[string]) =
  let hasEffects =
    line.len == 2 and line[1].kind == nnkInfix and line[1][0].eqIdent("/")
  let (state, effects) =
    if hasEffects:
      splitSlash(line[1])
    elif line.len == 2:
      (line[1], newSeq[NimNode]())
    else:
      (line, newSeq[NimNode]())
  if line.len != 2 or state.kind != nnkIdent:
    error(
      "`initial` takes one state (e.g. `initial Idle` or `initial Idle / {Setup}`)",
      line,
    )
  once(c.initial, line)
  if c.parameterized:
    checkNoLocalRef(state, "initial", locals)
    for effect in effects:
      checkNoLocalRef(effect, "initial", locals)
  c.initial = state
  c.startEffects = effects

proc scanGroup(
    c: var Contract,
    line: NimNode,
    inControlFlow: bool,
    locals: openArray[string],
    branchGroups: var seq[string],
) =
  if line.len != 2 or line[1].kind != nnkExprEqExpr or line[1][0].kind != nnkIdent:
    refuseGroupSyntax(line)
  let name = $line[1][0]
  if branchGroups.hasName(name):
    error("duplicate alias or group `" & name & "`", line[1][0])
  branchGroups.add(name)
  let group = Alias(
    name: name, value: line[1][1], kind: State, place: line[1][0], isGroup: true
  )
  if not c.parameterized or not inControlFlow:
    if c.parameterized:
      checkNoLocalRef(group.value, "group", locals)
    c.aliases.add(group)
    c.groups.add(group)
  else:
    c.condGroups.add((name, line[1][1], line[1][0], @locals))

proc scanTriggers(
    c: var Contract, line: NimNode, inControlFlow: bool, locals: openArray[string]
) =
  if line.len < 3 or line[1].kind != nnkIdent:
    error(
      "`triggers` syntax is `triggers State, {A, B}` or `triggers State, A, B`",
      line,
    )
  if not inControlFlow:
    if c.topTriggerStates.hasName($line[1]):
      error("duplicate `triggers` declaration for state `" & $line[1] & "`", line)
    c.topTriggerStates.add($line[1])
  let triggers = setOf(
    line, 2, "`triggers` takes a state and a set or list of triggers"
  )
  if c.parameterized and locals.hasName($line[1]):
    c.extraTriggerSets.add((triggers, @locals))
  else:
    c.triggerDecls.add((line[1], triggers, @locals))

proc collectGuard(c: var Contract, guard: NimNode) =
  if not c.guards.hasName($guard):
    c.guards.add($guard)
    c.guardSites.add(guard)

proc scanDirective(
    c: var Contract,
    line: NimNode,
    inControlFlow = false,
    locals: openArray[string] = [],
    branchGroups: var seq[string],
): bool =
  ## Parses a single `machine` contract directive (`initial`, `final`, `states`,
  ## `ambient`, `effects`, `guards`, `group`, `triggers`, guard constraints).
  ## Returns `true` if `line` was consumed as a directive. `branchGroups`
  ## holds the groups that the enclosing branch declared so far, to refuse a
  ## second one of the same name.
  if line.kind != nnkCommand or line[0].kind != nnkIdent:
    return false
  refuseRegion(line)
  let rawHead = $line[0]
  let head = directiveHead(rawHead)
  if inControlFlow and head in ["initial", "final", "states", "effects", "guards"]:
    error(
      "`" & rawHead & "` must be declared at the top level of `machine`, not inside control flow",
      line,
    )
  var constraintKind: ConstraintKind
  if constraintKindOf(head, constraintKind):
    let constraint = parseGuardConstraint(line, constraintKind)
    for guard in constraint.args:
      if c.parameterized:
        checkNoLocalRef(guard, head, locals)
      c.collectGuard(guard)
    if not c.parameterized:
      c.constraints.add(constraint)
    return true
  case head
  of "initial":
    c.scanInitial(line, locals)
  of "final":
    once(c.final, line)
    c.final = setOf(line, 1, "`final` takes state names, e.g. `final Done, Failed`")
    if c.parameterized:
      checkNoLocalRef(c.final, "final", locals)
  of "states":
    for state in line[1 ..^ 1]:
      if state.kind != nnkIdent:
        error("`states` takes state names, e.g. `states Idle, Busy`", state)
      c.extraStates.add(state)
  of "ambient":
    if inControlFlow and line.len < 3:
      error(
        "machine-wide `ambient` must be declared at the top level of `machine`; use `ambient State, {Triggers}` inside control flow",
        line,
      )
    c.ambientRaw.add((line, inControlFlow, @locals))
  of "effects":
    for effect in line[1 ..^ 1]:
      if effect.kind != nnkIdent:
        error("`effects` takes effect names, e.g. `effects Beep, Flash`", effect)
      for known in c.effects:
        if known.eqIdent(effect):
          error("duplicate effect `" & $effect & "`", effect)
      c.effects.add(effect)
  of "guards":
    once(c.guardsLine, line)
    c.guardsLine = line
    for guard in line[1 ..^ 1]:
      if guard.kind != nnkIdent:
        error("`guards` takes guard names, e.g. `guards HasKey, Strong`", guard)
      if c.declaredGuards.hasName($guard):
        error("duplicate guard `" & $guard & "`", guard)
      c.declaredGuards.add($guard)
      c.collectGuard(guard)
  of "group":
    c.scanGroup(line, inControlFlow, locals, branchGroups)
  of "triggers":
    c.scanTriggers(line, inControlFlow, locals)
  else:
    return false
  true

# --- Names in scope in the block of a parameterized machine -------------------

proc bindStmt*(scope: var Scope, stmt: NimNode, localConsts: bool) =
  ## Adds to `scope` what one statement of a block declares for the statements
  ## after it. A `const` section declares locals only with `localConsts`: at
  ## the top level of the block it declares aliases, which `scan` collects.
  case stmt.kind
  of nnkLetSection, nnkVarSection:
    scope.bindSection(stmt)
  of nnkConstSection:
    if localConsts:
      scope.bindSection(stmt)
  of nnkCommand:
    if isGroupDirective(stmt):
      scope.bindGroup($stmt[1][0])
  of nnkWhenStmt:
    for inner in branchStmts(stmt):
      scope.bindStmt(inner, localConsts = true)
  else:
    discard

# --- Pass 1: scan -----------------------------------------------------------------

proc scanLabelGuards(c: var Contract, label: NimNode, locals: openArray[string]) =
  ## Collects the guards that the label of a transition names.
  if label.kind == nnkInfix and label[0].eqIdent("/"):
    c.scanLabelGuards(label[1], locals)
  elif label.kind == nnkBracketExpr:
    if label.len < 2:
      error("empty guard list `[]` is not allowed", label)
    for guard in label[1 ..^ 1]:
      let (name, _) = guardNameOf(guard)
      if not locals.hasName($name):
        c.collectGuard(name)

proc scanArrowGuards(c: var Contract, arrow: NimNode, locals: openArray[string]) =
  ## Collects the guards of `From -- Label --> To` or `From -- Label`.
  if arrow.kind != nnkInfix:
    return
  if arrow[0].eqIdent("-->") and arrow[1].kind == nnkInfix and arrow[1][0].eqIdent("--"):
    c.scanLabelGuards(arrow[1][2], locals)
  elif arrow[0].eqIdent("--"):
    c.scanLabelGuards(arrow[2], locals)

proc addConstAliases(c: var Contract, section: NimNode) =
  ## Reads a `const` section of the top level as aliases.
  for def in section:
    if def.kind == nnkCommentStmt:
      continue
    if def.kind != nnkConstDef or def[0].kind != nnkIdent:
      error("alias syntax is `const name = {A, B}`", def)
    c.aliases.add(Alias(name: $def[0], value: def[2], place: def[0]))

proc scanFixed(c: var Contract, body: NimNode) =
  ## The block of a fixed machine is a list of directives, aliases and arrows.
  var topGroups: seq[string]
  for line in body:
    if line.kind == nnkCommentStmt:
      continue
    if c.scanDirective(line, branchGroups = topGroups):
      continue
    if line.kind == nnkConstSection:
      c.addConstAliases(line)
    else:
      c.scanArrowGuards(line, [])
      c.arrows.add(line)

proc scanParameterized(c: var Contract, n: NimNode, inControlFlow: bool, scope: Scope) =
  ## The block of a parameterized machine is Nim code. This walk finds the
  ## directives and the guards of the arrows in it. `scope.locals` are the
  ## locals so far, and `scope.groups` the groups that the enclosing branch
  ## declared (see `scanDirective`). A local hides no group here.
  case n.kind
  of nnkCommentStmt:
    discard
  of nnkStmtList, nnkStmtListExpr:
    var inner = scope
    for stmt in n:
      case stmt.kind
      of nnkLetSection, nnkVarSection:
        for name in sectionNames(stmt):
          inner.locals.addName(name)
      of nnkConstSection:
        if not inControlFlow:
          c.addConstAliases(stmt)
        else:
          for name in sectionNames(stmt):
            inner.locals.addName(name)
      of nnkCommand:
        discard c.scanDirective(stmt, inControlFlow, inner.locals, inner.groups)
        if inControlFlow and isGroupDirective(stmt):
          inner.locals.addName($stmt[1][0])
      of nnkWhenStmt:
        c.scanParameterized(stmt, inControlFlow, inner)
        inner.bindStmt(stmt, localConsts = true)
      else:
        c.scanParameterized(stmt, inControlFlow, inner)
  of nnkForStmt:
    var inner = scope
    for name in loopNames(n):
      inner.locals.addName(name)
    if n.len >= 1:
      c.scanParameterized(n[^1], inControlFlow = true, inner)
  of nnkIfStmt, nnkWhenStmt, nnkCaseStmt, nnkTryStmt:
    let first = if n.kind == nnkCaseStmt: 1 else: 0
    for i in first ..< n.len:
      c.scanParameterized(n[i], inControlFlow = true, scope)
  of nnkElifBranch, nnkOfBranch, nnkElse, nnkWhileStmt, nnkBlockStmt,
      nnkExceptBranch, nnkFinally:
    if n.len >= 1:
      c.scanParameterized(n[^1], inControlFlow = true, scope)
  of nnkInfix:
    c.scanArrowGuards(n, scope.locals)
  else:
    for child in n:
      c.scanParameterized(child, inControlFlow, scope)

proc scan*(c: var Contract, body: NimNode, paramLocals: seq[string]) =
  ## Pass 1: collects every declaration of the block `body` into `c`.
  if c.parameterized:
    c.scanParameterized(body, inControlFlow = false, Scope(locals: paramLocals))
  else:
    c.scanFixed(body)

# --- Pass 2: validate ---------------------------------------------------------------

proc checkSingleStates(c: Contract, body: NimNode) =
  ## `initial`, `states` and `triggers` each take a state, not an alias.
  if c.initial.isNil:
    error("machine requires an `initial` state (e.g. `initial Idle`)", body)
  for state in c.extraStates:
    let i = c.aliasIndex($state)
    if i >= 0:
      error(
        "alias/group `" & c.aliases[i].name & "` collides with state `" & $state & "`",
        c.aliases[i].place,
      )
  if c.aliasIndex($c.initial) >= 0:
    error("`" & $c.initial & "` is an alias/group; `initial` requires a single state", c.initial)
  for (state, _, _) in c.triggerDecls:
    if c.aliasIndex($state) >= 0:
      error("`" & $state & "` is an alias/group; `triggers` requires a single state", state)

proc collectStates(c: var Contract) =
  ## The states are the names that `initial`, `states`, `triggers`, `final`
  ## and the groups declare, in this order.
  c.states.addName($c.initial)
  for state in c.extraStates:
    c.states.addName($state)
  for (state, _, _) in c.triggerDecls:
    c.states.addName($state)
  if not c.final.isNil:
    for state in c.leaves(c.final, includeSubtracted = false):
      c.states.addName($state)
  for group in c.groups:
    if c.leaves(group.value, includeSubtracted = true).len == 0:
      error("group `" & group.name & "` must contain at least one state", group.value)
    for state in c.leaves(group.value, includeSubtracted = false):
      c.states.addName($state)
  for group in c.condGroups:
    if c.aliasIndex(group.name) >= 0:
      error(
        "duplicate alias or group `" & group.name & "` in `" & c.machineName & "`",
        group.place,
      )
    if group.value.kind == nnkCurly and group.value.len == 0:
      error("group `" & group.name & "` must contain at least one state", group.value)
    for state in c.leaves(group.value, locals = group.locals, includeSubtracted = false):
      c.states.addName($state)

proc isAmbientStateTarget(c: Contract, n: NimNode): bool =
  ## True when the first argument of `ambient A, B` is a state or a set of
  ## states, so the line is the per-state form.
  if n.kind != nnkIdent:
    return true
  if c.states.hasName($n):
    return true
  let i = c.aliasIndex($n)
  if i >= 0:
    if c.aliases[i].isGroup:
      return true
    let names = c.leaves(c.aliases[i].value, includeSubtracted = false)
    if names.len > 0:
      for name in names:
        if not c.states.hasName($name):
          return false
      return true
  false

proc classifyAmbient(c: var Contract) =
  ## Tells the two forms of `ambient` apart: `ambient Stop, Reset` for the
  ## whole machine, and `ambient State, {Triggers}` for the given states. The
  ## states of the second form are states of the machine.
  for (line, inControlFlow, locals) in c.ambientRaw:
    let perState =
      if inControlFlow:
        true
      elif line.len == 2:
        false
      elif line[1].kind != nnkIdent or line[2].kind != nnkIdent:
        true
      else:
        c.isAmbientStateTarget(line[1])
    if perState:
      let states = line[1]
      let triggers = setOf(
        line, 2, "`ambient` takes state(s) and triggers, e.g. `ambient Idle, {Cancel}` or `ambient Idle, {}`"
      )
      for state in c.leaves(states, locals = locals, includeSubtracted = false):
        c.states.addName($state)
      c.ambientDecls.add((states, triggers, locals))
    else:
      once(c.ambient, line)
      c.ambientLine = line
      c.ambient = setOf(line, 1, "`ambient` takes trigger names, e.g. `ambient Stop, Reset`")
      if c.parameterized:
        checkNoLocalRef(c.ambient, "ambient", locals)

proc collectTriggers(c: var Contract) =
  ## The triggers are the names of every trigger set of the block.
  if not c.ambient.isNil:
    c.triggerSets.add((c.ambient, @[]))
  for (_, triggers, locals) in c.ambientDecls:
    c.triggerSets.add((triggers, locals))
  for (_, triggers, locals) in c.triggerDecls:
    c.triggerSets.add((triggers, locals))
  for item in c.extraTriggerSets:
    c.triggerSets.add(item)
  for (triggers, locals) in c.triggerSets:
    var used: seq[int]
    c.aliasesOf(triggers, used)
    for i in used:
      if c.aliases[i].isGroup:
        error(
          "`" & c.aliases[i].name & "` is a state group and cannot be used as a trigger",
          triggers,
        )
    for trigger in c.leaves(triggers, locals = locals, includeSubtracted = false):
      if c.states.hasName($trigger):
        error("`" & $trigger & "` is already declared as a state, cannot also be a trigger", trigger)
      c.triggers.addName($trigger)

proc checkSetOperands(c: Contract) =
  ## Validates any subtracted operands (`all - {Typo}`) in final, group,
  ## triggers and ambient: they declare no name, so each must be a known one.
  if not c.final.isNil:
    c.expect(c.final, State)
  for group in c.groups:
    c.expect(group.value, State)
  for group in c.condGroups:
    c.expect(group.value, State, group.locals)
  for (states, _, locals) in c.ambientDecls:
    c.expect(states, State, locals)
  for (triggers, locals) in c.triggerSets:
    c.expect(triggers, Trigger, locals)

proc checkNameKinds(c: var Contract, body: NimNode) =
  ## A name has one kind: an effect or a guard is no state and no trigger, and
  ## an alias holds names of one kind. Sets the kind of each alias.
  for effect in c.effects:
    if c.states.hasName($effect) or c.triggers.hasName($effect):
      error("`" & $effect & "` is already a state or trigger, cannot also be an effect", effect)

  var allGuards = c.declaredGuards
  for guard in c.guards:
    allGuards.addName(guard)
  for guard in allGuards:
    if c.states.hasName(guard) or c.triggers.hasName(guard):
      for site in c.guardSites:
        if site.eqIdent(guard):
          # Keep the block location for callers that match it. Include the
          # exact guard location even when compiler hints are disabled.
          var location = site.lineInfoObj
          inc location.column # AST columns start at zero, compiler messages at one.
          error(
            "`" & guard & "` is already a state or trigger, cannot also be a guard" &
              "\n  first guard occurrence at " & $location,
            body,
          )
    for effect in c.effects:
      if effect.eqIdent(guard):
        error("`" & guard & "` is already an effect, cannot also be a guard", effect)

  for alias in c.aliases.mitems:
    let names = c.leaves(alias.value)
    if names.len == 0:
      error("alias `" & alias.name & "` must contain at least one name", alias.value)
    for j, name in names:
      let (known, kind) = c.kindOf($name)
      if not known:
        error("`" & $name & "` is not a state, trigger, or effect of `" & c.machineName & "`", name)
      if alias.isGroup and kind != State:
        error("group `" & alias.name & "` can only contain states, found `" & $name & "`", name)
      if j == 0:
        alias.kind = kind
      elif kind != alias.kind:
        error(
          "`" & $name & "` is " & kind.article & ", but alias `" & alias.name &
            "` contains " & $alias.kind & "s",
          name,
        )

proc checkFreeName(
    c: Contract, name: string, place: NimNode, paramLocals, generatedNames: seq[string]
) =
  ## The name of an alias or of a group is no other name of the machine.
  template collides(what: string) =
    error("alias/group `" & name & "` collides with " & what, place)

  if c.states.hasName(name):
    collides("state `" & name & "`")
  if c.triggers.hasName(name):
    collides("trigger `" & name & "`")
  for effect in c.effects:
    if effect.eqIdent(name):
      collides("effect `" & $effect & "`")
  if c.guards.hasName(name):
    collides("guard `" & name & "`")
  if c.parameterized and paramLocals.hasName(name):
    collides("parameter `" & name & "`")
  if generatedNames.hasName(name):
    collides("generated type or machine name")

proc validate*(
    c: var Contract, body: NimNode, paramLocals, generatedNames: seq[string]
) =
  ## Pass 2: checks the contract and fills `states`, `triggers` and the kind
  ## of each alias. `generatedNames` are the names of the machine and of the
  ## types that `machine` generates for it.
  c.checkSingleStates(body)
  c.collectStates()
  c.classifyAmbient()
  c.collectTriggers()
  c.checkSetOperands()
  c.checkNameKinds(body)
  if c.triggers.len == 0:
    error(
      "machine `" & c.machineName &
        "` must declare at least one trigger via `triggers` or `ambient`",
      body,
    )
  for effect in c.startEffects:
    if not (c.parameterized and isDynamicEffectNode(effect)):
      c.expect(effect, Effect)
  for i, alias in c.aliases:
    for j in 0 ..< i:
      if c.aliases[j].name.eqIdent(alias.name):
        error(
          "duplicate alias or group `" & alias.name & "` in `" & c.machineName & "`",
          alias.place,
        )
    c.checkFreeName(alias.name, alias.place, paramLocals, generatedNames)
  for group in c.condGroups:
    c.checkFreeName(group.name, group.place, paramLocals, generatedNames)
