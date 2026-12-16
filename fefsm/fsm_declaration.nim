## Declarative `machine` macro for both fixed and parameterized state machines.
##
## A fixed machine generates pure enums (`NameState`, `NameTrigger`, optional
## `NameGuard` and `NameEffect`), `NameMachine`, `notation(...)`, exported
## aliases/regions, and a compile-time-verified constant `name`:
##
## ```nim
## machine turnstile:
##   initial Locked
##   effects Alarm, Thanks
##
##   Locked -- Coin / {Thanks} --> Unlocked
##   Locked -- Push / {Alarm} --> Locked
##   Unlocked -- Coin / {Thanks} --> Unlocked
##   Unlocked -- Push --> Locked
##
##   triggers Locked, {Coin, Push}
##   triggers Unlocked, {Coin, Push}
## ```
##
## A parameterized machine (`machine fetch(cache, retry: bool):`) runs through
## the exact same contract parser and validator, generating the same pure enums
## and `FetchMachine` type plus a builder `func fetch*(...): FetchMachine` so
## ordinary Nim `if`/`case`/`for`/`let`/`var` can construct variants cleanly.

import std/[macros, strutils]
import ./[fsm_core, fsm_uml, fsm_verification]
import ./private/[parts, uml_internal]

type
  Kind = enum
    State = "state"
    Trigger = "trigger"
    Effect = "effect"

  Alias = object
    name: string
    value: NimNode
    kind: Kind
    place: NimNode
    isRegion: bool

  ConstraintStmt = object
    kind: string # "exclusive", "exhaustive", "oneOf", "implies"
    args: seq[NimNode]
    place: NimNode

  Contract = object
    parameterized: bool
    initial: NimNode
    startEffects: seq[NimNode]
    final, ambient, ambientLine: NimNode
    ambientRaw: seq[tuple[line: NimNode, inControlFlow: bool, locals: seq[string]]]
    ambientDecls: seq[tuple[states, trigs: NimNode, locals: seq[string]]]
    extraStates: seq[NimNode]
    effects: seq[NimNode]
    guardsLine: NimNode
    declaredGuards: seq[string]
    triggerDecls: seq[tuple[state, trigs: NimNode, locals: seq[string]]]
    extraTriggerSets: seq[tuple[trigs: NimNode, locals: seq[string]]]
    topTriggerStates: seq[string]
    aliases: seq[Alias]
    regions: seq[Alias]
    condRegions: seq[tuple[name: string, value, place: NimNode, locals: seq[string]]]
    constraints: seq[ConstraintStmt]
    arrows: seq[NimNode]
    states, triggers, guards: seq[string]

func article(kind: Kind): string =
  if kind == Effect: "an " & $kind else: "a " & $kind

proc addName(names: var seq[string], name: string) =
  if not names.hasName(name):
    names.add(name)

proc aliasIndex(c: Contract, name: string): int =
  for i, alias in c.aliases:
    if alias.name.eqIdent(name):
      return i
  -1

proc collectDeclPattern(pat: NimNode, into: var seq[string]) =
  var sym = pat
  while sym.kind in {nnkPragmaExpr, nnkPostfix}:
    sym = if sym.kind == nnkPragmaExpr: sym[0] else: sym[1]
  case sym.kind
  of nnkIdent:
    into.addName($sym)
  of nnkVarTuple, nnkTupleConstr, nnkPar:
    for ch in sym:
      collectDeclPattern(ch, into)
  else:
    discard

proc leavesWithSite(
    c: Contract,
    n: NimNode,
    into: var seq[(NimNode, NimNode)],
    path: seq[string] = @[],
    localVars: openArray[string] = [],
    site: NimNode = nil,
    includeSubtracted = true,
) =
  case n.kind
  of nnkIdent:
    let i = c.aliasIndex($n)
    if i >= 0:
      if path.hasName(c.aliases[i].name):
        error("cyclic alias reference in set expression", if site.isNil: n else: site)
      let useSite = if site.isNil: n else: site
      c.leavesWithSite(
        c.aliases[i].value, into, path & c.aliases[i].name, localVars, useSite, includeSubtracted
      )
    elif localVars.hasName($n):
      return
    else:
      into.add((n, if site.isNil: n else: site))
  of nnkCurly:
    for child in n:
      c.leavesWithSite(child, into, path, localVars, site, includeSubtracted)
  of nnkPar:
    c.leavesWithSite(n[0], into, path, localVars, site, includeSubtracted)
  of nnkInfix:
    if $n[0] notin ["+", "-", "*"]:
      error("set expressions support braces, aliases, and `+`, `-`, `*`", if site.isNil: n else: site)
    if includeSubtracted or $n[0] != "*":
      c.leavesWithSite(n[1], into, path, localVars, site, includeSubtracted)
      if includeSubtracted or $n[0] != "-":
        c.leavesWithSite(n[2], into, path, localVars, site, includeSubtracted)
  else:
    error("set expressions support braces, aliases, and `+`, `-`, `*`", if site.isNil: n else: site)

proc leaves(
    c: Contract,
    n: NimNode,
    into: var seq[NimNode],
    path: seq[string] = @[],
    localVars: openArray[string] = [],
    includeSubtracted = true,
) =
  var pairs: seq[(NimNode, NimNode)]
  c.leavesWithSite(n, pairs, path, localVars, includeSubtracted = includeSubtracted)
  for (leaf, _) in pairs:
    into.add(leaf)

proc aliasesOf(c: Contract, n: NimNode, into: var seq[int]) =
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

proc aliasOrder(c: Contract): seq[int] =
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

proc asSet(c: Contract, n: NimNode): NimNode =
  if n.kind == nnkIdent and c.aliasIndex($n) < 0:
    result = nnkCurly.newTree(n)
    result.copyLineInfo(n)
  else:
    result = n

proc setOf(line: NimNode, first: int, message: string): NimNode =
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

proc kindOf(c: Contract, name: string): (bool, Kind) =
  if c.states.hasName(name):
    return (true, State)
  if c.triggers.hasName(name):
    return (true, Trigger)
  for effect in c.effects:
    if effect.eqIdent(name):
      return (true, Effect)
  (false, State)

proc expect(
    c: Contract,
    n: NimNode,
    kind: Kind,
    machineName: string,
    localVars: openArray[string] = [],
) =
  var names: seq[(NimNode, NimNode)]
  c.leavesWithSite(n, names, localVars = localVars)
  for (name, site) in names:
    let (known, found) = c.kindOf($name)
    if not known:
      let where =
        case kind
        of State: "`initial`, `final`, `states`, `region`, or `triggers`"
        of Trigger: "`triggers` or `ambient`"
        of Effect: "`effects`"
      error(
        "`" & $name & "` is not " & kind.article & " of `" & machineName &
          "` (declare " & $kind & "s in " & where & ")",
        site,
      )
    if found != kind:
      error(
        "`" & $name & "` is " & found.article & " of `" & machineName &
          "`, expected " & kind.article,
        site,
      )

proc qualify(
    c: Contract, n: NimNode, prefix: NimNode, localVars: openArray[string] = []
): NimNode =
  let shadowed = @localVars
  qualifiedBy(
    n,
    prefix,
    proc(name: string): bool {.raises: [].} =
      not shadowed.hasName(name) and c.aliasIndex(name) < 0,
  )

proc qualifySetExpr(
    c: Contract,
    n: NimNode,
    prefix: NimNode,
    localVars: openArray[string] = [],
    activeRegions: openArray[string] = [],
): NimNode =
  ## Qualifies a set expression so `{alias, State}` becomes `alias + {Prefix.State}`
  ## and `alias + State` becomes `alias + {Prefix.State}`.
  case n.kind
  of nnkIdent:
    if c.aliasIndex($n) >= 0 or activeRegions.hasName($n) or localVars.hasName($n):
      return n
    result = nnkCurly.newTree(newDotExpr(prefix, ident($n)).withPlace(n))
    result.copyLineInfo(n)
  of nnkPar:
    result = copyNimNode(n)
    result.add(c.qualifySetExpr(n[0], prefix, localVars, activeRegions))
  of nnkInfix:
    if $n[0] in ["+", "-", "*"]:
      result = copyNimNode(n)
      result.add(
        n[0],
        c.qualifySetExpr(n[1], prefix, localVars, activeRegions),
        c.qualifySetExpr(n[2], prefix, localVars, activeRegions),
      )
    else:
      result = c.qualify(n, prefix, localVars)
  of nnkCurly:
    var hasNestedSet = false
    for ch in n:
      if (ch.kind == nnkIdent and (c.aliasIndex($ch) >= 0 or activeRegions.hasName($ch))) or
          ch.kind in {nnkCurly, nnkInfix, nnkPar}:
        hasNestedSet = true
        break
    if not hasNestedSet:
      return c.qualify(n, prefix, localVars)
    var acc: NimNode
    var plain = nnkCurly.newTree()
    plain.copyLineInfo(n)
    template flushPlain() =
      if plain.len > 0:
        acc =
          if acc.isNil: plain
          else: nnkInfix.newTree(ident"+", acc, plain)
        plain = nnkCurly.newTree()
        plain.copyLineInfo(n)
    for ch in n:
      if (ch.kind == nnkIdent and (c.aliasIndex($ch) >= 0 or activeRegions.hasName($ch))) or
          ch.kind in {nnkCurly, nnkInfix, nnkPar}:
        flushPlain()
        let part = c.qualifySetExpr(ch, prefix, localVars, activeRegions)
        acc =
          if acc.isNil: part
          else: nnkInfix.newTree(ident"+", acc, part)
      else:
        plain.add(c.qualify(ch, prefix, localVars))
    flushPlain()
    result = if acc.isNil: plain else: acc
    result.copyLineInfo(n)
  else:
    result = c.qualify(n, prefix, localVars)

proc qualifyEffects(
    c: Contract, n: NimNode, effectType: NimNode, localVars: openArray[string] = []
): NimNode =
  if n.kind == nnkCurly and n.len == 0:
    result = nnkCall.newTree(
      nnkBracketExpr.newTree(bindSym"set", effectType), nnkCurly.newTree()
    )
    result.copyLineInfo(n)
    return result
  c.qualifySetExpr(n, effectType, localVars)

proc guardNameOf(g: NimNode): (NimNode, bool) =
  ## Unwraps `G`, `!G`, or `not G` into `(identNode, isNegated)`.
  if g.kind == nnkPrefix and (g[0].eqIdent("!") or g[0].eqIdent("not")):
    if g[1].kind != nnkIdent:
      error("a guard must be an identifier, e.g. `[Ready]` or `[!Ready]`", g[1])
    (g[1], true)
  elif g.kind == nnkIdent:
    (g, false)
  else:
    error("a guard must be an identifier, e.g. `[Ready]` or `[!Ready]`", g)

func slashRoot(n: NimNode): NimNode =
  result = n
  while result.kind == nnkInfix and result[0].eqIdent("/"):
    result = result[1]

func splitSlash(n: NimNode): tuple[root: NimNode, rhs: seq[NimNode]] =
  var rev: seq[NimNode]
  var cur = n
  while cur.kind == nnkInfix and cur[0].eqIdent("/"):
    rev.add(cur[2])
    cur = cur[1]
  result.root = cur
  for i in countdown(rev.high, 0):
    result.rhs.add(rev[i])

func isDynamicEffectNode(n: NimNode): bool =
  var cur = n
  while cur.kind in {nnkPar, nnkStmtListExpr} and cur.len == 1:
    cur = cur[0]
  case cur.kind
  of nnkCall, nnkCommand, nnkDotExpr, nnkBracketExpr, nnkIfExpr, nnkIfStmt,
      nnkWhenStmt, nnkCaseStmt, nnkStmtListExpr:
    true
  of nnkInfix:
    cur.len == 3 and (isDynamicEffectNode(cur[1]) or isDynamicEffectNode(cur[2]))
  else:
    false

proc qualifyCallEffects(
    c: Contract, n: NimNode, effectType: NimNode, localVars: openArray[string] = []
): NimNode =
  ## Qualifies declared effect names inside arbitrary Nim call/expression ASTs
  ## in parameterized `machine` builders without rewriting callee function names.
  var fxNames: seq[string]
  for e in c.effects:
    fxNames.add($e)
  let baseShadowed = @localVars
  proc walk(node: NimNode, shadowed: seq[string]): NimNode =
    case node.kind
    of nnkIdent:
      if not shadowed.hasName($node) and c.aliasIndex($node) < 0 and fxNames.hasName($node):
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
      var innerShadowed = shadowed
      if node.len > 3 and node[3].kind == nnkFormalParams:
        for i in 1 ..< node[3].len:
          let defs = node[3][i]
          if defs.kind == nnkIdentDefs:
            for j in 0 ..< defs.len - 2:
              if defs[j].kind == nnkIdent:
                innerShadowed.addName($defs[j])
      result = copyNimNode(node)
      for i in 0 ..< node.len:
        result.add(walk(node[i], innerShadowed))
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
      for ch in node:
        result.add(walk(ch, shadowed))
  walk(n, baseShadowed)

proc labelOf(
    c: var Contract,
    n: NimNode,
    machineName: string,
    trigger, guard, effect: NimNode,
    localVars: openArray[string] = [],
): NimNode =
  if n.kind == nnkInfix and n[0].eqIdent("/"):
    let isDynamicEffectExpr = c.parameterized and isDynamicEffectNode(n[2])
    if not isDynamicEffectExpr:
      c.expect(n[2], Effect, machineName, localVars)
    result = copyNimNode(n)
    result.add(
      bindSym"/",
      c.labelOf(n[1], machineName, trigger, guard, effect, localVars),
      if isDynamicEffectExpr:
        c.qualifyCallEffects(n[2], effect, localVars)
      else:
        c.qualifyEffects(n[2], effect, localVars),
    )
  elif n.kind == nnkBracketExpr:
    if n.len < 2:
      error("empty guard list `[]` is not allowed", n)
    c.expect(n[0], Trigger, machineName, localVars)
    var hasNeg = false
    for g in n[1 ..^ 1]:
      let (_, neg) = guardNameOf(g)
      if neg:
        hasNeg = true
    let trigExpr =
      if n[0].kind == nnkIdent and c.aliasIndex($n[0]) < 0:
        c.qualify(n[0], trigger, localVars)
      else:
        c.qualifySetExpr(n[0], trigger, localVars)
    result =
      if hasNeg:
        newCall(bindSym"fefsmGuardLabel", trigExpr)
      else:
        newCall(bindSym"[]", trigExpr)
    result.copyLineInfo(n)
    for g in n[1 ..^ 1]:
      let (gIdent, neg) = guardNameOf(g)
      let q =
        if localVars.hasName($gIdent):
          gIdent
        else:
          if not c.guardsLine.isNil and not c.declaredGuards.hasName($gIdent):
            error(
              "`" & $gIdent & "` is not declared in `guards` of `" & machineName & "`",
              gIdent,
            )
          c.guards.addName($gIdent)
          let dotted = newDotExpr(guard, ident($gIdent))
          dotted.copyLineInfo(gIdent)
          dotted
      if hasNeg:
        if neg:
          let negNode = newCall(bindSym"!", q)
          negNode.copyLineInfo(g)
          result.add(negNode)
        else:
          let posNode = newCall(bindSym"fefsmGuardTerm", q)
          posNode.copyLineInfo(g)
          result.add(posNode)
      else:
        result.add(q)
  else:
    c.expect(n, Trigger, machineName, localVars)
    result =
      if n.kind == nnkIdent and c.aliasIndex($n) < 0:
        c.qualify(n, trigger, localVars)
      else:
        c.qualifySetExpr(n, trigger, localVars)

proc arrowOf(
    c: var Contract,
    n: NimNode,
    machineName: string,
    state, trigger, guard, effect: NimNode,
    localVars: openArray[string] = [],
    activeRegions: openArray[string] = [],
    shadowedLocals: openArray[string] = [],
): NimNode =
  if n.kind == nnkInfix and n[0].eqIdent("-->"):
    let lhs = n[1]
    if lhs.kind != nnkInfix or not lhs[0].eqIdent("--"):
      error("expected transition syntax `From -- Trigger --> To`", n)
    c.expect(lhs[1], State, machineName, localVars)
    if n[2].kind != nnkIdent or activeRegions.hasName($n[2]) or
        (c.aliasIndex($n[2]) >= 0 and not shadowedLocals.hasName($n[2])):
      error("transition target must be a single state", n[2])
    if not localVars.hasName($n[2]):
      c.expect(n[2], State, machineName, localVars)
    let srcExpr =
      if lhs[1].kind == nnkIdent and
          (shadowedLocals.hasName($lhs[1]) or (c.aliasIndex($lhs[1]) < 0 and not activeRegions.hasName($lhs[1]))):
        c.qualify(lhs[1], state, localVars)
      else:
        c.qualifySetExpr(lhs[1], state, localVars, activeRegions)
    let tgtExpr = c.qualify(n[2], state, localVars)
    let source = copyNimNode(lhs)
    source.add(
      lhs[0], srcExpr, c.labelOf(lhs[2], machineName, trigger, guard, effect, localVars)
    )
    result = copyNimNode(n)
    result.add(bindSym"-->", source, tgtExpr)
  elif n.kind == nnkInfix and n[0].eqIdent("--"):
    c.expect(n[1], State, machineName, localVars)
    let srcExpr =
      if n[1].kind == nnkIdent and
          (shadowedLocals.hasName($n[1]) or (c.aliasIndex($n[1]) < 0 and not activeRegions.hasName($n[1]))):
        c.qualify(n[1], state, localVars)
      else:
        c.qualifySetExpr(n[1], state, localVars, activeRegions)
    result = copyNimNode(n)
    result.add(n[0], srcExpr, c.labelOf(n[2], machineName, trigger, guard, effect, localVars))
  elif n.kind == nnkInfix and n[0].eqIdent("/") and slashRoot(n).kind == nnkDotExpr and
      (slashRoot(n)[1].eqIdent("entry") or slashRoot(n)[1].eqIdent("exit")):
    let (markNode, fxParts) = splitSlash(n)
    var mark: NimNode
    if markNode[0].kind == nnkIdent and activeRegions.hasName($markNode[0]):
      let rName = $markNode[0]
      let fn =
        if markNode[1].eqIdent("exit"):
          bindSym"regionExit"
        else:
          bindSym"regionEntry"
      mark = newCall(nnkBracketExpr.newTree(fn, state), newLit(rName))
      mark.copyLineInfo(markNode)
    else:
      c.expect(markNode[0], State, machineName, localVars)
      let targetExpr =
        if markNode[0].kind == nnkIdent and
            (shadowedLocals.hasName($markNode[0]) or c.aliasIndex($markNode[0]) < 0):
          c.qualify(markNode[0], state, localVars)
        else:
          c.qualifySetExpr(markNode[0], state, localVars, activeRegions)
      mark = newCall(
        if markNode[1].eqIdent("exit"): bindSym"exit" else: bindSym"entry",
        targetExpr,
      )
      mark.copyLineInfo(markNode)
    var cur = mark
    for fx in fxParts:
      let isDyn = c.parameterized and isDynamicEffectNode(fx)
      if not isDyn:
        c.expect(fx, Effect, machineName, localVars)
      let qFx =
        if isDyn: c.qualifyCallEffects(fx, effect, localVars)
        else: c.qualifyEffects(fx, effect, localVars)
      let step = nnkInfix.newTree(bindSym"/", cur, qFx)
      step.copyLineInfo(n)
      cur = step
    return cur
  else:
    error(
      "expected `initial`, `final`, `states`, `ambient`, `triggers`, `effects`, `guards`, `region`, `exclusive`, `exhaustive`, `oneOf`, `implies`, `const`, a transition, or state/region effects",
      n,
    )

proc enumDef(
    name: string,
    values: openArray[string],
    regionNames: openArray[string] = [],
    withRegionMeta = false,
): NimNode =
  let body = nnkEnumTy.newTree(newEmptyNode())
  for value in values:
    body.add(ident(value))
  let pragmas = nnkPragma.newTree(ident"pure")
  if withRegionMeta:
    pragmas.add(
      nnkExprColonExpr.newTree(bindSym"fefsmRegions", newLit(regionNames.join("\n")))
    )
  nnkTypeDef.newTree(
    nnkPragmaExpr.newTree(postfix(ident(name), "*"), pragmas),
    newEmptyNode(),
    body,
  )

proc asType(t: NimNode): NimNode =
  if t.kind == nnkSym:
    nnkBracketExpr.newTree(bindSym"typedesc", t)
  else:
    t

proc parseGuardConstraint(line: NimNode, kind: string): ConstraintStmt =
  if kind == "implies":
    if line.len != 3 or line[1].kind != nnkIdent or line[2].kind != nnkIdent:
      error("`implies` requires two guard names, e.g. `implies IsAdmin, HasAuth`", line)
    return ConstraintStmt(kind: kind, args: @[line[1], line[2]], place: line)
  let guardSet =
    setOf(line, 1, "`" & kind & "` takes a set or list of guards, e.g. `" & kind & " A, B`")
  var names: seq[NimNode]
  var seenNames: seq[string]
  proc collectGuards(n: NimNode) =
    case n.kind
    of nnkIdent:
      if seenNames.hasName($n):
        error("duplicate guard `" & $n & "` in `" & kind & "`", n)
      seenNames.add($n)
      names.add(n)
    of nnkCurly, nnkPar:
      for ch in n:
        collectGuards(ch)
    else:
      error("`" & kind & "` requires guard names, e.g. `" & kind & " {A, B}`", n)
  collectGuards(guardSet)
  if kind == "exhaustive" and names.len < 1:
    error("`exhaustive` requires at least one guard", line)
  if kind != "exhaustive" and names.len < 2:
    error("`" & kind & "` requires at least two guards", line)
  ConstraintStmt(kind: kind, args: names, place: line)

proc checkAndBuildConstraint(
    c: var Contract, cs: ConstraintStmt, machineName: string, guardType: NimNode, machineVar: NimNode
): NimNode =
  for g in cs.args:
    if not c.guardsLine.isNil and not c.declaredGuards.hasName($g):
      error(
        "`" & $g & "` is not declared in `guards` of `" & machineName & "`",
        g,
      )
    c.guards.addName($g)
  if cs.kind == "implies":
    if cs.args[0].eqIdent(cs.args[1]):
      error("`implies` requires two distinct guards", cs.place)
    return newCall(
      bindSym"addImplies",
      machineVar,
      newDotExpr(guardType, ident($cs.args[0])).withPlace(cs.args[0]),
      newDotExpr(guardType, ident($cs.args[1])).withPlace(cs.args[1]),
    ).withPlace(cs.place)
  let curly = nnkCurly.newTree()
  for g in cs.args:
    curly.add(newDotExpr(guardType, ident($g)).withPlace(g))
  let fn =
    case cs.kind
    of "exclusive": bindSym"addExclusive"
    of "exhaustive": bindSym"addExhaustive"
    of "oneOf": bindSym"addOneOf"
    else: bindSym"addExclusive"
  newCall(fn, machineVar, curly).withPlace(cs.place)

proc parseFormalParams(head: NimNode, retType: NimNode): (NimNode, seq[string]) =
  ## Converts `fetch(cache, retry: bool, retries = 3)` into `nnkFormalParams`
  ## and returns the list of parameter names.
  var fp = nnkFormalParams.newTree(retType)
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
      for p in pending:
        def.add(p)
      if arg[1].kind == nnkExprEqExpr:
        def.add(arg[1][0], arg[1][1])
      else:
        def.add(arg[1], newEmptyNode())
      fp.add(def)
      pending.setLen(0)
    of nnkExprEqExpr:
      if arg[0].kind != nnkIdent:
        error("parameter name must be an identifier, got `" & arg[0].repr & "`", arg[0])
      if pending.len > 0:
        error("parameter missing type annotation before `" & arg.repr & "`", arg)
      paramNames.add($arg[0])
      fp.add(nnkIdentDefs.newTree(arg[0], newEmptyNode(), arg[1]))
    else:
      error("invalid parameter `" & arg.repr & "` in parameterized machine header", arg)
  if pending.len > 0:
    error("parameter `" & $pending[0] & "` requires a type annotation", pending[0])
  (fp, paramNames)

proc checkNoLocalRef(n: NimNode, head: string, scopeLocals: openArray[string]) =
  case n.kind
  of nnkIdent:
    if scopeLocals.hasName($n):
      error(
        "`" & $n & "` is a local variable or parameter and cannot be used in `" & head & "`",
        n,
      )
  of nnkCurly, nnkPar:
    for ch in n:
      checkNoLocalRef(ch, head, scopeLocals)
  of nnkInfix:
    checkNoLocalRef(n[1], head, scopeLocals)
    checkNoLocalRef(n[2], head, scopeLocals)
  else:
    discard

proc scanDirective(
    c: var Contract,
    line: NimNode,
    parameterized: bool,
    inControlFlow = false,
    scopeLocals: openArray[string] = [],
    branchRegions: var seq[string],
): bool =
  ## Parses a single `machine` contract directive (`initial`, `final`, `states`,
  ## `ambient`, `effects`, `guards`, `region`, `triggers`, guard constraints).
  ## Returns `true` if `line` was consumed as a directive.
  if line.kind != nnkCommand or line[0].kind != nnkIdent:
    return false
  let rawHead = $line[0]
  let head =
    if rawHead.eqIdent("oneOf"): "oneOf"
    else: rawHead.toLowerAscii
  if inControlFlow and head in ["initial", "final", "states", "effects", "guards"]:
    error(
      "`" & rawHead & "` must be declared at the top level of `machine`, not inside control flow",
      line,
    )
  case head
  of "initial":
    let start =
      line.len == 2 and line[1].kind == nnkInfix and line[1][0].eqIdent("/")
    let (startRoot, startParts) =
      if start:
        splitSlash(line[1])
      elif line.len == 2:
        (line[1], newSeq[NimNode]())
      else:
        (line, newSeq[NimNode]())
    if line.len != 2 or startRoot.kind != nnkIdent:
      error(
        "`initial` takes one state (e.g. `initial Idle` or `initial Idle / {Setup}`)",
        line,
      )
    once(c.initial, line)
    if parameterized:
      checkNoLocalRef(startRoot, "initial", scopeLocals)
      for part in startParts:
        checkNoLocalRef(part, "initial", scopeLocals)
    c.initial = startRoot
    c.startEffects = startParts
    true
  of "final":
    once(c.final, line)
    c.final = setOf(line, 1, "`final` takes state names, e.g. `final Done, Failed`")
    if parameterized:
      checkNoLocalRef(c.final, "final", scopeLocals)
    true
  of "states":
    for st in line[1 ..^ 1]:
      if st.kind != nnkIdent:
        error("`states` takes state names, e.g. `states Idle, Busy`", st)
      c.extraStates.add(st)
    true
  of "ambient":
    if inControlFlow and line.len < 3:
      error(
        "machine-wide `ambient` must be declared at the top level of `machine`; use `ambient State, {Triggers}` inside control flow",
        line,
      )
    c.ambientRaw.add((line, inControlFlow, @scopeLocals))
    true
  of "effects":
    for effect in line[1 ..^ 1]:
      if effect.kind != nnkIdent:
        error("`effects` takes effect names, e.g. `effects Beep, Flash`", effect)
      for known in c.effects:
        if known.eqIdent(effect):
          error("duplicate effect `" & $effect & "`", effect)
      c.effects.add(effect)
    true
  of "guards":
    once(c.guardsLine, line)
    c.guardsLine = line
    for guard in line[1 ..^ 1]:
      if guard.kind != nnkIdent:
        error("`guards` takes guard names, e.g. `guards HasKey, Strong`", guard)
      if c.declaredGuards.hasName($guard):
        error("duplicate guard `" & $guard & "`", guard)
      c.declaredGuards.add($guard)
    true
  of "region":
    if line.len != 2 or line[1].kind != nnkExprEqExpr or line[1][0].kind != nnkIdent:
      error("`region` syntax is `region name = {StateA, StateB}`", line)
    let rName = $line[1][0]
    if branchRegions.hasName(rName):
      error("duplicate alias or region `" & rName & "`", line[1][0])
    branchRegions.add(rName)
    let r = Alias(
      name: rName,
      value: line[1][1],
      kind: State,
      place: line[1][0],
      isRegion: true,
    )
    if not parameterized or not inControlFlow:
      if parameterized:
        checkNoLocalRef(r.value, "region", scopeLocals)
      c.aliases.add(r)
      c.regions.add(r)
    else:
      c.condRegions.add((rName, line[1][1], line[1][0], @scopeLocals))
    true
  of "exclusive", "exhaustive", "oneOf", "implies":
    let cs = parseGuardConstraint(line, head)
    if parameterized:
      for g in cs.args:
        checkNoLocalRef(g, head, scopeLocals)
        c.guards.addName($g)
    else:
      for g in cs.args:
        c.guards.addName($g)
      c.constraints.add(cs)
    true
  of "triggers":
    if line.len < 3 or line[1].kind != nnkIdent:
      error(
        "`triggers` syntax is `triggers State, {A, B}` or `triggers State, A, B`",
        line,
      )
    if not inControlFlow:
      if c.topTriggerStates.hasName($line[1]):
        error("duplicate `triggers` declaration for state `" & $line[1] & "`", line)
      c.topTriggerStates.add($line[1])
    let trigs = setOf(
      line, 2, "`triggers` takes a state and a set or list of triggers"
    )
    if parameterized and scopeLocals.hasName($line[1]):
      c.extraTriggerSets.add((trigs, @scopeLocals))
    else:
      c.triggerDecls.add((line[1], trigs, @scopeLocals))
    true
  else:
    false

proc dropNames(list: var seq[string], drop: openArray[string]) =
  var kept: seq[string]
  for item in list:
    if not drop.hasName(item):
      kept.add(item)
  list = kept

proc collectWhenDecls(
    n: NimNode, locals: var seq[string], regions: var seq[string], shadowed: var seq[string]
) =
  for br in n:
    let body =
      if br.kind in {nnkElifBranch, nnkElse} and br.len >= 1: br[^1]
      else: continue
    let stmts = if body.kind == nnkStmtList: body else: newStmtList(body)
    for ch in stmts:
      case ch.kind
      of nnkLetSection, nnkVarSection:
        var added: seq[string]
        for def in ch:
          if def.kind == nnkIdentDefs:
            for i in 0 ..< def.len - 2:
              collectDeclPattern(def[i], added)
          elif def.kind == nnkVarTuple:
            for i in 0 ..< def.len - 1:
              collectDeclPattern(def[i], added)
        for nm in added:
          locals.addName(nm)
          shadowed.addName(nm)
        dropNames(regions, added)
      of nnkConstSection:
        var added: seq[string]
        for def in ch:
          if def.kind == nnkConstDef:
            collectDeclPattern(def[0], added)
        for nm in added:
          locals.addName(nm)
          shadowed.addName(nm)
        dropNames(regions, added)
      of nnkCommand:
        if ch[0].kind == nnkIdent and ch[0].eqIdent("region") and
            ch.len == 2 and ch[1].kind == nnkExprEqExpr and ch[1][0].kind == nnkIdent:
          let rName = $ch[1][0]
          regions.addName(rName)
          locals.addName(rName)
          dropNames(shadowed, [rName])
      of nnkWhenStmt:
        collectWhenDecls(ch, locals, regions, shadowed)
      else:
        discard

proc collectWhenDecls(
    n: NimNode, locals: var seq[string], regions: var seq[string]
) =
  var ignored: seq[string]
  collectWhenDecls(n, locals, regions, ignored)

proc buildMachine(name, head, body: NimNode, parameterized: bool): NimNode =
  if name.kind != nnkIdent:
    error("machine syntax is `machine name:` or `machine name(param: Type):`", head)
  let machineName = $name
  if machineName[0] notin {'a' .. 'z'}:
    error(
      "machine names must start with a lowercase letter (e.g. `send`); generated types are capitalized",
      name,
    )
  let prefix = machineName[0].toUpperAscii & machineName[1 .. ^1]

  var formalParams: NimNode
  var paramLocals: seq[string]
  if parameterized:
    (formalParams, paramLocals) = parseFormalParams(head, ident(prefix & "Machine"))

  var c: Contract
  c.parameterized = parameterized

  proc scanLabelGuards(lbl: NimNode, scopeLocals: openArray[string]) =
    if lbl.kind == nnkInfix and lbl[0].eqIdent("/"):
      scanLabelGuards(lbl[1], scopeLocals)
    elif lbl.kind == nnkBracketExpr:
      if lbl.len < 2:
        error("empty guard list `[]` is not allowed", lbl)
      for g in lbl[1 ..^ 1]:
        let (gIdent, _) = guardNameOf(g)
        if not scopeLocals.hasName($gIdent):
          c.guards.addName($gIdent)

  # Pass 1: Collect all contract declarations using the single shared directive parser.
  if not parameterized:
    var topRegions: seq[string]
    for line in body:
      if line.kind == nnkCommentStmt:
        continue
      if c.scanDirective(line, parameterized = false, inControlFlow = false, branchRegions = topRegions):
        continue
      if line.kind == nnkConstSection:
        for def in line:
          if def.kind == nnkCommentStmt:
            continue
          if def.kind != nnkConstDef or def[0].kind != nnkIdent:
            error("alias syntax is `const name = {A, B}`", def)
          c.aliases.add(Alias(name: $def[0], value: def[2], place: def[0]))
      else:
        if line.kind == nnkInfix and line[0].eqIdent("-->") and line[1].kind == nnkInfix and line[1][0].eqIdent("--"):
          scanLabelGuards(line[1][2], [])
        elif line.kind == nnkInfix and line[0].eqIdent("--"):
          scanLabelGuards(line[2], [])
        c.arrows.add(line)
  else:
    proc scan(
        n: NimNode,
        inControlFlow: bool,
        scopeLocals: seq[string],
        branchRegions: seq[string],
    ) =
      case n.kind
      of nnkCommentStmt:
        discard
      of nnkStmtList, nnkStmtListExpr:
        var curLocals = scopeLocals
        var curRegions = branchRegions
        for ch in n:
          case ch.kind
          of nnkLetSection, nnkVarSection:
            for def in ch:
              if def.kind == nnkIdentDefs:
                for i in 0 ..< def.len - 2:
                  collectDeclPattern(def[i], curLocals)
              elif def.kind == nnkVarTuple:
                for i in 0 ..< def.len - 1:
                  collectDeclPattern(def[i], curLocals)
          of nnkConstSection:
            if not inControlFlow:
              for def in ch:
                if def.kind == nnkCommentStmt:
                  continue
                if def.kind != nnkConstDef or def[0].kind != nnkIdent:
                  error("alias syntax is `const name = {A, B}`", def)
                c.aliases.add(Alias(name: $def[0], value: def[2], place: def[0]))
            else:
              for def in ch:
                if def.kind == nnkConstDef:
                  collectDeclPattern(def[0], curLocals)
          of nnkCommand:
            discard c.scanDirective(
              ch, parameterized = true, inControlFlow = inControlFlow,
              scopeLocals = curLocals, branchRegions = curRegions,
            )
            if inControlFlow and ch[0].kind == nnkIdent and ch[0].eqIdent("region") and
                ch.len == 2 and ch[1].kind == nnkExprEqExpr and ch[1][0].kind == nnkIdent:
              curLocals.addName($ch[1][0])
          of nnkWhenStmt:
            scan(ch, inControlFlow, curLocals, curRegions)
            collectWhenDecls(ch, curLocals, curRegions)
          else:
            scan(ch, inControlFlow, curLocals, curRegions)
      of nnkForStmt:
        var loopLocals = scopeLocals
        for i in 0 ..< n.len - 2:
          collectDeclPattern(n[i], loopLocals)
        if n.len >= 1:
          scan(n[^1], inControlFlow = true, loopLocals, branchRegions)
      of nnkIfStmt, nnkWhenStmt, nnkCaseStmt, nnkTryStmt:
        let startIdx = if n.kind == nnkCaseStmt: 1 else: 0
        for i in startIdx ..< n.len:
          scan(n[i], inControlFlow = true, scopeLocals, branchRegions)
      of nnkElifBranch, nnkOfBranch, nnkElse, nnkWhileStmt, nnkBlockStmt,
          nnkExceptBranch, nnkFinally:
        if n.len >= 1:
          scan(n[^1], inControlFlow = true, scopeLocals, branchRegions)
      of nnkInfix:
        if n[0].eqIdent("-->") and n[1].kind == nnkInfix and n[1][0].eqIdent("--"):
          scanLabelGuards(n[1][2], scopeLocals)
        elif n[0].eqIdent("--"):
          scanLabelGuards(n[2], scopeLocals)
      else:
        for child in n:
          scan(child, inControlFlow, scopeLocals, branchRegions)

    scan(body, inControlFlow = false, paramLocals, @[])

  # Pass 2: Shared contract validation across fixed and parameterized machines.
  if c.initial.isNil:
    error("machine requires an `initial` state (e.g. `initial Idle`)", body)
  for st in c.extraStates:
    let idx = c.aliasIndex($st)
    if idx >= 0:
      error(
        "alias/region `" & c.aliases[idx].name & "` collides with state `" & $st & "`",
        c.aliases[idx].place,
      )
  if c.aliasIndex($c.initial) >= 0:
    error("`" & $c.initial & "` is an alias/region; `initial` requires a single state", c.initial)
  for (state, _, _) in c.triggerDecls:
    if c.aliasIndex($state) >= 0:
      error("`" & $state & "` is an alias/region; `triggers` requires a single state", state)

  c.states.addName($c.initial)
  for st in c.extraStates:
    c.states.addName($st)
  for (state, _, _) in c.triggerDecls:
    c.states.addName($state)
  if not c.final.isNil:
    var names: seq[NimNode]
    c.leaves(c.final, names, includeSubtracted = false)
    for state in names:
      c.states.addName($state)
  for r in c.regions:
    var allNames: seq[NimNode]
    c.leaves(r.value, allNames, includeSubtracted = true)
    if allNames.len == 0:
      error("region `" & r.name & "` must contain at least one state", r.value)
    var names: seq[NimNode]
    c.leaves(r.value, names, includeSubtracted = false)
    for state in names:
      c.states.addName($state)
  for cr in c.condRegions:
    if c.aliasIndex(cr.name) >= 0:
      error("duplicate alias or region `" & cr.name & "` in `" & machineName & "`", cr.place)
    if cr.value.kind == nnkCurly and cr.value.len == 0:
      error("region `" & cr.name & "` must contain at least one state", cr.value)
    var names: seq[NimNode]
    c.leaves(cr.value, names, localVars = cr.locals, includeSubtracted = false)
    for state in names:
      c.states.addName($state)

  proc isAmbientStateTarget(n: NimNode): bool =
    if n.kind != nnkIdent:
      return true
    if c.states.hasName($n):
      return true
    let idx = c.aliasIndex($n)
    if idx >= 0:
      if c.aliases[idx].isRegion:
        return true
      var leaves: seq[NimNode]
      c.leaves(c.aliases[idx].value, leaves, includeSubtracted = false)
      if leaves.len > 0:
        for lf in leaves:
          if not c.states.hasName($lf):
            return false
        return true
    false

  for (line, inCf, locs) in c.ambientRaw:
    let isPerState =
      if inCf:
        true
      elif line.len == 2:
        false
      elif line[1].kind != nnkIdent or line[2].kind != nnkIdent:
        true
      else:
        isAmbientStateTarget(line[1])
    if isPerState:
      let stExpr = line[1]
      let trExpr = setOf(
        line, 2, "`ambient` takes state(s) and triggers, e.g. `ambient Idle, {Cancel}` or `ambient Idle, {}`"
      )
      var stNames: seq[NimNode]
      c.leaves(stExpr, stNames, localVars = locs, includeSubtracted = false)
      for st in stNames:
        c.states.addName($st)
      c.ambientDecls.add((stExpr, trExpr, locs))
    else:
      once(c.ambient, line)
      c.ambientLine = line
      c.ambient = setOf(line, 1, "`ambient` takes trigger names, e.g. `ambient Stop, Reset`")
      if parameterized:
        checkNoLocalRef(c.ambient, "ambient", locs)

  var triggerSets: seq[tuple[trigs: NimNode, locals: seq[string]]]
  if not c.ambient.isNil:
    triggerSets.add((c.ambient, @[]))
  for (_, trigs, locs) in c.ambientDecls:
    triggerSets.add((trigs, locs))
  for (_, trigs, locs) in c.triggerDecls:
    triggerSets.add((trigs, locs))
  for item in c.extraTriggerSets:
    triggerSets.add(item)
  for (tset, locs) in triggerSets:
    var refAliases: seq[int]
    c.aliasesOf(tset, refAliases)
    for ai in refAliases:
      if c.aliases[ai].isRegion:
        error(
          "`" & c.aliases[ai].name & "` is a state region and cannot be used as a trigger",
          tset,
        )
    var names: seq[NimNode]
    c.leaves(tset, names, localVars = locs, includeSubtracted = false)
    for trigger in names:
      if c.states.hasName($trigger):
        error("`" & $trigger & "` is already declared as a state, cannot also be a trigger", trigger)
      c.triggers.addName($trigger)

  # Validate any subtracted operands (`all - {Typo}`) in final/region/triggers/ambient.
  if not c.final.isNil:
    c.expect(c.final, State, machineName)
  for r in c.regions:
    c.expect(r.value, State, machineName)
  for cr in c.condRegions:
    c.expect(cr.value, State, machineName, cr.locals)
  for (stExpr, _, locs) in c.ambientDecls:
    c.expect(stExpr, State, machineName, locs)
  for (tset, locs) in triggerSets:
    c.expect(tset, Trigger, machineName, locs)

  for effect in c.effects:
    if c.states.hasName($effect) or c.triggers.hasName($effect):
      error("`" & $effect & "` is already a state or trigger, cannot also be an effect", effect)

  var allGuards = c.declaredGuards
  for g in c.guards:
    allGuards.addName(g)
  for g in allGuards:
    if c.states.hasName(g) or c.triggers.hasName(g):
      error("`" & g & "` is already a state or trigger, cannot also be a guard", body)
    for effect in c.effects:
      if effect.eqIdent(g):
        error("`" & g & "` is already an effect, cannot also be a guard", effect)

  for alias in c.aliases.mitems:
    var names: seq[NimNode]
    c.leaves(alias.value, names)
    if names.len == 0:
      error("alias `" & alias.name & "` must contain at least one name", alias.value)
    for j, nm in names:
      let (known, kind) = c.kindOf($nm)
      if not known:
        error("`" & $nm & "` is not a state, trigger, or effect of `" & machineName & "`", nm)
      if alias.isRegion and kind != State:
        error("region `" & alias.name & "` can only contain states, found `" & $nm & "`", nm)
      if j == 0:
        alias.kind = kind
      elif kind != alias.kind:
        error(
          "`" & $nm & "` is " & kind.article & ", but alias `" & alias.name &
            "` contains " & $alias.kind & "s",
          nm,
        )

  if c.triggers.len == 0:
    error("machine `" & machineName & "` must declare at least one trigger via `triggers` or `ambient`", body)

  for fx in c.startEffects:
    if not (c.parameterized and isDynamicEffectNode(fx)):
      c.expect(fx, Effect, machineName)

  let stateType = ident(prefix & "State")
  let triggerType = ident(prefix & "Trigger")
  let guardName = prefix & "Guard"
  let effectName = prefix & "Effect"
  let blockNames = @[
    machineName,
    prefix & "State",
    prefix & "Trigger",
    guardName,
    effectName,
    prefix & "Machine",
  ]
  for i, alias in c.aliases:
    for j in 0 ..< i:
      if c.aliases[j].name.eqIdent(alias.name):
        error("duplicate alias or region `" & alias.name & "` in `" & machineName & "`", alias.place)
    if c.states.hasName(alias.name):
      error("alias/region `" & alias.name & "` collides with state `" & alias.name & "`", alias.place)
    if c.triggers.hasName(alias.name):
      error("alias/region `" & alias.name & "` collides with trigger `" & alias.name & "`", alias.place)
    for effect in c.effects:
      if effect.eqIdent(alias.name):
        error("alias/region `" & alias.name & "` collides with effect `" & $effect & "`", alias.place)
    if c.declaredGuards.hasName(alias.name) or c.guards.hasName(alias.name):
      error("alias/region `" & alias.name & "` collides with guard `" & alias.name & "`", alias.place)
    if parameterized and paramLocals.hasName(alias.name):
      error("alias/region `" & alias.name & "` collides with parameter `" & alias.name & "`", alias.place)
    if blockNames.hasName(alias.name):
      error("alias/region `" & alias.name & "` collides with generated type or machine name", alias.place)
  for cr in c.condRegions:
    if c.states.hasName(cr.name):
      error("alias/region `" & cr.name & "` collides with state `" & cr.name & "`", cr.place)
    if c.triggers.hasName(cr.name):
      error("alias/region `" & cr.name & "` collides with trigger `" & cr.name & "`", cr.place)
    for effect in c.effects:
      if effect.eqIdent(cr.name):
        error("alias/region `" & cr.name & "` collides with effect `" & $effect & "`", cr.place)
    if c.declaredGuards.hasName(cr.name) or c.guards.hasName(cr.name):
      error("alias/region `" & cr.name & "` collides with guard `" & cr.name & "`", cr.place)
    if parameterized and paramLocals.hasName(cr.name):
      error("alias/region `" & cr.name & "` collides with parameter `" & cr.name & "`", cr.place)
    if blockNames.hasName(cr.name):
      error("alias/region `" & cr.name & "` collides with generated type or machine name", cr.place)

  var effectNames: seq[string]
  for effect in c.effects:
    effectNames.add($effect)
  let effectType =
    if effectNames.len > 0:
      ident(effectName)
    else:
      bindSym"FsmNoEffect"

  # Pass 3: Rewrite body statements (collecting implicit guards in fixed mode).
  let machineVar = genSym(nskVar, "machine")
  var fixedArrows: seq[NimNode]
  var fixedConstraints: seq[NimNode]
  if not parameterized:
    var fixedRegions: seq[string]
    for r in c.regions:
      fixedRegions.addName(r.name)
    for arrow in c.arrows:
      let builtArrow = c.arrowOf(
        arrow, machineName, stateType, triggerType, ident(guardName), effectType,
        activeRegions = fixedRegions,
      )
      let addCall = newCall(bindSym"add", machineVar, builtArrow)
      addCall.copyLineInfo(arrow)
      fixedArrows.add(addCall)
    for cs in c.constraints:
      fixedConstraints.add(
        c.checkAndBuildConstraint(cs, machineName, ident(guardName), machineVar)
      )

  if not c.guardsLine.isNil:
    c.guards = c.declaredGuards

  var declaredRegions: seq[string]
  for r in c.regions:
    declaredRegions.addName(r.name)
  for cr in c.condRegions:
    declaredRegions.addName(cr.name)

  # Pass 4: Emit shared types, name collision checks, and `notation(...)`.
  let types = nnkTypeSection.newTree(
    enumDef(prefix & "State", c.states, declaredRegions, withRegionMeta = true),
    enumDef(prefix & "Trigger", c.triggers),
  )
  let guardType =
    if c.guards.len > 0:
      types.add(enumDef(guardName, c.guards))
      ident(guardName)
    else:
      bindSym"FsmNoGuard"
  if effectNames.len > 0:
    types.add(enumDef(effectName, effectNames))
  let machineType = nnkBracketExpr.newTree(
    bindSym"FsmMachine", stateType, triggerType, guardType, effectType
  )
  types.add(
    nnkTypeDef.newTree(
      postfix(ident(prefix & "Machine"), "*"), newEmptyNode(), machineType
    )
  )

  result = newStmtList()
  var declared = @[prefix & "State", prefix & "Trigger", prefix & "Machine"]
  if c.guards.len > 0:
    declared.add(guardName)
  if effectNames.len > 0:
    declared.add(effectName)
  for typeName in declared:
    result.add(freeNameCheck(typeName, "type", machineName, name))
  result.add(
    freeNameCheck(
      machineName, (if parameterized: "builder func" else: "constant"), machineName, name
    )
  )
  if not parameterized:
    for alias in c.aliases:
      result.add(
        freeNameCheck(
          alias.name,
          (if alias.isRegion: "region" else: "alias"),
          machineName,
          alias.place,
          "the alias/region",
        )
      )
  result.add(types)
  result.add(
    newCall(
      bindSym"notation",
      stateType,
      triggerType,
      asType(guardType),
      asType(effectType),
    )
  )

  # Pass 5: Build the machine construction block directly (hygienic `machineVar`).
  let hoistedDecls = newStmtList()
  let buildLines = newStmtList()
  if not parameterized:
    for i in c.aliasOrder:
      let alias = c.aliases[i]
      let prefixOf =
        case alias.kind
        of State: stateType
        of Trigger: triggerType
        of Effect: ident(effectName)
      let valExpr = c.qualifySetExpr(alias.value, prefixOf)
      result.add(
        nnkConstSection.newTree(
          nnkConstDef.newTree(
            postfix(ident(alias.name), "*"),
            newEmptyNode(),
            valExpr,
          )
        )
      )
    for r in c.regions:
      buildLines.add(
        newCall(bindSym"addRegion", machineVar, newLit(r.name), ident(r.name)).withPlace(r.place)
      )
    for csNode in fixedConstraints:
      buildLines.add(csNode)
    for arrow in fixedArrows:
      buildLines.add(arrow)
    for (state, trigs, _) in c.triggerDecls:
      buildLines.add(
        newCall(
          bindSym"setTriggers",
          machineVar,
          c.qualify(state, stateType),
          c.qualifySetExpr(trigs, triggerType),
        )
      )
    for (stExpr, trigs, _) in c.ambientDecls:
      let stateArg =
        if stExpr.kind == nnkIdent and c.aliasIndex($stExpr) < 0:
          c.qualify(stExpr, stateType)
        else:
          c.qualifySetExpr(stExpr, stateType)
      buildLines.add(
        newCall(
          bindSym"setAmbient",
          machineVar,
          stateArg,
          c.qualifySetExpr(trigs, triggerType),
        )
      )
  else:
    # Hoist top-level `const` aliases and `region` state sets in dependency order
    # so `final`, `ambient`, `initial / fx`, and forward references all work.
    var topAliasNames: seq[string]
    var topRegionNames: seq[string]
    for i in c.aliasOrder:
      let alias = c.aliases[i]
      topAliasNames.addName(alias.name)
      if alias.isRegion:
        topRegionNames.addName(alias.name)
      let prefixOf =
        case alias.kind
        of State: stateType
        of Trigger: triggerType
        of Effect: effectType
      let valExpr = c.qualifySetExpr(alias.value, prefixOf)
      hoistedDecls.add(
        nnkConstSection.newTree(
          nnkConstDef.newTree(
            ident(alias.name),
            newEmptyNode(),
            valExpr,
          )
        ).withPlace(alias.place)
      )
    for r in c.regions:
      buildLines.add(
        newCall(bindSym"addRegion", machineVar, newLit(r.name), ident(r.name)).withPlace(r.place)
      )

    proc qualifyExpr(
        n: NimNode, scopeLocals: openArray[string], activeRegions: openArray[string]
    ): NimNode =
      case n.kind
      of nnkIdent:
        if not scopeLocals.hasName($n) and not activeRegions.hasName($n) and
            c.aliasIndex($n) < 0:
          if c.states.hasName($n):
            return newDotExpr(stateType, ident($n)).withPlace(n)
          if c.triggers.hasName($n):
            return newDotExpr(triggerType, ident($n)).withPlace(n)
          if c.guards.hasName($n):
            return newDotExpr(ident(guardName), ident($n)).withPlace(n)
          if effectNames.hasName($n):
            return newDotExpr(ident(effectName), ident($n)).withPlace(n)
        return n
      of nnkDotExpr:
        result = copyNimNode(n)
        result.add(qualifyExpr(n[0], scopeLocals, activeRegions), n[1])
      of nnkTableConstr, nnkBracket:
        result = copyNimNode(n)
        for ch in n:
          if ch.kind == nnkExprColonExpr:
            var entry = copyNimNode(ch)
            entry.add(
              qualifyExpr(ch[0], scopeLocals, activeRegions),
              qualifyExpr(ch[1], scopeLocals, activeRegions),
            )
            result.add(entry)
          else:
            result.add(qualifyExpr(ch, scopeLocals, activeRegions))
      of nnkExprColonExpr, nnkExprEqExpr:
        result = copyNimNode(n)
        result.add(n[0], qualifyExpr(n[1], scopeLocals, activeRegions))
      of nnkCall, nnkCommand:
        result = copyNimNode(n)
        if n.len > 0:
          if n[0].kind == nnkDotExpr:
            var callee = copyNimNode(n[0])
            callee.add(qualifyExpr(n[0][0], scopeLocals, activeRegions), n[0][1])
            result.add(callee)
          else:
            result.add(n[0])
          for i in 1 ..< n.len:
            result.add(qualifyExpr(n[i], scopeLocals, activeRegions))
      of nnkBlockStmt, nnkBlockExpr:
        result = copyNimNode(n)
        if n.len >= 2:
          result.add(n[0], qualifyExpr(n[1], scopeLocals, activeRegions))
        else:
          for ch in n:
            result.add(ch)
      of nnkBreakStmt:
        result = n
      of nnkLetSection, nnkVarSection:
        var curLocals = @scopeLocals
        var curRegions = @activeRegions
        result = copyNimNode(n)
        for def in n:
          if def.kind in {nnkIdentDefs, nnkVarTuple}:
            var nd = copyNimNode(def)
            for i in 0 ..< def.len - 1:
              nd.add(def[i])
            nd.add(qualifyExpr(def[^1], curLocals, curRegions))
            result.add(nd)
            var added: seq[string]
            if def.kind == nnkIdentDefs:
              for i in 0 ..< def.len - 2:
                collectDeclPattern(def[i], added)
            else:
              for i in 0 ..< def.len - 1:
                collectDeclPattern(def[i], added)
            for nm in added:
              curLocals.addName(nm)
            dropNames(curRegions, added)
          else:
            result.add(def)
      of nnkConstSection:
        var curLocals = @scopeLocals
        var curRegions = @activeRegions
        result = copyNimNode(n)
        for def in n:
          if def.kind == nnkConstDef and def.len >= 3:
            var nd = copyNimNode(def)
            nd.add(def[0], def[1], qualifyExpr(def[2], curLocals, curRegions))
            result.add(nd)
            var added: seq[string]
            collectDeclPattern(def[0], added)
            for nm in added:
              curLocals.addName(nm)
            dropNames(curRegions, added)
          else:
            result.add(def)
      else:
        result = copyNimNode(n)
        for ch in n:
          result.add(qualifyExpr(ch, scopeLocals, activeRegions))

    proc rewrite(
        n: NimNode,
        inControlFlow: bool,
        scopeLocals: seq[string],
        activeRegions: seq[string],
        shadowedLocals: seq[string],
    ): NimNode =
      case n.kind
      of nnkStmtList:
        var curLocals = scopeLocals
        var curRegions = activeRegions
        var curShadowed = shadowedLocals
        result = newStmtList()
        for ch in n:
          let rw = rewrite(ch, inControlFlow, curLocals, curRegions, curShadowed)
          if rw.kind != nnkEmpty:
            result.add(rw)
          case ch.kind
          of nnkLetSection, nnkVarSection:
            var added: seq[string]
            for def in ch:
              if def.kind == nnkIdentDefs:
                for i in 0 ..< def.len - 2:
                  collectDeclPattern(def[i], added)
              elif def.kind == nnkVarTuple:
                for i in 0 ..< def.len - 1:
                  collectDeclPattern(def[i], added)
            for nm in added:
              curLocals.addName(nm)
              curShadowed.addName(nm)
            dropNames(curRegions, added)
          of nnkConstSection:
            if inControlFlow:
              var added: seq[string]
              for def in ch:
                if def.kind == nnkConstDef:
                  collectDeclPattern(def[0], added)
              for nm in added:
                curLocals.addName(nm)
                curShadowed.addName(nm)
              dropNames(curRegions, added)
          of nnkCommand:
            if ch[0].kind == nnkIdent and ch[0].eqIdent("region") and
                ch.len == 2 and ch[1].kind == nnkExprEqExpr and ch[1][0].kind == nnkIdent:
              let rName = $ch[1][0]
              curRegions.addName(rName)
              curLocals.addName(rName)
              dropNames(curShadowed, [rName])
          of nnkWhenStmt:
            collectWhenDecls(ch, curLocals, curRegions, curShadowed)
          else:
            discard
      of nnkCommentStmt:
        result = newEmptyNode()
      of nnkConstSection:
        if not inControlFlow:
          return newEmptyNode()
        var curLocals = scopeLocals
        var curRegions = activeRegions
        result = newStmtList()
        for def in n:
          if def.kind == nnkCommentStmt:
            continue
          if def.kind != nnkConstDef or def[0].kind != nnkIdent:
            error("local const syntax is `const name = expr`", def)
          result.add(
            nnkConstSection.newTree(
              nnkConstDef.newTree(
                def[0], def[1], qualifyExpr(def[2], curLocals, curRegions)
              )
            ).withPlace(def)
          )
          var added: seq[string]
          collectDeclPattern(def[0], added)
          for nm in added:
            curLocals.addName(nm)
          dropNames(curRegions, added)
      of nnkCommand:
        if n[0].kind == nnkIdent:
          let rawH = $n[0]
          let h = if rawH.eqIdent("oneOf"): "oneOf" else: rawH.toLowerAscii
          case h
          of "initial", "final", "states", "effects", "guards":
            return newEmptyNode()
          of "ambient":
            if not inControlFlow and n == c.ambientLine:
              return newEmptyNode()
            let trigs = setOf(n, 2, "`ambient` takes state(s) and triggers")
            let trigExpr =
              if trigs.kind == nnkIdent and scopeLocals.hasName($trigs):
                trigs
              else:
                c.qualifySetExpr(trigs, triggerType, scopeLocals)
            let stateExpr =
              if n[1].kind == nnkIdent and
                  (scopeLocals.hasName($n[1]) or activeRegions.hasName($n[1])):
                n[1]
              elif n[1].kind == nnkIdent and c.aliasIndex($n[1]) < 0:
                qualifyExpr(n[1], scopeLocals, activeRegions)
              else:
                c.qualifySetExpr(n[1], stateType, scopeLocals, activeRegions)
            return newCall(
              bindSym"setAmbient",
              machineVar,
              stateExpr,
              trigExpr,
            ).withPlace(n)
          of "region":
            let rName = $n[1][0]
            if not inControlFlow:
              return newEmptyNode()
            let statesExpr =
              if n[1][1].kind == nnkIdent and scopeLocals.hasName($n[1][1]):
                n[1][1]
              else:
                c.qualifySetExpr(n[1][1], stateType, scopeLocals, activeRegions)
            let rIdent = ident(rName)
            return newStmtList(
              nnkLetSection.newTree(
                nnkIdentDefs.newTree(rIdent, newEmptyNode(), statesExpr)
              ).withPlace(n),
              newCall(bindSym"addRegion", machineVar, newLit(rName), rIdent).withPlace(n),
            )
          of "triggers":
            let trigs = setOf(n, 2, "`triggers` takes trigger names")
            let trigExpr =
              if trigs.kind == nnkIdent and scopeLocals.hasName($trigs):
                trigs
              else:
                c.qualifySetExpr(trigs, triggerType, scopeLocals)
            return newCall(
              bindSym"setTriggers",
              machineVar,
              qualifyExpr(n[1], scopeLocals, activeRegions),
              trigExpr,
            ).withPlace(n)
          of "exclusive", "exhaustive", "oneOf", "implies":
            let cs = parseGuardConstraint(n, h)
            return c.checkAndBuildConstraint(cs, machineName, ident(guardName), machineVar)
          else:
            discard
        result = qualifyExpr(n, scopeLocals, activeRegions)
      of nnkInfix:
        if n[0].eqIdent("-->") or n[0].eqIdent("--") or
            (n[0].eqIdent("/") and slashRoot(n).kind == nnkDotExpr and
              (slashRoot(n)[1].eqIdent("entry") or slashRoot(n)[1].eqIdent("exit"))):
          let arrowExpr = c.arrowOf(
            n, machineName, stateType, triggerType, guardType, effectType,
            scopeLocals, activeRegions, shadowedLocals,
          )
          let addCall = newCall(bindSym"add", machineVar, arrowExpr)
          addCall.copyLineInfo(n)
          return addCall
        result = qualifyExpr(n, scopeLocals, activeRegions)
      of nnkIfStmt, nnkWhenStmt, nnkTryStmt:
        result = copyNimNode(n)
        for ch in n:
          result.add(rewrite(ch, inControlFlow = true, scopeLocals, activeRegions, shadowedLocals))
      of nnkCaseStmt:
        result = copyNimNode(n)
        if n.len > 0:
          result.add(qualifyExpr(n[0], scopeLocals, activeRegions))
          for i in 1 ..< n.len:
            result.add(rewrite(n[i], inControlFlow = true, scopeLocals, activeRegions, shadowedLocals))
      of nnkForStmt:
        var loopVars: seq[string]
        for i in 0 ..< n.len - 2:
          collectDeclPattern(n[i], loopVars)
        var loopLocals = scopeLocals
        var loopShadowed = shadowedLocals
        for v in loopVars:
          loopLocals.addName(v)
          loopShadowed.addName(v)
        var loopRegions = activeRegions
        dropNames(loopRegions, loopVars)
        result = copyNimNode(n)
        for i, ch in n:
          if i == n.len - 1:
            result.add(rewrite(ch, inControlFlow = true, loopLocals, loopRegions, loopShadowed))
          elif i == n.len - 2:
            result.add(qualifyExpr(ch, scopeLocals, activeRegions))
          else:
            result.add(ch)
      of nnkElifBranch, nnkOfBranch, nnkElse, nnkWhileStmt, nnkBlockStmt,
          nnkExceptBranch, nnkFinally:
        result = copyNimNode(n)
        for i, ch in n:
          if i == n.len - 1:
            result.add(rewrite(ch, inControlFlow = true, scopeLocals, activeRegions, shadowedLocals))
          elif n.kind == nnkBlockStmt and i == 0:
            result.add(ch)
          else:
            result.add(qualifyExpr(ch, scopeLocals, activeRegions))
      else:
        result = qualifyExpr(n, scopeLocals, activeRegions)

    buildLines.add(
      rewrite(body, inControlFlow = false, paramLocals & topAliasNames, topRegionNames, @[])
    )

  let machineIdent = ident(prefix & "Machine")
  machineIdent.copyLineInfo(name)
  let initCall = newCall(bindSym"init", machineIdent)
  initCall.copyLineInfo(name)
  let initialState = c.qualify(c.initial, stateType)
  initCall.add(nnkExprEqExpr.newTree(ident"initial", initialState))
  if not c.final.isNil:
    initCall.add(
      nnkExprEqExpr.newTree(ident"final", c.qualifySetExpr(c.final, stateType))
    )
  if not c.ambient.isNil:
    initCall.add(
      nnkExprEqExpr.newTree(ident"ambient", c.qualifySetExpr(c.ambient, triggerType))
    )
  if c.startEffects.len > 0:
    var combined: NimNode
    for fx in c.startEffects:
      let term =
        if c.parameterized and isDynamicEffectNode(fx):
          newCall(bindSym"fefsmEffectSet", c.qualifyCallEffects(fx, effectType, paramLocals))
        else:
          c.qualifyEffects(c.asSet(fx), effectType, paramLocals)
      combined =
        if combined.isNil: term
        else: nnkInfix.newTree(ident"+", combined, term)
    initCall.add(nnkExprEqExpr.newTree(ident"startEffects", combined))

  let built = nnkBlockStmt.newTree(
    newEmptyNode(),
    newStmtList(
      hoistedDecls,
      nnkVarSection.newTree(nnkIdentDefs.newTree(machineVar, newEmptyNode(), initCall)),
      buildLines,
      machineVar,
    ),
  )
  built.copyLineInfo(name)

  if not parameterized:
    let checked = newCall(bindSym"verified", built)
    checked.copyLineInfo(name)
    result.add(
      nnkConstSection.newTree(
        nnkConstDef.newTree(postfix(ident(machineName), "*"), newEmptyNode(), checked)
      )
    )
  else:
    let fnDef = nnkFuncDef.newTree(
      postfix(ident(machineName), "*"),
      newEmptyNode(),
      newEmptyNode(),
      formalParams,
      newEmptyNode(),
      newEmptyNode(),
      newStmtList(built),
    )
    fnDef.copyLineInfo(name)
    result.add(fnDef)

macro machine*(head, body: untyped): untyped =
  ## Declares either a fixed verified machine (`machine turnstile:`) or a
  ## parameterized machine builder (`machine fetch(cache, retry: bool):`).
  if head.kind == nnkIdent:
    buildMachine(head, head, body, parameterized = false)
  elif head.kind in {nnkCall, nnkObjConstr} and head.len >= 2:
    buildMachine(head[0], head, body, parameterized = true)
  else:
    error("expected `machine name:` or `machine name(params...):`", head)
