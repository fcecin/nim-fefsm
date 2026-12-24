## Tells whether a piece of Nim code uses a given identifier. `implement` and
## `drive` ask it of the body of an effect: does the body read the event?
##
## Invariants:
## * The answer is about the name, before the compiler resolves any symbol.
##   It errs on the side of "uses": an effect that seems to read the event gets
##   the event. A use that is missed would be an error of the compiler at the
##   line of the user. A false use has a price too, because `implement` and
##   `drive` then refuse the effect as a start, state or group effect.
## * A declaration of the name hides it for the code after it in its scope: a
##   `let`, `var` or `const`, a loop variable, a parameter, an `except ... as`.
## * A name is not used where Nim does not read it as an expression: the
##   field after a dot, the label of a named argument or of an object field,
##   the label of a block and of a `break`, the plain name of a called routine,
##   the plain name on the left of an assignment.
## * A string that `strformat` interpolates uses the names in its `{...}`
##   expressions: `fmt"..."`, `fmt("...")`, `"...".fmt`, `&"..."`.
##   `fmt` takes any compile-time string, so literals inside computed patterns
##   (such as `"...".dedent`) count too, and so does the text of a local `const`
##   that a later `fmt` takes.
## * Only `usesIdent` is exported. No routine changes a node.

import std/macros
import ./nodes

type
  ConstDef = object
    name: string
    value: NimNode
    env: seq[ConstDef]

proc usesIdent(n: NimNode, name: string, consts: openArray[ConstDef]): bool

proc anyChildUses(
    n: NimNode, name: string, consts: openArray[ConstDef], first = 0
): bool =
  ## True when a child of `n` from index `first` on uses `name`.
  for i in first ..< n.len:
    if usesIdent(n[i], name, consts):
      return true
  false

proc callPartsUse(n: NimNode, name: string, consts: openArray[ConstDef]): bool =
  ## The arguments of a call, and its callee unless that is a plain name. An event
  ## is an enum value or an object, so a plain callee with its name is a routine.
  let first = if n.len > 0 and n[0].kind == nnkIdent: 1 else: 0
  for i in first ..< n.len:
    if usesIdent(n[i], name, consts):
      return true
  false

# --- Declarations that hide the name --------------------------------------------

proc patternBinds(pattern: NimNode, name: string): bool =
  ## True when the declaration pattern binds `name`. A pattern can be the
  ## parameter list of a `=>` lambda, so `(name: Type)` counts too.
  let target = patternTarget(pattern)
  case target.kind
  of nnkIdent:
    target.eqIdent(name)
  of nnkAccQuoted:
    target.len == 1 and target[0].kind == nnkIdent and target[0].eqIdent(name)
  of nnkVarTuple, nnkTupleConstr, nnkPar:
    for part in target:
      if patternBinds(part, name):
        return true
    false
  of nnkExprColonExpr:
    target.len >= 1 and patternBinds(target[0], name)
  else:
    false

proc sectionBinds(section: NimNode, name: string): bool =
  for def in section:
    if bindingNames(def).hasName(name):
      return true
  false

proc typeSectionBinds(section: NimNode, name: string): bool =
  for def in section:
    if def.kind == nnkTypeDef and def.len >= 1 and patternBinds(def[0], name):
      return true
  false

proc stmtListBinds(n: NimNode, name: string): bool

proc whenBindsAll(n: NimNode, name: string): bool =
  ## True when every branch of a `when` statement binds `name`, and it has an
  ## `else` branch. A `when` opens no scope, so the code after it sees the name.
  var hasElse = false
  for branch in n:
    if branch.kind in {nnkElse, nnkElseExpr}:
      hasElse = true
      if not stmtListBinds(branch[^1], name):
        return false
    elif branch.kind in {nnkElifBranch, nnkElifExpr}:
      if not stmtListBinds(branch[^1], name):
        return false
  hasElse

proc stmtListBinds(n: NimNode, name: string): bool =
  ## True when the statements `n` bind `name` in their own scope.
  case n.kind
  of nnkStmtList, nnkStmtListExpr:
    for stmt in n:
      if stmt.kind in {nnkLetSection, nnkVarSection, nnkConstSection}:
        if sectionBinds(stmt, name):
          return true
      elif stmt.kind == nnkTypeSection:
        if typeSectionBinds(stmt, name):
          return true
      elif stmt.kind == nnkWhenStmt and whenBindsAll(stmt, name):
        return true
      elif stmt.kind == nnkPragmaBlock and stmtListBinds(stmt, name):
        return true
    false
  of nnkLetSection, nnkVarSection, nnkConstSection:
    sectionBinds(n, name)
  of nnkTypeSection:
    typeSectionBinds(n, name)
  of nnkWhenStmt:
    whenBindsAll(n, name)
  of nnkPragmaBlock:
    # A pragma block opens no scope, so following statements see its bindings.
    n.len >= 2 and stmtListBinds(n[^1], name)
  else:
    false

# --- Interpolated strings -------------------------------------------------------

const
  identStartChars = {'a' .. 'z', 'A' .. 'Z', '_'}
  identChars = identStartChars + {'0' .. '9'}
  fmtWhitespace = {' ', '\t', '\v', '\r', '\l', '\f'}

proc scanInterpolation(
    s: string, start: int, openCh, closeCh: char
): tuple[stop: int, exprText: string] =
  ## Scans one `strformat` interpolation from `start`, the index after `openCh`,
  ## matching `std/strformat`: `\{`, `\}` and `\:` unescape into the expression,
  ## `=` before `:` or `closeCh` ends the expression, and `:` outside `(...)`
  ## starts the format specifier.
  var i = start
  var inParens = 0
  var inSingle = false
  var inDouble = false
  var exprText = ""
  while i < s.len and s[i] != closeCh and (s[i] != ':' or inParens != 0):
    case s[i]
    of '\\':
      if i + 1 < s.len and s[i + 1] in {openCh, closeCh, ':'}:
        inc i
    of '\'':
      if not inDouble and (i == 0 or s[i - 1] != '\\'):
        inSingle = not inSingle
    of '"':
      if i == 0 or s[i - 1] != '\\':
        inDouble = not inDouble
    of '(':
      if not (inSingle or inDouble):
        inc inParens
    of ')':
      if not (inSingle or inDouble):
        dec inParens
    of '=':
      let eqStart = i
      inc i
      while i < s.len and s[i] in fmtWhitespace:
        inc i
      if i == s.len:
        break
      if s[i] == closeCh or (s[i] == ':' and inParens == 0):
        # Debug specifier (`expr =` / `expr = :spec`): ends the expression.
        break
      exprText.add(s[eqStart ..< i])
      continue
    else:
      discard
    exprText.add(s[i])
    inc i
  if i < s.len and s[i] == ':':
    inc i
    while i < s.len and s[i] != closeCh:
      inc i
  (i, exprText)

proc exprTextUsesIdent(
    exprText, name: string, consts: openArray[ConstDef]
): bool =
  ## True when the expression of one interpolation uses `name`. A text that
  ## is no Nim expression uses the name when one of its identifier tokens is
  ## the name.
  try:
    return usesIdent(parseExpr(exprText), name, consts)
  except ValueError:
    var i = 0
    while i < exprText.len:
      if exprText[i] in identStartChars:
        let tokenStart = i
        while i < exprText.len and exprText[i] in identChars:
          inc i
        if exprText[tokenStart ..< i].eqIdent(name):
          return true
      else:
        inc i
  false

proc formatStrUsesIdent(
    s: string, name: string, consts: openArray[ConstDef], openCh = '{', closeCh = '}'
): bool =
  ## Scans `strformat`-style `{expr}` interpolations in `s` (skipping doubled
  ## delimiters and matching `std/strformat`'s scanner).
  if openCh == ':' or closeCh == ':':
    return false
  var i = 0
  while i < s.len:
    if s[i] == openCh:
      if i + 1 < s.len and s[i + 1] == openCh:
        i += 2
        continue
      let (stop, exprText) = scanInterpolation(s, i + 1, openCh, closeCh)
      i = stop
      if i < s.len and s[i] == closeCh:
        if exprText.len > 0 and exprTextUsesIdent(exprText, name, consts):
          return true
        inc i
    elif s[i] == closeCh and i + 1 < s.len and s[i + 1] == closeCh:
      i += 2
    else:
      inc i
  false

proc isFmtCallee(n: NimNode): bool =
  (n.kind == nnkIdent and n.eqIdent("fmt")) or
    (n.kind == nnkDotExpr and n.len == 2 and n[1].kind == nnkIdent and n[1].eqIdent("fmt"))

proc isAmpIdent(n: NimNode): bool =
  n.kind == nnkAccQuoted and n.len == 1 and n[0].kind == nnkIdent and n[0].eqIdent("&")

proc isAmpCallee(n: NimNode): bool =
  isAmpIdent(n) or (n.kind == nnkDotExpr and n.len == 2 and isAmpIdent(n[1]))

proc isStrLitNode(n: NimNode): bool =
  n.kind in {nnkStrLit, nnkRStrLit, nnkTripleStrLit}

proc lookupConsts(consts: openArray[ConstDef], identName: string): seq[ConstDef] =
  for entry in consts:
    if entry.name.eqIdent(identName):
      result.add(entry)

const maxStaticCandidates = 16

proc addUniqueStr(into: var seq[string], s: string) =
  if into.len < maxStaticCandidates and s notin into:
    into.add(s)

proc extractStaticStrs(
    n: NimNode,
    consts: openArray[ConstDef],
    into: var seq[string],
    seen: seq[string] = @[],
): bool =
  ## Collects compile-time string literals, local `const` names (including
  ## multi-branch `when` definitions), and `&` concatenations.
  var cur = n
  while cur.kind == nnkPar and cur.len == 1:
    cur = cur[0]
  if isStrLitNode(cur):
    into.addUniqueStr(cur.strVal)
    return true
  if cur.kind == nnkIdent and not seen.hasName($cur):
    let defs = lookupConsts(consts, $cur)
    if defs.len > 0:
      var nextSeen = seen
      nextSeen.add($cur)
      var found = false
      for entry in defs:
        if extractStaticStrs(entry.value, entry.env, into, nextSeen):
          found = true
      return found
  if cur.kind == nnkInfix and cur.len == 3 and cur[0].kind == nnkIdent and cur[0].eqIdent("&"):
    var lhsList, rhsList: seq[string]
    if extractStaticStrs(cur[1], consts, lhsList, seen) and
        extractStaticStrs(cur[2], consts, rhsList, seen):
      for lhs in lhsList:
        for rhs in rhsList:
          into.addUniqueStr(lhs & rhs)
      return into.len > 0
  false

proc patternUses(
    n: NimNode,
    name: string,
    consts: openArray[ConstDef],
    callConsts: openArray[ConstDef],
    openCh = '{',
    closeCh = '}',
    seen: seq[string] = @[],
): bool =
  ## True when `fmt` pattern `n` interpolates `name`. Resolves local `const`
  ## definitions lexically (using each constant's definition-time `env`) while
  ## evaluating interpolated expressions against `callConsts`.
  var patterns: seq[string]
  if extractStaticStrs(n, consts, patterns, seen):
    for pat in patterns:
      if formatStrUsesIdent(pat, name, callConsts, openCh, closeCh):
        return true
    return false
  if n.kind == nnkIdent:
    if not seen.hasName($n):
      var nextSeen = seen
      nextSeen.add($n)
      for entry in lookupConsts(consts, $n):
        if patternUses(entry.value, name, entry.env, callConsts, openCh, closeCh, nextSeen):
          return true
    return false
  for child in n:
    if patternUses(child, name, consts, callConsts, openCh, closeCh, seen):
      return true
  false

proc patternUses(
    n: NimNode,
    name: string,
    consts: openArray[ConstDef],
    openCh = '{',
    closeCh = '}',
): bool =
  patternUses(n, name, consts, consts, openCh, closeCh)

proc extractStaticChars(
    n: NimNode,
    consts: openArray[ConstDef],
    into: var seq[char],
    seen: seq[string] = @[],
) =
  ## Collects all reachable character literals through local `const` definitions
  ## (including multi-branch `when` definitions).
  var cur = n
  while cur.kind == nnkPar and cur.len == 1:
    cur = cur[0]
  if cur.kind == nnkCharLit:
    let ch = char(cur.intVal)
    if ch notin into:
      into.add(ch)
  elif cur.kind == nnkIdent and not seen.hasName($cur):
    var nextSeen = seen
    nextSeen.add($cur)
    for entry in lookupConsts(consts, $cur):
      extractStaticChars(entry.value, entry.env, into, nextSeen)

proc fmtCallUses(
    call, pattern: NimNode, firstArg: int, name: string, consts: openArray[ConstDef]
): bool =
  ## `fmt` with `pattern` and its remaining arguments from `firstArg` on.
  ## Positional arguments at `firstArg`/`firstArg + 1` or named `openChar`/
  ## `closeChar` set the delimiters when given as char literals or local `const`s.
  var openChars: seq[char]
  var closeChars: seq[char]
  for i in firstArg ..< call.len:
    let named = call[i].kind == nnkExprEqExpr
    let arg = if named: call[i][1] else: call[i]
    var chars: seq[char]
    extractStaticChars(arg, consts, chars)
    if chars.len == 0:
      continue
    if (if named: call[i][0].eqIdent("openChar") else: i == firstArg):
      for ch in chars:
        if ch notin openChars:
          openChars.add(ch)
    elif (if named: call[i][0].eqIdent("closeChar") else: i == firstArg + 1):
      for ch in chars:
        if ch notin closeChars:
          closeChars.add(ch)
  if openChars.len == 0:
    openChars.add('{')
  if closeChars.len == 0:
    closeChars.add('}')
  for openCh in openChars:
    for closeCh in closeChars:
      if patternUses(pattern, name, consts, openCh, closeCh):
        return true
  anyChildUses(call, name, consts, firstArg)

proc callUses(n: NimNode, name: string, consts: openArray[ConstDef]): bool =
  ## A call or a command. `fmt` and `&` are read as the interpolations of their pattern.
  if n.len >= 1 and isAmpCallee(n[0]):
    var patterns: seq[string]
    if n[0].kind == nnkDotExpr:
      if extractStaticStrs(n[0][0], consts, patterns):
        for pat in patterns:
          if formatStrUsesIdent(pat, name, consts):
            return true
        return anyChildUses(n, name, consts, 1)
      if usesIdent(n[0][0], name, consts):
        return true
    if n.len >= 2:
      let pat =
        if n[1].kind == nnkExprEqExpr and n[1][0].eqIdent("pattern"):
          n[1][1]
        else:
          n[1]
      patterns.setLen(0)
      if extractStaticStrs(pat, consts, patterns):
        for p in patterns:
          if formatStrUsesIdent(p, name, consts):
            return true
        return anyChildUses(n, name, consts, 2)
    return anyChildUses(n, name, consts, 1)
  if n.len >= 1 and isFmtCallee(n[0]):
    var patterns: seq[string]
    if n[0].kind == nnkDotExpr:
      # Method-call style `"<ev.id>".fmt('<', '>')` or `"...".dedent.fmt(...)`
      if extractStaticStrs(n[0][0], consts, patterns):
        return fmtCallUses(n, n[0][0], 1, name, consts)
      if usesIdent(n[0][0], name, consts) or fmtCallUses(n, n[0][0], 1, name, consts):
        return true
    # Function-call style `fmt("<ev.id>", openChar = '<', closeChar = '>')`,
    # `fmt(openChar = '<', closeChar = '>', pattern = "<ev.id>")`, or computed.
    if n.len >= 2:
      var pat = n[1]
      var firstArg = 2
      if n[1].kind == nnkExprEqExpr:
        pat = nil
        firstArg = 1
        for i in 1 ..< n.len:
          if n[i].kind == nnkExprEqExpr and n[i][0].eqIdent("pattern"):
            pat = n[i][1]
            break
      if not pat.isNil:
        patterns.setLen(0)
        if extractStaticStrs(pat, consts, patterns):
          return fmtCallUses(n, pat, firstArg, name, consts)
        if fmtCallUses(n, pat, firstArg, name, consts):
          return true
    if n[0].kind == nnkDotExpr:
      return false
  callPartsUse(n, name, consts)

proc dropConsts(consts: var seq[ConstDef], names: openArray[string]) =
  var kept: seq[ConstDef]
  for entry in consts:
    if not names.hasName(entry.name):
      kept.add(entry)
  consts = kept

proc bindConstTuple(
    consts: var seq[ConstDef], lhs, rhs: NimNode, defEnv: seq[ConstDef]
) =
  ## Binds a `const` tuple unpacking pattern (including nested and named tuples)
  ## to its corresponding RHS subexpressions under `defEnv`.
  var r = rhs
  if r.kind == nnkExprColonExpr and r.len >= 2:
    r = r[1]
  while r.kind == nnkPar and r.len == 1:
    r = r[0]
  var l = patternTarget(lhs)
  while l.kind == nnkPar and l.len == 1:
    l = patternTarget(l[0])
  case l.kind
  of nnkIdent:
    consts.add(ConstDef(name: $l, value: r, env: defEnv))
  of nnkAccQuoted:
    if l.len == 1 and l[0].kind == nnkIdent:
      consts.add(ConstDef(name: $l[0], value: r, env: defEnv))
  of nnkVarTuple, nnkTupleConstr:
    if r.kind == nnkTupleConstr:
      let limit = if l.kind == nnkVarTuple: l.len - 2 else: l.len
      for i in 0 ..< min(limit, r.len):
        bindConstTuple(consts, l[i], r[i], defEnv)
  else:
    discard

proc bindConsts(consts: var seq[ConstDef], stmt: NimNode, inWhen = false)

proc bindExprConsts(consts: var seq[ConstDef], expr: NimNode, inWhen = false) =
  ## Collects `const` definitions leaking out of non-scope-opening expressions
  ## such as `(const p = "..."; 1)`.
  case expr.kind
  of nnkConstSection:
    bindConsts(consts, expr, inWhen)
  of nnkStmtList, nnkStmtListExpr:
    for child in expr:
      bindConsts(consts, child, inWhen)
  of nnkWhenStmt:
    for branch in expr:
      if branch.kind in {nnkElifBranch, nnkElse, nnkElifExpr, nnkElseExpr} and
          branch.len > 0:
        bindExprConsts(consts, branch[^1], inWhen = true)
  of nnkPragmaBlock:
    if expr.len >= 2:
      bindExprConsts(consts, expr[^1], inWhen)
  of nnkBlockStmt, nnkBlockExpr, nnkIfStmt, nnkIfExpr,
      nnkCaseStmt, nnkTryStmt, nnkForStmt, nnkWhileStmt, nnkDefer, nnkStaticStmt,
      nnkProcDef, nnkFuncDef, nnkIteratorDef, nnkTemplateDef, nnkMethodDef,
      nnkConverterDef, nnkMacroDef, nnkLambda, nnkDo:
    discard
  of nnkInfix:
    if not (expr.len == 3 and expr[0].eqIdent("=>")):
      for i in 1 ..< expr.len:
        bindExprConsts(consts, expr[i], inWhen)
  of nnkCall, nnkCommand:
    for child in expr:
      if child.kind notin {
        nnkStmtList, nnkOfBranch, nnkElifBranch, nnkElse, nnkExceptBranch, nnkFinally
      }:
        bindExprConsts(consts, child, inWhen)
  else:
    for child in expr:
      bindExprConsts(consts, child, inWhen)

proc bindConsts(consts: var seq[ConstDef], stmt: NimNode, inWhen = false) =
  ## Records local `const` definitions visible to later statements, and drops
  ## constants shadowed by a later `let` or `var`. A pragma block and a `when`
  ## open no scope.
  if not inWhen:
    dropConsts(consts, statementNames(stmt))
  case stmt.kind
  of nnkConstSection:
    for def in stmt:
      if def.kind == nnkConstDef and def.len >= 3:
        let defEnv = consts
        let names = bindingNames(def)
        if not inWhen:
          dropConsts(consts, names)
        for cname in names:
          consts.add(ConstDef(name: cname, value: def[2], env: defEnv))
      elif def.kind == nnkVarTuple and def.len >= 2:
        let defEnv = consts
        let names = bindingNames(def)
        if not inWhen:
          dropConsts(consts, names)
        bindConstTuple(consts, def, def[^1], defEnv)
  of nnkLetSection, nnkVarSection:
    for def in stmt:
      if def.kind in {nnkIdentDefs, nnkVarTuple} and def.len >= 2:
        bindExprConsts(consts, def[^1], inWhen)
    if not inWhen:
      dropConsts(consts, sectionNames(stmt))
  of nnkStmtList, nnkStmtListExpr:
    for child in stmt:
      bindConsts(consts, child, inWhen)
  of nnkWhenStmt:
    for branch in stmt:
      if branch.kind in {nnkElifBranch, nnkElse, nnkElifExpr, nnkElseExpr} and
          branch.len > 0:
        bindConsts(consts, branch[^1], inWhen = true)
  of nnkPragmaBlock:
    if stmt.len >= 2:
      bindConsts(consts, stmt[^1], inWhen)
  else:
    bindExprConsts(consts, stmt, inWhen)

# --- Routines and lambdas -------------------------------------------------------

proc isSugarLambda(n: NimNode): bool =
  n.len >= 3 and n[0].kind == nnkIdent and n[0].eqIdent("=>")

proc sugarLambdaUses(n: NimNode, name: string, consts: openArray[ConstDef]): bool =
  ## A `std/sugar` lambda like `ev => ev.ok`, `(ev: int) => ev + 1`,
  ## `(ev: int) -> int => ev + 1`, `(ev, x) => ev.ok`. Earlier parameters shadow
  ## `name` in later parameter types, the return type, and the body.
  var params = n[1]
  var retType: NimNode = nil
  if params.kind == nnkInfix and params.len >= 3 and params[0].eqIdent("->"):
    retType = params[2]
    params = params[1]
  var hidden = false
  if params.kind == nnkTupleConstr or params.kind == nnkPar:
    for param in params:
      if not hidden and param.kind == nnkExprColonExpr and param.len >= 2 and
          usesIdent(param[1], name, consts):
        return true
      if patternBinds(param, name):
        hidden = true
  else:
    if params.kind == nnkExprColonExpr and params.len >= 2 and
        usesIdent(params[1], name, consts):
      return true
    if patternBinds(params, name):
      hidden = true
  if not hidden and not retType.isNil and usesIdent(retType, name, consts):
    return true
  if hidden:
    return false
  usesIdent(n[2], name, consts)

proc paramsUse(
    formalParams: NimNode,
    name: string,
    consts: openArray[ConstDef],
    paramsHide: bool,
    hidden: var bool,
): bool =
  ## True when the return type, or the type or the default value of a
  ## parameter, uses `name`. With `paramsHide`, a parameter named `name` hides
  ## the name from later parameters, the return type, and the body of the routine.
  for i in 1 ..< formalParams.len:
    let def = formalParams[i]
    if def.kind == nnkIdentDefs and def.len >= 3:
      if not hidden and
          (usesIdent(def[^2], name, consts) or usesIdent(def[^1], name, consts)):
        return true
      if paramsHide and bindingNames(def).hasName(name):
        hidden = true
  if not hidden and formalParams.len > 0 and usesIdent(formalParams[0], name, consts):
    return true
  false

proc genericParamsUse(
    genericParams: NimNode,
    name: string,
    consts: openArray[ConstDef],
    hidden: var bool,
): bool =
  ## True when the constraint or default of a generic parameter uses `name`.
  ## A generic parameter named `name` hides it from later parameters and the
  ## rest of the routine.
  for def in genericParams:
    if def.kind == nnkIdentDefs and def.len >= 3:
      if not hidden and
          (usesIdent(def[^2], name, consts) or usesIdent(def[^1], name, consts)):
        return true
      if bindingNames(def).hasName(name):
        hidden = true
  false

proc routineUses(n: NimNode, name: string, consts: openArray[ConstDef]): bool =
  ## A routine definition, a lambda or a `do` block: its generic and formal
  ## parameters, then its body unless a parameter hides the name.
  var hidden = false
  if n.len > 2 and n[2].kind == nnkGenericParams:
    if genericParamsUse(n[2], name, consts, hidden):
      return true
  if not hidden and n.len > 3 and n[3].kind == nnkFormalParams:
    if paramsUse(n[3], name, consts, paramsHide = true, hidden):
      return true
  if hidden:
    return false
  n.len >= 7 and usesIdent(n[6], name, consts)

# --- Statements with a scope ----------------------------------------------------

proc stmtListUses(n: NimNode, name: string, outerConsts: openArray[ConstDef]): bool =
  ## Statements in order. A statement that binds the name hides it from the
  ## statements after it.
  var consts = @outerConsts
  for stmt in n:
    let kind = stmt.kind
    if usesIdent(stmt, name, consts):
      return true
    bindConsts(consts, stmt)
    let hides =
      case kind
      of nnkLetSection, nnkVarSection, nnkConstSection:
        sectionBinds(stmt, name)
      of nnkTypeSection:
        typeSectionBinds(stmt, name)
      of nnkWhenStmt:
        # Every compile-time branch binds `name` in enclosing scope.
        whenBindsAll(stmt, name)
      of nnkPragmaBlock:
        stmtListBinds(stmt, name)
      of nnkProcDef, nnkFuncDef, nnkIteratorDef, nnkTemplateDef, nnkMethodDef,
          nnkConverterDef, nnkMacroDef:
        stmt.len > 0 and patternBinds(stmt[0], name)
      else:
        false
    if hides or statementNames(stmt, guaranteedOnly = true).hasName(name):
      return false
  false

proc sectionUses(n: NimNode, name: string, outerConsts: openArray[ConstDef]): bool =
  ## A `let`, `var` or `const` section: the type and the value of each
  ## definition, until a definition binds the name.
  var consts = @outerConsts
  for def in n:
    let valueUses =
      if def.kind == nnkConstDef and def.len >= 3:
        usesIdent(def[1], name, consts) or usesIdent(def[2], name, consts)
      elif def.kind == nnkIdentDefs and def.len >= 3:
        usesIdent(def[^2], name, consts) or usesIdent(def[^1], name, consts)
      elif def.kind == nnkVarTuple and def.len >= 2:
        usesIdent(def[^1], name, consts)
      else:
        continue
    if valueUses:
      return true
    let names = bindingNames(def)
    let exprNames =
      if n.kind == nnkConstSection:
        @[]
      else:
        conditionNames(def[^1], guaranteedOnly = true)
    if names.hasName(name) or exprNames.hasName(name):
      return false
    let defEnv = consts
    dropConsts(consts, names)
    if n.kind != nnkConstSection:
      dropConsts(consts, conditionNames(def[^1]))
      bindExprConsts(consts, def[^1])
    if n.kind == nnkConstSection:
      if def.kind == nnkConstDef and def.len >= 3:
        for cname in names:
          consts.add(ConstDef(name: cname, value: def[2], env: defEnv))
      elif def.kind == nnkVarTuple and def.len >= 2:
        bindConstTuple(consts, def, def[^1], defEnv)
  false

proc exceptBranchUses(n: NimNode, name: string, consts: openArray[ConstDef]): bool =
  ## `except Error as e:` binds `e` for the body of the branch.
  var hidden = false
  for i in 0 ..< n.len - 1:
    let spec = n[i]
    if spec.kind == nnkInfix and spec[0].eqIdent("as") and spec.len >= 3:
      if usesIdent(spec[1], name, consts):
        return true
      if patternBinds(spec[2], name):
        hidden = true
    elif usesIdent(spec, name, consts):
      return true
  if hidden:
    return false
  n.len >= 1 and usesIdent(n[^1], name, consts)

proc typeFieldsUse(n: NimNode, name: string, consts: openArray[ConstDef]): bool =
  ## An object or tuple type, or a single field/variant/conditional branch:
  ## checks inheritance, variant/conditional branches, field types, and Nim 2
  ## field default values (ignoring field names).
  case n.kind
  of nnkObjectTy, nnkTupleTy, nnkRecList:
    for child in n:
      if typeFieldsUse(child, name, consts):
        return true
    false
  of nnkIdentDefs:
    n.len >= 3 and
      (usesIdent(n[^2], name, consts) or usesIdent(n[^1], name, consts))
  of nnkOfInherit:
    anyChildUses(n, name, consts)
  of nnkRecCase:
    if n.len > 0 and n[0].kind == nnkIdentDefs and n[0].len >= 3 and
        (usesIdent(n[0][^2], name, consts) or usesIdent(n[0][^1], name, consts)):
      return true
    for i in 1 ..< n.len:
      let branch = n[i]
      if branch.kind == nnkOfBranch:
        for j in 0 ..< branch.len - 1:
          if usesIdent(branch[j], name, consts):
            return true
        if branch.len > 0 and typeFieldsUse(branch[^1], name, consts):
          return true
      elif branch.kind == nnkElse and branch.len > 0:
        if typeFieldsUse(branch[^1], name, consts):
          return true
    false
  of nnkRecWhen:
    for branch in n:
      if branch.kind == nnkElifBranch and branch.len >= 2:
        if usesIdent(branch[0], name, consts) or
            typeFieldsUse(branch[1], name, consts):
          return true
      elif branch.kind == nnkElse and branch.len > 0:
        if typeFieldsUse(branch[^1], name, consts):
          return true
    false
  else:
    false

proc usesIdent(n: NimNode, name: string, consts: openArray[ConstDef]): bool =
  case n.kind
  of nnkIdent:
    n.eqIdent(name)
  of nnkDotExpr:
    if isFmtCallee(n) and patternUses(n[0], name, consts):
      return true
    var patterns: seq[string]
    if isAmpCallee(n) and extractStaticStrs(n[0], consts, patterns):
      for pat in patterns:
        if formatStrUsesIdent(pat, name, consts):
          return true
      return false
    usesIdent(n[0], name, consts)
  of nnkCallStrLit:
    if n.len >= 2 and isFmtCallee(n[0]) and isStrLitNode(n[1]):
      if n[0].kind == nnkDotExpr and usesIdent(n[0][0], name, consts):
        return true
      return formatStrUsesIdent(n[1].strVal, name, consts)
    callPartsUse(n, name, consts)
  of nnkCall, nnkCommand:
    callUses(n, name, consts)
  of nnkPrefix:
    var patterns: seq[string]
    if n.len >= 2 and n[0].kind == nnkIdent and n[0].eqIdent("&") and
        extractStaticStrs(n[1], consts, patterns):
      for pat in patterns:
        if formatStrUsesIdent(pat, name, consts):
          return true
      return false
    anyChildUses(n, name, consts)
  of nnkInfix:
    if n.isSugarLambda:
      sugarLambdaUses(n, name, consts)
    elif n.len == 3:
      # A `(;)` local in the left operand hides `name` in the right one.
      usesIdent(n[1], name, consts) or (
        not conditionNames(n[1], guaranteedOnly = true).hasName(name) and
        usesIdent(n[2], name, consts)
      )
    else:
      anyChildUses(n, name, consts)
  of nnkTableConstr, nnkBracket:
    for entry in n:
      if entry.kind == nnkExprColonExpr:
        if usesIdent(entry[0], name, consts):
          return true
        if conditionNames(entry[0], guaranteedOnly = true).hasName(name):
          return false
        if usesIdent(entry[1], name, consts):
          return true
        if conditionNames(entry[1], guaranteedOnly = true).hasName(name):
          return false
      else:
        if usesIdent(entry, name, consts):
          return true
        if conditionNames(entry, guaranteedOnly = true).hasName(name):
          return false
    false
  of nnkTupleConstr, nnkCurly:
    for elem in n:
      if usesIdent(elem, name, consts):
        return true
      if conditionNames(elem, guaranteedOnly = true).hasName(name):
        return false
    false
  of nnkObjConstr:
    for i in 0 ..< n.len:
      if usesIdent(n[i], name, consts):
        return true
      if i > 0 and conditionNames(n[i], guaranteedOnly = true).hasName(name):
        return false
    false
  of nnkExprColonExpr, nnkExprEqExpr:
    # Field name in object constructor or named call arg: only check RHS value.
    n.len >= 2 and usesIdent(n[1], name, consts)
  of nnkAsgn:
    # Nim assigns no parameter, so a plain name on the left is not the event. It is a
    # field in the block of a macro, such as `with c.last:`.
    if n.len < 2:
      return false
    if n[0].kind != nnkIdent:
      if usesIdent(n[0], name, consts):
        return true
      if conditionNames(n[0], guaranteedOnly = true).hasName(name):
        return false
    usesIdent(n[1], name, consts)
  of nnkBlockStmt, nnkBlockExpr:
    n.len >= 2 and usesIdent(n[1], name, consts)
  of nnkBreakStmt:
    false
  of nnkTypeSection:
    if typeSectionBinds(n, name):
      return false
    for def in n:
      if def.kind == nnkTypeDef and def.len >= 3:
        var hidden = false
        if def[1].kind == nnkGenericParams and
            genericParamsUse(def[1], name, consts, hidden):
          return true
        if not hidden and usesIdent(def[2], name, consts):
          return true
    false
  of nnkObjectTy, nnkTupleTy:
    typeFieldsUse(n, name, consts)
  of nnkEnumTy:
    for child in n:
      if child.kind == nnkEnumFieldDef and child.len >= 2 and
          usesIdent(child[1], name, consts):
        return true
    false
  of nnkStmtList, nnkStmtListExpr:
    stmtListUses(n, name, consts)
  of nnkElifBranch, nnkElifExpr, nnkWhileStmt:
    if n.len < 2:
      return false
    if usesIdent(n[0], name, consts):
      return true
    # Condition bindings (`if (let ev = ...; ev) > 0:`) shadow `name` in the body.
    if stmtListBinds(n[0], name) or
        conditionNames(n[0], guaranteedOnly = true).hasName(name):
      return false
    var innerConsts = @consts
    bindExprConsts(innerConsts, n[0])
    usesIdent(n[1], name, innerConsts)
  of nnkCaseStmt:
    # Selector bindings (`case (let ev = ...; ev)`) shadow `name` in every branch.
    if n.len == 0:
      return false
    if usesIdent(n[0], name, consts):
      return true
    if stmtListBinds(n[0], name) or
        conditionNames(n[0], guaranteedOnly = true).hasName(name):
      return false
    var innerConsts = @consts
    bindExprConsts(innerConsts, n[0])
    anyChildUses(n, name, innerConsts, first = 1)
  of nnkLetSection, nnkVarSection, nnkConstSection:
    sectionUses(n, name, consts)
  of nnkForStmt:
    if n.len >= 3 and usesIdent(n[^2], name, consts):
      return true
    # The names of the header hide `name` in the body.
    not loopNames(n, guaranteedOnly = true).hasName(name) and n.len >= 1 and
      usesIdent(n[^1], name, consts)
  of nnkExceptBranch:
    exceptBranchUses(n, name, consts)
  of nnkProcTy, nnkIteratorTy:
    var hidden = false
    n.len > 0 and n[0].kind == nnkFormalParams and
      paramsUse(n[0], name, consts, paramsHide = false, hidden)
  of nnkLambda, nnkDo, nnkProcDef, nnkFuncDef, nnkIteratorDef, nnkTemplateDef,
      nnkMethodDef, nnkConverterDef, nnkMacroDef:
    routineUses(n, name, consts)
  else:
    anyChildUses(n, name, consts)

proc usesIdent*(n: NimNode, name: string): bool =
  ## True if AST `n` references identifier `name` (ignoring field names on the
  ## right side of `.`, named argument labels, block labels, plain-name callees,
  ## plain-name assignment targets, and shadowed declarations). Also inspects
  ## `strformat` (`fmt"..."`, `fmt("...")`, `fmt "..."`, `"...".fmt`,
  ## `strformat.fmt"..."`, `&"..."`) interpolations, including local `const`
  ## patterns passed to `fmt`.
  usesIdent(n, name, @[])
