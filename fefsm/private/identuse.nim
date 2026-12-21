## Tells whether a piece of Nim code uses a given identifier. `implement` and
## `drive` ask it of the body of an effect: does the body read the event?
##
## Invariants:
## * The answer is about the name, before the compiler resolves any symbol.
##   It errs on the side of "uses": an effect that seems to read the event gets
##   the event, which is always correct. A use that is missed would be an
##   error of the compiler at the line of the user.
## * A declaration of the name hides it for the code after it in its scope: a
##   `let`, `var` or `const`, a loop variable, a parameter, an `except ... as`.
## * A name is not used where Nim does not read it as an expression: the
##   field after a dot, the label of a named argument or of an object field,
##   the label of a block and of a `break`.
## * A string that `strformat` interpolates uses the names in its `{...}`
##   expressions: `fmt"..."`, `fmt("...")`, `"...".fmt`, `&"..."`.
## * Only `usesIdent` is exported. No routine changes a node.

import std/macros
import ./nodes

proc usesIdent*(n: NimNode, name: string): bool

proc anyChildUses(n: NimNode, name: string, first = 0): bool =
  ## True when a child of `n` from index `first` on uses `name`.
  for i in first ..< n.len:
    if usesIdent(n[i], name):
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

proc stmtListBinds(n: NimNode, name: string): bool

proc whenBindsAll(n: NimNode, name: string): bool =
  ## True when every branch of a `when` statement binds `name`, and it has an
  ## `else` branch. A `when` opens no scope, so the code after it sees the name.
  var hasElse = false
  for branch in n:
    if branch.kind == nnkElse:
      hasElse = true
      if not stmtListBinds(branch[^1], name):
        return false
    elif branch.kind == nnkElifBranch:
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
      elif stmt.kind == nnkWhenStmt and whenBindsAll(stmt, name):
        return true
    false
  of nnkLetSection, nnkVarSection, nnkConstSection:
    sectionBinds(n, name)
  of nnkWhenStmt:
    whenBindsAll(n, name)
  else:
    false

# --- Interpolated strings -------------------------------------------------------

const
  identStartChars = {'a' .. 'z', 'A' .. 'Z', '_'}
  identChars = identStartChars + {'0' .. '9'}

proc scanInterpolation(
    s: string, start: int, closeCh: char
): tuple[stop, colonAt: int] =
  ## Scans one interpolation from `start`, the index after its open delimiter.
  ## `stop` is the index of its close delimiter, or `s.len` when it has none.
  ## `colonAt` is the index of the `:` that starts its format spec, or `-1`.
  ## Brackets nest, and a string or a character literal hides what is in it.
  var i = start
  var depth = 0
  var colonAt = -1
  var inString = false
  while i < s.len:
    let ch = s[i]
    if inString:
      if ch == '\\' and i + 1 < s.len:
        i += 2
        continue
      if ch == '"':
        inString = false
    elif colonAt >= 0:
      # Inside format spec after `:`: stop at first unescaped close delimiter.
      if ch == closeCh:
        break
    elif ch == '"':
      inString = true
    elif ch == '\'' and (i == start or s[i - 1] notin identChars):
      # Skip single char literal `'x'` or `'\x'` (but not numeric suffix `1'i32`).
      if i + 2 < s.len and s[i + 1] != '\\' and s[i + 2] == '\'':
        i += 3
        continue
      elif i + 3 < s.len and s[i + 1] == '\\' and s[i + 3] == '\'':
        i += 4
        continue
    elif ch == closeCh and depth == 0:
      break
    elif ch in {'(', '[', '{'}:
      inc depth
    elif ch in {')', ']', '}'}:
      if depth > 0:
        dec depth
    elif ch == ':' and depth == 0 and colonAt < 0:
      colonAt = i
    inc i
  (i, colonAt)

proc exprTextUsesIdent(exprText, name: string): bool =
  ## True when the expression of one interpolation uses `name`. A text that
  ## is no Nim expression uses the name when one of its identifier tokens is
  ## the name.
  try:
    return usesIdent(parseExpr(exprText), name)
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
    s: string, name: string, openCh = '{', closeCh = '}'
): bool =
  ## Scans `strformat`-style `{expr}` interpolations in `s` (skipping doubled
  ## delimiters and string/char literals nested inside interpolations).
  var i = 0
  while i < s.len:
    if s[i] == openCh:
      if i + 1 < s.len and s[i + 1] == openCh:
        i += 2
        continue
      let start = i + 1
      let (stop, colonAt) = scanInterpolation(s, start, closeCh)
      i = stop
      if i < s.len and s[i] == closeCh:
        var exprText = s[start ..< (if colonAt >= 0: colonAt else: stop)]
        while exprText.len > 0 and exprText[^1] in {' ', '\t', '='}:
          exprText.setLen(exprText.len - 1)
        if exprText.len > 0 and exprTextUsesIdent(exprText, name):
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

proc isStrLitNode(n: NimNode): bool =
  n.kind in {nnkStrLit, nnkRStrLit, nnkTripleStrLit}

proc extractStaticStr(n: NimNode, into: var string): bool =
  ## Collects compile-time string literals and literal `&` concatenations.
  ## Leaves `into` as it is when `n` is no such string.
  if isStrLitNode(n):
    into.add(n.strVal)
    return true
  if n.kind == nnkPar and n.len == 1:
    return extractStaticStr(n[0], into)
  if n.kind == nnkInfix and n.len == 3 and n[0].kind == nnkIdent and n[0].eqIdent("&"):
    var lhs, rhs: string
    if extractStaticStr(n[1], lhs) and extractStaticStr(n[2], rhs):
      into.add(lhs)
      into.add(rhs)
      return true
  false

proc fmtCallUses(call: NimNode, pattern: string, firstArg: int, name: string): bool =
  ## `fmt` with a literal `pattern` and its other arguments from `firstArg` on.
  ## The first two of them, when they are character literals, are the open and
  ## the close delimiter of the pattern.
  var openCh = '{'
  var closeCh = '}'
  if call.len > firstArg and call[firstArg].kind == nnkCharLit:
    openCh = char(call[firstArg].intVal)
  if call.len > firstArg + 1 and call[firstArg + 1].kind == nnkCharLit:
    closeCh = char(call[firstArg + 1].intVal)
  formatStrUsesIdent(pattern, name, openCh, closeCh) or anyChildUses(call, name, firstArg)

proc callUses(n: NimNode, name: string): bool =
  ## A call or a command. `fmt` with a literal pattern is read as the
  ## interpolations of the pattern.
  if n.len >= 1 and isFmtCallee(n[0]):
    var pattern: string
    if n[0].kind == nnkDotExpr:
      # Method-call style `"<ev.id>".fmt('<', '>')` or `("a" & "{ev.id}").fmt(...)`
      if extractStaticStr(n[0][0], pattern):
        return fmtCallUses(n, pattern, 1, name)
      if usesIdent(n[0][0], name):
        return true
    # Function-call style `fmt("<ev.id>", '<', '>')` or `fmt("a" & "{ev.id}")`
    if n.len >= 2 and extractStaticStr(n[1], pattern):
      return fmtCallUses(n, pattern, 2, name)
  anyChildUses(n, name)

# --- Routines and lambdas -------------------------------------------------------

proc isSugarLambda(n: NimNode): bool =
  n.len >= 3 and n[0].kind == nnkIdent and n[0].eqIdent("=>")

proc sugarLambdaUses(n: NimNode, name: string): bool =
  ## A `std/sugar` lambda like `ev => ev.ok`, `(ev: int) => ev + 1`,
  ## `(ev: int) -> int => ev + 1`, `(ev, x) => ev.ok`.
  var params = n[1]
  if params.kind == nnkInfix and params.len >= 3 and params[0].eqIdent("->"):
    if usesIdent(params[2], name):
      return true
    params = params[1]
  if params.kind == nnkTupleConstr or params.kind == nnkPar:
    for param in params:
      if param.kind == nnkExprColonExpr and param.len >= 2 and usesIdent(param[1], name):
        return true
  elif params.kind == nnkExprColonExpr and params.len >= 2 and usesIdent(params[1], name):
    return true
  if patternBinds(params, name):
    return false
  usesIdent(n[2], name)

proc paramsUse(
    formalParams: NimNode, name: string, paramsHide: bool, hidden: var bool
): bool =
  ## True when the return type, or the type or the default value of a
  ## parameter, uses `name`. With `paramsHide`, a parameter named `name` hides
  ## the name from the parameters after it, and `hidden` then tells that the
  ## body of the routine does not see the name.
  if formalParams.len > 0 and usesIdent(formalParams[0], name):
    return true
  for i in 1 ..< formalParams.len:
    let def = formalParams[i]
    if def.kind == nnkIdentDefs and def.len >= 3:
      if not hidden and (usesIdent(def[^2], name) or usesIdent(def[^1], name)):
        return true
      if paramsHide and bindingNames(def).hasName(name):
        hidden = true
  false

proc routineUses(n: NimNode, name: string): bool =
  ## A routine definition, a lambda or a `do` block: its signature, then its
  ## body unless a parameter hides the name.
  var hidden = false
  if n.len > 3 and n[3].kind == nnkFormalParams:
    if paramsUse(n[3], name, paramsHide = true, hidden):
      return true
  if hidden:
    return false
  n.len >= 7 and usesIdent(n[6], name)

# --- Statements with a scope ----------------------------------------------------

proc stmtListUses(n: NimNode, name: string): bool =
  ## Statements in order. A statement that binds the name hides it from the
  ## statements after it.
  for stmt in n:
    let kind = stmt.kind
    if usesIdent(stmt, name):
      return true
    let hides =
      case kind
      of nnkLetSection, nnkVarSection, nnkConstSection:
        sectionBinds(stmt, name)
      of nnkWhenStmt:
        # Every compile-time branch binds `name` in enclosing scope.
        whenBindsAll(stmt, name)
      of nnkProcDef, nnkFuncDef, nnkIteratorDef, nnkTemplateDef, nnkMacroDef:
        stmt.len > 0 and patternBinds(stmt[0], name)
      else:
        false
    if hides:
      return false
  false

proc sectionUses(n: NimNode, name: string): bool =
  ## A `let`, `var` or `const` section: the type and the value of each
  ## definition, until a definition binds the name.
  for def in n:
    let valueUses =
      if n.kind == nnkConstSection:
        if def.kind != nnkConstDef or def.len < 3:
          continue
        usesIdent(def[1], name) or usesIdent(def[2], name)
      elif def.kind == nnkIdentDefs and def.len >= 3:
        usesIdent(def[^2], name) or usesIdent(def[^1], name)
      elif def.kind == nnkVarTuple and def.len >= 2:
        usesIdent(def[^1], name)
      else:
        continue
    if valueUses:
      return true
    if bindingNames(def).hasName(name):
      return false
  false

proc exceptBranchUses(n: NimNode, name: string): bool =
  ## `except Error as e:` binds `e` for the body of the branch.
  var hidden = false
  for i in 0 ..< n.len - 1:
    let spec = n[i]
    if spec.kind == nnkInfix and spec[0].eqIdent("as") and spec.len >= 3:
      if usesIdent(spec[1], name):
        return true
      if patternBinds(spec[2], name):
        hidden = true
    elif usesIdent(spec, name):
      return true
  if hidden:
    return false
  n.len >= 1 and usesIdent(n[^1], name)

proc typeFieldsUse(n: NimNode, name: string): bool =
  ## An object or tuple type: the types of its fields, not their names.
  for child in n:
    if child.kind == nnkRecList:
      for field in child:
        if field.kind == nnkIdentDefs and field.len >= 2 and usesIdent(field[^2], name):
          return true
    elif child.kind == nnkIdentDefs and child.len >= 2 and usesIdent(child[^2], name):
      return true
  false

proc usesIdent*(n: NimNode, name: string): bool =
  ## True if AST `n` references identifier `name` (ignoring field names on the
  ## right side of `.`, named argument labels, block labels, and shadowed
  ## declarations). Also inspects `strformat` (`fmt"..."`, `fmt("...")`,
  ## `fmt "..."`, `"...".fmt`, `strformat.fmt"..."`, `&"..."`) interpolations.
  case n.kind
  of nnkIdent:
    n.eqIdent(name)
  of nnkDotExpr:
    var pattern: string
    if n.len == 2 and n[1].kind == nnkIdent and n[1].eqIdent("fmt") and
        extractStaticStr(n[0], pattern):
      return formatStrUsesIdent(pattern, name)
    usesIdent(n[0], name)
  of nnkCallStrLit:
    if n.len >= 2 and isFmtCallee(n[0]) and isStrLitNode(n[1]):
      if n[0].kind == nnkDotExpr and usesIdent(n[0][0], name):
        return true
      return formatStrUsesIdent(n[1].strVal, name)
    anyChildUses(n, name)
  of nnkCall, nnkCommand:
    callUses(n, name)
  of nnkPrefix:
    var pattern: string
    if n.len >= 2 and n[0].kind == nnkIdent and n[0].eqIdent("&") and
        extractStaticStr(n[1], pattern):
      return formatStrUsesIdent(pattern, name)
    anyChildUses(n, name)
  of nnkInfix:
    if n.isSugarLambda:
      sugarLambdaUses(n, name)
    else:
      anyChildUses(n, name)
  of nnkTableConstr:
    for entry in n:
      if entry.kind == nnkExprColonExpr:
        if usesIdent(entry[0], name) or usesIdent(entry[1], name):
          return true
      elif usesIdent(entry, name):
        return true
    false
  of nnkExprColonExpr, nnkExprEqExpr:
    # Field name in object constructor or named call arg: only check RHS value.
    n.len >= 2 and usesIdent(n[1], name)
  of nnkBlockStmt, nnkBlockExpr:
    n.len >= 2 and usesIdent(n[1], name)
  of nnkBreakStmt:
    false
  of nnkTypeSection:
    for def in n:
      if def.kind == nnkTypeDef and def.len >= 3 and usesIdent(def[2], name):
        return true
    false
  of nnkObjectTy, nnkTupleTy:
    typeFieldsUse(n, name)
  of nnkStmtList, nnkStmtListExpr:
    stmtListUses(n, name)
  of nnkElifBranch, nnkElifExpr, nnkWhileStmt:
    if n.len < 2:
      return false
    if usesIdent(n[0], name):
      return true
    # Condition expression (`if (let ev = ...; ...)`) shadows `name` in body.
    not stmtListBinds(n[0], name) and usesIdent(n[1], name)
  of nnkLetSection, nnkVarSection, nnkConstSection:
    sectionUses(n, name)
  of nnkForStmt:
    if n.len >= 3 and usesIdent(n[^2], name):
      return true
    for i in 0 ..< n.len - 2:
      if patternBinds(n[i], name):
        return false # Loop variable shadows `name` in loop body.
    n.len >= 1 and usesIdent(n[^1], name)
  of nnkExceptBranch:
    exceptBranchUses(n, name)
  of nnkProcTy, nnkIteratorTy:
    var hidden = false
    n.len > 0 and n[0].kind == nnkFormalParams and
      paramsUse(n[0], name, paramsHide = false, hidden)
  of nnkLambda, nnkDo, nnkProcDef, nnkFuncDef, nnkIteratorDef, nnkTemplateDef, nnkMacroDef:
    routineUses(n, name)
  else:
    anyChildUses(n, name)
