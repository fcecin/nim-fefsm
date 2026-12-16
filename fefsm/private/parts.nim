## Compile-time AST and type helpers shared by `fsm_uml`, `fsm_declaration`,
## `fsm_implementation`, and `fsm_driver`.

import std/macros
import ../fsm_core

proc substGeneric(n: NimNode, params: seq[NimNode], args: seq[NimNode]): NimNode =
  if n.kind in {nnkSym, nnkIdent}:
    for i, p in params:
      if n.eqIdent(p):
        return args[i].copyNimTree
    return n
  result = copyNimNode(n)
  for ch in n:
    result.add(substGeneric(ch, params, args))

proc machineType*(t: NimNode): NimNode =
  ## Resolves `t` (a machine value or type, possibly through plain or generic
  ## type aliases) to its `FsmMachine[S, T, G, E]` bracket expression, or `nil`.
  var n = t.getTypeInst
  if n.kind == nnkBracketExpr and n[0].eqIdent("typeDesc"):
    n = n[1]
  for _ in 0 .. 16:
    if n.kind == nnkBracketExpr and n[0].eqIdent("typeDesc"):
      n = n[1]
      continue
    if n.kind == nnkBracketExpr and n[0].eqIdent("FsmMachine") and n.len == 5:
      return n
    if n.kind == nnkSym:
      let impl = n.getImpl
      if impl.kind == nnkTypeDef:
        n = impl[2]
      else:
        n = n.getTypeInst
    elif n.kind == nnkDotExpr and n.len == 2 and n[1].kind == nnkSym:
      n = n[1]
    elif n.kind == nnkBracketExpr and n[0].kind == nnkSym:
      let impl = n[0].getImpl
      if impl.kind == nnkTypeDef and impl[1].kind == nnkGenericParams:
        var params: seq[NimNode]
        for def in impl[1]:
          if def.kind in {nnkSym, nnkIdent}:
            params.add(def)
          elif def.kind == nnkIdentDefs:
            for i in 0 ..< def.len - 2:
              params.add(def[i])
        var actuals: seq[NimNode]
        for i in 1 ..< n.len:
          actuals.add(n[i])
        if params.len == actuals.len:
          n = substGeneric(impl[2], params, actuals)
          continue
      break
    else:
      let next = n.getTypeInst
      if next.kind != nnkEmpty and next != n:
        n = next
      else:
        break
  if n.kind != nnkBracketExpr or not n[0].eqIdent("FsmMachine") or n.len != 5:
    return nil
  n

proc isMachineTypeDesc*(t: NimNode): bool =
  ## True if `t` is a type (`typedesc[FsmMachine[...]]`) rather than a value.
  let ty = t.getTypeInst
  ty.kind == nnkBracketExpr and ty[0].eqIdent("typeDesc")

proc machineArgs*(t: NimNode): seq[NimNode] =
  ## Extracts the four enum type symbols `[S, T, G, E]` of `FsmMachine[S, T, G, E]`.
  if t.kind in {nnkClosedSymChoice, nnkOpenSymChoice}:
    for choice in t:
      if not machineType(choice).isNil:
        error(
          "`" & $t[0] &
            "` is ambiguous here; qualify it with its module name (e.g. `mymodule." &
            $t[0] & "`)",
          t,
        )
    error("`" & $t[0] & "` is not a FsmMachine", t)
  let n = machineType(t)
  if n.isNil:
    error(
      "`" & t.repr & "` is not a FsmMachine; expected a type `FsmMachine[S, T, G, E]`",
      t,
    )
  for i in 1 .. 4:
    result.add(n[i])

proc hasName*(names: openArray[string], name: string): bool =
  ## True if `names` contains `name` under Nim identifier equality.
  for known in names:
    if known.eqIdent(name):
      return true
  false

proc enumNames*(t: NimNode, place: NimNode): seq[string] =
  ## Returns the value names of enum type `t` (empty for `FsmNoGuard`/`FsmNoEffect`).
  var ty = t
  let inst = t.getTypeInst
  if inst.kind == nnkBracketExpr and inst[0].eqIdent("typeDesc"):
    ty = inst[1]
  if sameType(ty, bindSym"FsmNoGuard") or sameType(ty, bindSym"FsmNoEffect"):
    return
  var impl = ty.getTypeImpl
  if impl.kind == nnkBracketExpr and impl[0].eqIdent("typeDesc"):
    impl = impl[1].getTypeImpl
  if impl.kind != nnkEnumTy:
    error("`" & t.repr & "` must be an enum type", place)
  for field in impl[1 ..^ 1]:
    case field.kind
    of nnkIdent, nnkSym:
      result.add($field)
    of nnkEnumFieldDef:
      result.add($field[0])
    else:
      discard

proc qualifiedBy*(
    n: NimNode, prefix: NimNode, isName: proc(name: string): bool {.raises: [].}
): NimNode =
  ## Qualifies matching identifiers inside a name or set expression as `Prefix.Name`.
  case n.kind
  of nnkIdent:
    if isName($n):
      result = newDotExpr(prefix, ident($n))
    else:
      result = copyNimNode(n)
    result.copyLineInfo(n)
  of nnkCurly, nnkPar:
    result = copyNimNode(n)
    for child in n:
      result.add(qualifiedBy(child, prefix, isName))
  of nnkInfix:
    result = copyNimNode(n)
    result.add(
      n[0], qualifiedBy(n[1], prefix, isName), qualifiedBy(n[2], prefix, isName)
    )
  of nnkPrefix:
    result = copyNimNode(n)
    result.add(n[0], qualifiedBy(n[1], prefix, isName))
  else:
    result = n

proc qualified*(n: NimNode, names: openArray[string], prefix: NimNode): NimNode =
  ## Qualifies any identifier in `names` within `n` as `Prefix.Name`.
  let known = @names
  qualifiedBy(
    n,
    prefix,
    proc(name: string): bool {.raises: [].} =
      known.hasName(name),
  )

proc withPlace*(n, place: NimNode): NimNode =
  ## Returns a copy of `n` (or sets line info on nodes lacking it) with
  ## `place`'s line info without mutating shared AST subtrees.
  result = n.copyNimTree
  proc stamp(node: NimNode) =
    node.copyLineInfo(place)
    for child in node:
      stamp(child)
  stamp(result)

proc freeNameCheck*(
    name, kind, machineName: string, at: NimNode, subject = "the machine"
): NimNode =
  ## Emits a compile-time error if `name` is already declared in the current scope.
  let message =
    "machine `" & machineName & "` declares " & kind & " `" & name &
    "`, which is already declared in this scope; rename " & subject
  let check = nnkWhenStmt.newTree(
    nnkElifBranch.newTree(
      newCall(bindSym"declaredInScope", ident(name)),
      nnkPragma.newTree(nnkExprColonExpr.newTree(ident"error", newLit(message))),
    )
  )
  check.withPlace(at)

proc patternBinds(pat: NimNode, name: string): bool =
  var sym = pat
  while sym.kind in {nnkPragmaExpr, nnkPostfix}:
    sym = if sym.kind == nnkPragmaExpr: sym[0] else: sym[1]
  case sym.kind
  of nnkIdent:
    sym.eqIdent(name)
  of nnkVarTuple, nnkTupleConstr, nnkPar:
    for ch in sym:
      if patternBinds(ch, name):
        return true
    false
  of nnkExprColonExpr:
    sym.len >= 1 and patternBinds(sym[0], name)
  else:
    false

proc defBinds(def: NimNode, name: string): bool =
  case def.kind
  of nnkIdentDefs:
    for i in 0 ..< def.len - 2:
      if patternBinds(def[i], name):
        return true
    false
  of nnkVarTuple:
    for i in 0 ..< def.len - 1:
      if patternBinds(def[i], name):
        return true
    false
  of nnkConstDef:
    def.len >= 1 and patternBinds(def[0], name)
  else:
    false

proc identDefsBinds(section: NimNode, name: string): bool =
  for def in section:
    if defBinds(def, name):
      return true
  false

proc usesIdent*(n: NimNode, name: string): bool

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
      inc i
      let start = i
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
          inc i
          continue
        if colonAt >= 0:
          # Inside format spec after `:`: stop at first unescaped close delimiter.
          if ch == closeCh:
            break
          inc i
          continue
        if ch == '"':
          inString = true
        elif ch == '\'' and (i == start or s[i - 1] notin {'0' .. '9', 'a' .. 'z', 'A' .. 'Z', '_'}):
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
      if i < s.len and s[i] == closeCh:
        let stop = if colonAt >= 0: colonAt else: i
        var exprText = s[start ..< stop]
        while exprText.len > 0 and exprText[^1] in {' ', '\t', '='}:
          exprText.setLen(exprText.len - 1)
        if exprText.len > 0:
          try:
            let parsed = parseExpr(exprText)
            if usesIdent(parsed, name):
              return true
          except ValueError:
            # Conservative fallback: scan identifier tokens inside the slice.
            var j = 0
            while j < exprText.len:
              if exprText[j] in {'a' .. 'z', 'A' .. 'Z', '_'}:
                let tokStart = j
                while j < exprText.len and
                    exprText[j] in {'a' .. 'z', 'A' .. 'Z', '0' .. '9', '_'}:
                  inc j
                if exprText[tokStart ..< j].eqIdent(name):
                  return true
              else:
                inc j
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

proc fmtDelims(args: NimNode, startIdx: int): tuple[openCh, closeCh: char] =
  result = ('{', '}')
  if args.len > startIdx and args[startIdx].kind == nnkCharLit:
    result.openCh = char(args[startIdx].intVal)
  if args.len > startIdx + 1 and args[startIdx + 1].kind == nnkCharLit:
    result.closeCh = char(args[startIdx + 1].intVal)

proc stmtListBinds(n: NimNode, name: string): bool
proc whenBindsAll(n: NimNode, name: string): bool =
  var hasElse = false
  for br in n:
    if br.kind == nnkElse:
      hasElse = true
      if not stmtListBinds(br[^1], name):
        return false
    elif br.kind == nnkElifBranch:
      if not stmtListBinds(br[^1], name):
        return false
  hasElse

proc stmtListBinds(n: NimNode, name: string): bool =
  case n.kind
  of nnkStmtList, nnkStmtListExpr:
    for ch in n:
      if ch.kind in {nnkLetSection, nnkVarSection, nnkConstSection}:
        if identDefsBinds(ch, name):
          return true
      elif ch.kind == nnkWhenStmt and whenBindsAll(ch, name):
        return true
    false
  of nnkLetSection, nnkVarSection, nnkConstSection:
    identDefsBinds(n, name)
  of nnkWhenStmt:
    whenBindsAll(n, name)
  else:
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
    if n.len == 2 and n[1].kind == nnkIdent and n[1].eqIdent("fmt"):
      var pat: string
      if extractStaticStr(n[0], pat):
        return formatStrUsesIdent(pat, name)
    usesIdent(n[0], name)
  of nnkCallStrLit:
    if n.len >= 2 and isFmtCallee(n[0]) and isStrLitNode(n[1]):
      if n[0].kind == nnkDotExpr and usesIdent(n[0][0], name):
        return true
      return formatStrUsesIdent(n[1].strVal, name)
    for child in n:
      if usesIdent(child, name):
        return true
    false
  of nnkCall, nnkCommand:
    if n.len >= 1 and isFmtCallee(n[0]):
      # Method-call style `"<ev.id>".fmt('<', '>')` or `("a" & "{ev.id}").fmt(...)`
      if n[0].kind == nnkDotExpr:
        var pat: string
        if extractStaticStr(n[0][0], pat):
          let (openCh, closeCh) = fmtDelims(n, 1)
          if formatStrUsesIdent(pat, name, openCh, closeCh):
            return true
          for i in 1 ..< n.len:
            if usesIdent(n[i], name):
              return true
          return false
        if usesIdent(n[0][0], name):
          return true
      # Function-call style `fmt("<ev.id>", '<', '>')` or `fmt("a" & "{ev.id}")`
      if n.len >= 2:
        var pat: string
        if extractStaticStr(n[1], pat):
          let (openCh, closeCh) = fmtDelims(n, 2)
          if formatStrUsesIdent(pat, name, openCh, closeCh):
            return true
          for i in 2 ..< n.len:
            if usesIdent(n[i], name):
              return true
          return false
    for child in n:
      if usesIdent(child, name):
        return true
    false
  of nnkPrefix:
    if n.len >= 2 and n[0].kind == nnkIdent and n[0].eqIdent("&"):
      var pat: string
      if extractStaticStr(n[1], pat):
        return formatStrUsesIdent(pat, name)
    for child in n:
      if usesIdent(child, name):
        return true
    false
  of nnkInfix:
    # Handle `std/sugar` lambdas like `ev => ev.ok`, `(ev: int) => ev + 1`,
    # `(ev: int) -> int => ev + 1`, `(ev, x) => ev.ok`.
    if n.len >= 3 and n[0].kind == nnkIdent and n[0].eqIdent("=>"):
      var params = n[1]
      if params.kind == nnkInfix and params.len >= 3 and params[0].eqIdent("->"):
        if usesIdent(params[2], name):
          return true
        params = params[1]
      if params.kind == nnkTupleConstr or params.kind == nnkPar:
        for ch in params:
          if ch.kind == nnkExprColonExpr and ch.len >= 2 and usesIdent(ch[1], name):
            return true
      elif params.kind == nnkExprColonExpr and params.len >= 2 and usesIdent(params[1], name):
        return true
      if patternBinds(params, name):
        return false
      return usesIdent(n[2], name)
    for child in n:
      if usesIdent(child, name):
        return true
    false
  of nnkTableConstr:
    for ch in n:
      if ch.kind == nnkExprColonExpr:
        if usesIdent(ch[0], name) or usesIdent(ch[1], name):
          return true
      elif usesIdent(ch, name):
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
    for ch in n:
      if ch.kind == nnkRecList:
        for field in ch:
          if field.kind == nnkIdentDefs and field.len >= 2 and usesIdent(field[^2], name):
            return true
      elif ch.kind == nnkIdentDefs and ch.len >= 2 and usesIdent(ch[^2], name):
        return true
    false
  of nnkStmtList, nnkStmtListExpr:
    for ch in n:
      if ch.kind in {nnkLetSection, nnkVarSection, nnkConstSection}:
        if usesIdent(ch, name):
          return true
        if identDefsBinds(ch, name):
          return false # Shadowed for all subsequent statements in this block.
      elif ch.kind == nnkWhenStmt:
        if usesIdent(ch, name):
          return true
        if whenBindsAll(ch, name):
          return false # Every compile-time branch binds `name` in enclosing scope.
      elif ch.kind in {nnkProcDef, nnkFuncDef, nnkIteratorDef, nnkTemplateDef, nnkMacroDef}:
        if usesIdent(ch, name):
          return true
        if ch.len > 0 and patternBinds(ch[0], name):
          return false
      elif usesIdent(ch, name):
        return true
    false
  of nnkElifBranch, nnkElifExpr, nnkWhileStmt:
    if n.len >= 2:
      if usesIdent(n[0], name):
        return true
      if stmtListBinds(n[0], name):
        return false # Condition expression (`if (let ev = ...; ...)`) shadows `name` in body.
      return usesIdent(n[1], name)
    false
  of nnkLetSection, nnkVarSection:
    for def in n:
      if def.kind == nnkIdentDefs and def.len >= 3:
        if usesIdent(def[^2], name) or usesIdent(def[^1], name):
          return true
        if defBinds(def, name):
          return false
      elif def.kind == nnkVarTuple and def.len >= 2:
        if usesIdent(def[^1], name):
          return true
        if defBinds(def, name):
          return false
    false
  of nnkConstSection:
    for def in n:
      if def.kind == nnkConstDef and def.len >= 3:
        if usesIdent(def[1], name) or usesIdent(def[2], name):
          return true
        if defBinds(def, name):
          return false
    false
  of nnkForStmt:
    if n.len >= 3 and usesIdent(n[^2], name):
      return true
    for i in 0 ..< n.len - 2:
      if patternBinds(n[i], name):
        return false # Loop variable shadows `name` in loop body.
    n.len >= 1 and usesIdent(n[^1], name)
  of nnkExceptBranch:
    var shadowed = false
    for i in 0 ..< n.len - 1:
      let spec = n[i]
      if spec.kind == nnkInfix and spec[0].eqIdent("as") and spec.len >= 3:
        if usesIdent(spec[1], name):
          return true
        if patternBinds(spec[2], name):
          shadowed = true
      elif usesIdent(spec, name):
        return true
    if shadowed:
      return false
    n.len >= 1 and usesIdent(n[^1], name)
  of nnkProcTy, nnkIteratorTy:
    if n.len > 0 and n[0].kind == nnkFormalParams:
      let fp = n[0]
      if fp.len > 0 and usesIdent(fp[0], name):
        return true
      for i in 1 ..< fp.len:
        let def = fp[i]
        if def.kind == nnkIdentDefs and def.len >= 3:
          if usesIdent(def[^2], name) or usesIdent(def[^1], name):
            return true
    false
  of nnkLambda, nnkDo, nnkProcDef, nnkFuncDef, nnkIteratorDef, nnkTemplateDef, nnkMacroDef:
    var shadowed = false
    if n.len > 3 and n[3].kind == nnkFormalParams:
      let fp = n[3]
      if fp.len > 0 and usesIdent(fp[0], name):
        return true
      for i in 1 ..< fp.len:
        let def = fp[i]
        if def.kind == nnkIdentDefs and def.len >= 3:
          if not shadowed and (usesIdent(def[^2], name) or usesIdent(def[^1], name)):
            return true
          if defBinds(def, name):
            shadowed = true
    if shadowed:
      return false
    n.len >= 7 and usesIdent(n[6], name)
  else:
    for child in n:
      if usesIdent(child, name):
        return true
    false

template fefsmRegions*(names: static string) {.pragma.}
  ## Internal compile-time metadata pragma attached to `machine`-generated state
  ## enums so `drive` can verify region names across selective and `import nil`
  ## module imports without relying on unqualified lexical visibility.

func fefsmEffectSet*[E](effects: set[E]): set[E] {.inline.} =
  effects

func fefsmEffectSet*[E: enum](effect: E): set[E] {.inline.} =
  {effect}
