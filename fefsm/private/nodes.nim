## Leaf helpers on syntax trees and name lists, shared by the macros of the
## library. This module imports only `std/macros`, so each other module can
## import it.
##
## Invariants:
## * No helper changes a node that it receives. `withPlace` gives a copy.
## * A name list holds each name one time. Two names are the same name when
##   `eqIdent` says so: the first letter must agree, and the rest is compared
##   with no regard to letter case or underscores.
## * No helper reports an error. The caller knows the message and its place.
## * A `Scope` is a value. A walker copies it at each block that opens a Nim
##   scope, so a name bound in the block is not known after the block.

import std/macros

# --- Name lists ---------------------------------------------------------------

proc hasName*(names: openArray[string], name: string): bool =
  ## True if `names` contains `name` under Nim identifier equality.
  for known in names:
    if known.eqIdent(name):
      return true
  false

proc addName*(names: var seq[string], name: string) =
  ## Adds `name` to `names` unless the list has it.
  if not names.hasName(name):
    names.add(name)

proc dropNames(names: var seq[string], drop: openArray[string]) =
  ## Removes each name of `drop` from `names` and keeps the order of the rest.
  var kept: seq[string]
  for name in names:
    if not drop.hasName(name):
      kept.add(name)
  names = kept

# --- Names that a declaration binds -------------------------------------------

proc patternTarget*(pattern: NimNode): NimNode =
  ## The node that a declaration pattern binds, below its export marker and
  ## its pragmas: `x` for `x*` and for `x {.used.}`.
  result = pattern
  while result.kind in {nnkPragmaExpr, nnkPostfix}:
    result = if result.kind == nnkPragmaExpr: result[0] else: result[1]

proc patternNames(pattern: NimNode, into: var seq[string]) =
  ## Adds the names that `pattern` binds to `into`: one name, or each name of
  ## a tuple pattern such as `(a, (b, c))`.
  let target = patternTarget(pattern)
  case target.kind
  of nnkIdent:
    into.addName($target)
  of nnkAccQuoted:
    if target.len == 1 and target[0].kind == nnkIdent:
      into.addName($target[0])
  of nnkVarTuple, nnkTupleConstr, nnkPar:
    for part in target:
      patternNames(part, into)
  of nnkExprColonExpr:
    if target.len >= 1:
      patternNames(target[0], into)
  else:
    discard

proc patternNames*(pattern: NimNode): seq[string] =
  ## The names that `pattern` binds.
  patternNames(pattern, result)

proc bindingNames*(def: NimNode): seq[string] =
  ## The names that one definition of a `let`, `var` or `const` section binds.
  ## The last child of a definition is its value, and `nnkIdentDefs` has its
  ## type before the value.
  let patterns =
    case def.kind
    of nnkIdentDefs:
      def.len - 2
    of nnkVarTuple:
      def.len - 1
    of nnkConstDef:
      1
    else:
      0
  for i in 0 ..< patterns:
    patternNames(def[i], result)

proc sectionNames*(section: NimNode, constTuples = false): seq[string] =
  ## The names that a `let`, `var` or `const` section binds. A `const` section
  ## that unpacks a tuple (`const (a, b) = ...`) binds its names when
  ## `constTuples` is true.
  for def in section:
    let binds =
      if section.kind == nnkConstSection:
        def.kind == nnkConstDef or (constTuples and def.kind == nnkVarTuple)
      else:
        def.kind in {nnkIdentDefs, nnkVarTuple}
    if binds:
      for name in bindingNames(def):
        result.addName(name)

proc conditionNames*(condition: NimNode, guaranteedOnly = false): seq[string] =
  ## Names bound inside a condition expression (e.g. `if (let x = f(); x != A):`
  ## or `if (let x = f(); x).ord > 0:`). Walks through every subexpression that
  ## does not open its own lexical scope. When `guaranteedOnly` is true, only
  ## names bound on every compile-time path (ignoring untyped calls/templates
  ## and partial `when` expressions) are reported.
  case condition.kind
  of nnkStmtList, nnkStmtListExpr:
    for stmt in condition:
      if stmt.kind in {nnkLetSection, nnkVarSection, nnkConstSection}:
        for name in sectionNames(stmt, constTuples = true):
          result.addName(name)
        if stmt.kind != nnkConstSection:
          for name in conditionNames(stmt, guaranteedOnly):
            result.addName(name)
      else:
        for name in conditionNames(stmt, guaranteedOnly):
          result.addName(name)
  of nnkWhenStmt:
    var hasElse = false
    var branchLists: seq[seq[string]]
    for branch in condition:
      if branch.kind in {nnkElifBranch, nnkElse, nnkElifExpr, nnkElseExpr} and
          branch.len > 0:
        if branch.kind in {nnkElse, nnkElseExpr}:
          hasElse = true
        var names: seq[string]
        if branch[^1].kind in {nnkStmtList, nnkStmtListExpr}:
          for name in conditionNames(branch[^1], guaranteedOnly):
            names.addName(name)
        else:
          let stmt = branch[^1]
          if stmt.kind in {nnkLetSection, nnkVarSection, nnkConstSection}:
            for name in sectionNames(stmt, constTuples = true):
              names.addName(name)
            if stmt.kind != nnkConstSection:
              for name in conditionNames(stmt, guaranteedOnly):
                names.addName(name)
          else:
            for name in conditionNames(stmt, guaranteedOnly):
              names.addName(name)
        branchLists.add(names)
    if guaranteedOnly:
      if hasElse and branchLists.len > 0:
        for name in branchLists[0]:
          var inAll = true
          for i in 1 ..< branchLists.len:
            if not branchLists[i].hasName(name):
              inAll = false
              break
          if inAll:
            result.addName(name)
    else:
      for names in branchLists:
        for name in names:
          result.addName(name)
  of nnkBlockStmt, nnkBlockExpr, nnkIfStmt, nnkIfExpr,
      nnkCaseStmt, nnkTryStmt, nnkForStmt, nnkWhileStmt, nnkDefer, nnkStaticStmt,
      nnkProcDef, nnkFuncDef, nnkIteratorDef, nnkTemplateDef, nnkMethodDef,
      nnkConverterDef, nnkMacroDef, nnkLambda, nnkDo:
    discard
  of nnkInfix:
    if not (condition.len == 3 and condition[0].eqIdent("=>")):
      for child in condition:
        for name in conditionNames(child, guaranteedOnly):
          result.addName(name)
  of nnkCall, nnkCommand:
    # A call in untyped AST may be a template/macro that scopes or drops args.
    if guaranteedOnly:
      return
    if condition.len > 0 and condition[0].kind == nnkIdent and (
        condition[0].eqIdent("assert") or condition[0].eqIdent("doAssert") or
        condition[0].eqIdent("compiles") or condition[0].eqIdent("defined") or
        condition[0].eqIdent("declared") or condition[0].eqIdent("declaredInScope") or
        condition[0].eqIdent("typeof") or condition[0].eqIdent("sizeof")):
      return
    # A block that a call takes belongs to the called routine.
    for child in condition:
      if child.kind notin {
        nnkStmtList, nnkOfBranch, nnkElifBranch, nnkElse, nnkExceptBranch, nnkFinally
      }:
        for name in conditionNames(child, guaranteedOnly):
          result.addName(name)
  else:
    for child in condition:
      for name in conditionNames(child, guaranteedOnly):
        result.addName(name)

proc statementNames*(stmt: NimNode, guaranteedOnly = false): seq[string] =
  ## The names that a statement puts into the scope around it, besides the names
  ## that its own section declares. These are the locals of a `(;)` expression,
  ## which opens no scope (`let n = (let x = f(); x.ord)`), and the name of a
  ## template with no parameter, which needs no parentheses. A walker goes into a
  ## `when` statement and a pragma block itself.
  case stmt.kind
  of nnkTemplateDef:
    if stmt.len >= 4 and stmt[2].kind == nnkEmpty and stmt[3].len <= 1:
      result = patternNames(stmt[0])
  of nnkStmtList, nnkConstSection, nnkTypeSection, nnkWhenStmt, nnkPragmaBlock:
    discard
  else:
    result = conditionNames(stmt, guaranteedOnly)

proc loopNames*(loop: NimNode, guaranteedOnly = false): seq[string] =
  ## The names that the header of a `for` statement binds for its body. These are
  ## the locals of the iterated expression (`for x in (let xs = f(); xs):`) and
  ## the loop variables. The last two children of the statement are the iterated
  ## expression and the body.
  if loop.len >= 2:
    result = conditionNames(loop[^2], guaranteedOnly)
  for i in 0 ..< loop.len - 2:
    patternNames(loop[i], result)

proc lambdaNames*(params: NimNode): seq[string] =
  ## The parameters of a `std/sugar` lambda, from the left side of its `=>`:
  ## `x`, `(x, y: int)` or `(x: int) -> int`.
  var list = patternTarget(params)
  if list.kind == nnkInfix and list.len == 3 and list[0].eqIdent("->"):
    list = list[1]
  patternNames(list, result)

proc exceptNames*(branch: NimNode): seq[string] =
  ## The bound names of an `except` branch (e.g. `except E as e`).
  for i in 0 ..< branch.len - 1:
    let spec = branch[i]
    if spec.kind == nnkInfix and spec.len >= 3 and spec[0].eqIdent("as"):
      patternNames(spec[2], result)

proc isAndOr*(n: NimNode): bool =
  ## True for `a and b` and `a or b`. Nim reads the two operands in order in one
  ## scope, so a local of the left one (`(let x = f(); x > 0) and x < 9`) is
  ## known in the right one.
  n.kind == nnkInfix and n.len == 3 and (n[0].eqIdent("and") or n[0].eqIdent("or"))

# --- Scope --------------------------------------------------------------------

type Scope* = object
  ## The Nim names that are known at one point of a `machine` or `build` body.
  ## A macro does not read such a name as a state, a trigger, a guard or an
  ## effect of the machine.
  locals*: seq[string]
    ## Names that are not qualified: parameters, loop variables, the names of
    ## `let`, `var` and `const` sections, and the groups in scope.
  groups*: seq[string]
    ## Groups in scope. A local that is declared later with the name of a
    ## group hides the group.
  shadowed*: seq[string]
    ## Locals that hide an alias of the top level with the same name. A group
    ## that is declared later with that name is not such a local.

proc bindNames*(scope: var Scope, names: openArray[string]) =
  ## Declares `names` as locals. Each one hides a group and an alias of its name.
  for name in names:
    scope.locals.addName(name)
    scope.shadowed.addName(name)
  dropNames(scope.groups, names)

proc bindSection*(scope: var Scope, section: NimNode, constTuples = false) =
  ## Declares the names of a `let`, `var` or `const` section (see `sectionNames`).
  scope.bindNames(sectionNames(section, constTuples))

proc bindGroup*(scope: var Scope, name: string) =
  ## Declares the group `name`. It is a local too, because the macros emit a
  ## group as a `let` of its state set.
  scope.groups.addName(name)
  scope.locals.addName(name)
  dropNames(scope.shadowed, [name])

proc nonGroupLocals*(scope: Scope): seq[string] =
  ## The locals that are not groups. A group name is a local only where a
  ## state set can stand. In the place of a trigger, a guard, an effect or a
  ## target state it does not hide a name of the machine.
  for name in scope.locals:
    if not scope.groups.hasName(name):
      result.add(name)

iterator branchStmts*(whenStmt: NimNode): NimNode =
  ## Each statement in the branches of a `when` statement. It opens no scope in
  ## Nim, so what a branch declares holds for the statements after the `when`.
  for branch in whenStmt:
    if branch.kind in {nnkElifBranch, nnkElse, nnkElifExpr, nnkElseExpr} and
        branch.len > 0:
      if branch[^1].kind in {nnkStmtList, nnkStmtListExpr}:
        for stmt in branch[^1]:
          yield stmt
      else:
        yield branch[^1]

# --- Shapes of nodes ----------------------------------------------------------

proc isTypeDesc*(n: NimNode): bool =
  ## True for `typedesc[T]`, as `getTypeInst` and `getTypeImpl` give the type
  ## of a type argument.
  n.kind == nnkBracketExpr and n.len == 2 and n[0].eqIdent("typedesc")

proc skipTypeDesc*(n: NimNode): NimNode =
  ## `T` for `typedesc[T]`, and `n` itself for each other node.
  if n.isTypeDesc: n[1] else: n

func slashRoot*(n: NimNode): NimNode =
  ## The leftmost operand of a chain of `/`: `a` for `a / b / c`.
  result = n
  while result.kind == nnkInfix and result[0].eqIdent("/"):
    result = result[1]

func splitSlash*(n: NimNode): tuple[root: NimNode, rhs: seq[NimNode]] =
  ## The leftmost operand of a chain of `/`, and the other operands from left
  ## to right: `(a, @[b, c])` for `a / b / c`.
  var reversed: seq[NimNode]
  var at = n
  while at.kind == nnkInfix and at[0].eqIdent("/"):
    reversed.add(at[2])
    at = at[1]
  result.root = at
  for i in countdown(reversed.high, 0):
    result.rhs.add(reversed[i])

proc withPlace*(n, place: NimNode): NimNode =
  ## A deep copy of `n` in which each node has the line info of `place`. An
  ## error or a `FsmCodeOrigin` that comes from the copy points to `place`.
  result = n.copyNimTree
  proc stamp(node: NimNode) =
    node.copyLineInfo(place)
    for child in node:
      stamp(child)
  stamp(result)
