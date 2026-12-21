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
## * `withExitMarks` reads code before the compiler does. It knows the ways out that
##   stand in the code, and not the ones that a template or a macro adds.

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
  of nnkVarTuple, nnkTupleConstr, nnkPar:
    for part in target:
      patternNames(part, into)
  else:
    discard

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
  ## that unpacks a tuple (`const (a, b) = ...`) binds its names only with
  ## `constTuples`: `build` reads such a section, and `machine` does not.
  for def in section:
    let binds =
      if section.kind == nnkConstSection:
        def.kind == nnkConstDef or (constTuples and def.kind == nnkVarTuple)
      else:
        def.kind in {nnkIdentDefs, nnkVarTuple}
    if binds:
      for name in bindingNames(def):
        result.addName(name)

proc loopNames*(loop: NimNode): seq[string] =
  ## The loop variables of a `for` statement. Its last two children are the
  ## iterated expression and the body.
  for i in 0 ..< loop.len - 2:
    patternNames(loop[i], result)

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
    if branch.kind in {nnkElifBranch, nnkElse} and branch.len > 0:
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

# --- Ways out of a block --------------------------------------------------------

type
  ExitMarks* = object
    ## The calls that `withExitMarks` puts into a block of code.
    jump*: NimNode ## Before a `break` or a `continue` that leaves the block.
    leave*: NimNode ## Before a `return`.
    fail*: NimNode ## Before a `raise`.
    cleanup*: NimNode
      ## Takes the code of a `finally` or a `defer` as one more argument.

  Enclosing = object
    ## What stands around a statement inside of the block.
    loop: bool ## A loop: a `continue` stays in the block.
    breakable: bool ## A loop or a `block`: a `break` with no label stays in it too.
    labels: seq[NimNode] ## The labels of these `block` statements.

proc breaksOut(n: NimNode, around: Enclosing): bool =
  ## True when the `break` or `continue` statement `n` leaves the block of code.
  if n.kind == nnkContinueStmt:
    return not around.loop
  if n[0].kind == nnkEmpty:
    return not around.breakable
  for label in around.labels:
    if label.eqIdent(n[0]):
      return false
  true

proc markReturn(n: NimNode, marks: ExitMarks): NimNode =
  ## The `return` statement `n` behind its mark. The value can raise, so it comes
  ## before the mark. The compiler makes the same assignment of a `return` with a
  ## value, so the value keeps its type. A name or a literal raises nothing.
  result = newStmtList()
  if n[0].kind notin AtomicNodes:
    let value = n[0]
    result.add(
      if value.kind == nnkAsgn: value
      else: newNimNode(nnkAsgn, n).add(ident"result", value)
    )
    n[0] = newEmptyNode()
  result.add(marks.leave.withPlace(n), n)

proc markAll(n: NimNode, marks: ExitMarks, around: Enclosing): NimNode =
  ## The work of `withExitMarks`. It changes the children of `n` in place.
  result = n
  var inside = around
  case n.kind
  of RoutineNodes:
    return # A `return` in it ends the routine and not the block.
  of nnkForStmt, nnkWhileStmt:
    inside.loop = true
    inside.breakable = true
  of nnkBlockStmt, nnkBlockExpr:
    inside.breakable = true
    inside.labels.add(n[0])
  else:
    discard
  for i in 0 ..< n.len:
    # The body of a loop or of a `block` is its last child.
    n[i] = markAll(n[i], marks, if i == n.len - 1: inside else: around)
  case n.kind
  of nnkReturnStmt:
    result = n.markReturn(marks)
  of nnkBreakStmt, nnkContinueStmt:
    if n.breaksOut(around):
      result = newStmtList(marks.jump.withPlace(n), n)
  of nnkRaiseStmt:
    result = newStmtList(marks.fail.withPlace(n), n)
  of nnkFinally, nnkDefer:
    n[0] = newStmtList(marks.cleanup.withPlace(n).add(n[0]))
  else:
    discard

proc withExitMarks*(body: NimNode, marks: ExitMarks): NimNode =
  ## A copy of `body` with the calls of `marks` at each way out of `body`. A routine
  ## inside of `body` stays as it is.
  markAll(body.copyNimTree, marks, Enclosing())
