## Compile-time AST and type helpers shared by `fsm_uml`, `fsm_declaration`,
## `fsm_implementation`, and `fsm_driver`: the types of a machine, the
## qualification of names, and the checks of the place where a macro stands.
##
## Invariants:
## * A machine type is `FsmMachine[S, T, G, E]` below any number of plain and
##   generic aliases, up to `aliasHopLimit`. `machineType` alone resolves it.
## * The names of an enum come from its type, so a macro works with a selective
##   import and with `import nil` too.
## * A qualified name keeps the line info of the name that the user wrote.
## * A check that needs the scope of the user (`freeNameCheck`,
##   `topLevelCheck`) is code that the macro emits, because a macro cannot see
##   that scope.

import std/[macros, strutils]
import ../fsm_core
import ./nodes

const aliasHopLimit = 16
  ## How many more type aliases `machineType` follows after the first step,
  ## so that a cycle of aliases ends the search and not the compiler.

proc substGeneric(n: NimNode, params: seq[NimNode], args: seq[NimNode]): NimNode =
  ## A copy of the type `n` with each generic parameter replaced by its argument.
  if n.kind in {nnkSym, nnkIdent}:
    for i, p in params:
      let matches =
        if n.kind == nnkSym and p.kind == nnkSym:
          n == p
        else:
          n.eqIdent(p)
      if matches:
        return args[i].copyNimTree
    return n
  if n.kind == nnkDotExpr and n.len == 2:
    # A qualified symbol (`mod.Type`) never names a generic parameter on its RHS.
    result = copyNimNode(n)
    result.add(substGeneric(n[0], params, args), n[1])
    return result
  result = copyNimNode(n)
  for child in n:
    result.add(substGeneric(child, params, args))

proc unwrapDot(n: NimNode): NimNode =
  ## Unwraps module qualifiers (`mod.Sym` -> `Sym`) on resolved symbols.
  result = n
  while result.kind == nnkDotExpr and result.len == 2 and result[1].kind == nnkSym:
    result = result[1]

proc instantiatedAlias(n: NimNode): NimNode =
  ## The right side of the generic alias that `n` (`Alias[A, B]`) names, with
  ## the arguments of `n` in place. `nil` when `n` names no generic alias.
  let impl = unwrapDot(n[0]).getImpl
  if impl.kind != nnkTypeDef or impl[1].kind != nnkGenericParams:
    return nil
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
  if params.len != actuals.len:
    return nil
  substGeneric(impl[2], params, actuals)

proc isMachineExpr(n: NimNode): bool =
  ## True for `FsmMachine[S, T, G, E]`.
  n.kind == nnkBracketExpr and unwrapDot(n[0]).eqIdent("FsmMachine") and n.len == 5

proc machineType*(t: NimNode): NimNode =
  ## Resolves `t` (a machine value or type, possibly through plain or generic
  ## type aliases) to its `FsmMachine[S, T, G, E]` bracket expression, or `nil`.
  var n = t.getTypeInst.skipTypeDesc
  for _ in 0 .. aliasHopLimit:
    if n.isTypeDesc:
      n = n[1]
      continue
    if n.isMachineExpr:
      return n
    if n.kind == nnkSym:
      let impl = n.getImpl
      if impl.kind == nnkTypeDef:
        n = impl[2]
      else:
        n = n.getTypeInst
    elif n.kind == nnkDotExpr and n.len == 2 and n[1].kind == nnkSym:
      n = n[1]
    elif n.kind == nnkBracketExpr and unwrapDot(n[0]).kind == nnkSym:
      let target = instantiatedAlias(n)
      if target.isNil:
        break
      n = target
    else:
      let next = n.getTypeInst
      if next.kind != nnkEmpty and next != n:
        n = next
      else:
        break
  if n.isMachineExpr: n else: nil

proc isMachineTypeDesc*(t: NimNode): bool =
  ## True if `t` is a type (`typedesc[FsmMachine[...]]`) rather than a value.
  t.getTypeInst.isTypeDesc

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
    result.add(unwrapDot(n[i]))

proc enumNames*(t: NimNode, place: NimNode): seq[string] =
  ## Returns the value names of enum type `t` (empty for `FsmNoGuard`/`FsmNoEffect`).
  var enumType = t
  let inst = t.getTypeInst
  if inst.isTypeDesc:
    enumType = inst[1]
  if sameType(enumType, bindSym"FsmNoGuard") or
      sameType(enumType, bindSym"FsmNoEffect"):
    return
  var impl = enumType.getTypeImpl
  if impl.isTypeDesc:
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

proc freeNameCheck*(
    name, kind, machineName: string, place: NimNode, subject = "the machine"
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
  check.withPlace(place)

proc fefsmSeesScope*[T](scope: typedesc[T]): bool {.compileTime.} =
  ## True when the `fefsmScopeMarker` overload for `T` is visible from the top
  ## level of the module that calls this proc. The compiler instantiates a
  ## generic proc in the top-level scope of the module, so it does not see a
  ## marker that a proc body or a block declares.
  mixin fefsmScopeMarker
  compiles(fefsmScopeMarker(T))

proc topLevelCheck*(macroName: string, place: NimNode): NimNode =
  ## Emits a compile-time error at `place` if the code that follows is below the
  ## top level of a module. `machine`, `implement` and `drive` declare exported
  ## symbols, and without this check the compiler stops with "'export' is only
  ## allowed at top level" at a line of the library. A `when` branch at the top
  ## level opens no scope, and the check passes there.
  let scope = genSym(nskType, "FefsmScope")
  let marker = ident"fefsmScopeMarker"
  let sees = bindSym"fefsmSeesScope"
  let message = newLit(
    "`" & macroName &
      "` declares exported symbols, so it works only at the top level of a module; move it out of the proc, block, or `test` body"
  )
  let check = quote:
    type `scope` {.used.} = object
    proc `marker`(scope: typedesc[`scope`]) {.used.} =
      discard
    when not `sees`(`scope`):
      {.error: `message`.}
  check.withPlace(place)

# --- Exits from the block of a builder --------------------------------------------

proc refuseEarlyExit*(n: NimNode, canBreak = false, canReturn = false) =
  ## Stops at an unlabelled `break` outside any loop or block of `n`, and at a
  ## bare `return` unless `canReturn`. `machine` and `build` wrap `n` in a block
  ## whose last expression is the machine; either statement would leave that
  ## block early and return an empty machine silently. Nested routines have
  ## their own control flow.
  case n.kind
  of nnkReturnStmt:
    if n[0].kind != nnkEmpty:
      refuseEarlyExit(n[0], canBreak, canReturn)
    elif not canReturn:
      error(
        "a bare `return` would give an empty machine; put the lines after it in an `else` branch",
        n,
      )
  of nnkBreakStmt:
    if n[0].kind == nnkEmpty and not canBreak:
      error("a bare `break` outside a loop or block would give an empty machine", n)
  of nnkForStmt, nnkWhileStmt, nnkBlockStmt, nnkBlockExpr:
    for i, child in n:
      refuseEarlyExit(child, canBreak or i == n.len - 1, canReturn)
  of nnkProcDef, nnkFuncDef, nnkIteratorDef, nnkTemplateDef, nnkMethodDef,
      nnkConverterDef, nnkMacroDef, nnkLambda, nnkDo:
    discard
  of nnkInfix:
    if not (n.len == 3 and n[0].eqIdent("=>")):
      for child in n:
        refuseEarlyExit(child, canBreak, canReturn)
  else:
    for child in n:
      refuseEarlyExit(child, canBreak, canReturn)

# --- Spellings of 1.x -----------------------------------------------------------

proc refuseRegion*(line: NimNode, inText = false) =
  ## Stops at `region name = {States}`, the spelling of `group` before 2.0.0, and
  ## at `region name.entry / {Effects}`. The text that `addText` reads (`inText`)
  ## has the word `group` before such a mark, and a block has the mark alone.
  if line.kind notin {nnkCommand, nnkCall} or line.len != 2 or
      line[0].kind != nnkIdent or cmpIgnoreCase($line[0], "region") != 0:
    return
  let definition = line[1]
  if definition.kind == nnkExprEqExpr and definition[0].kind == nnkIdent:
    error(
      "`region` was renamed to `group` in 2.0.0; write `group " & $definition[0] &
        " = ...`",
      line,
    )
  if definition.kind == nnkInfix and definition[0].eqIdent("/"):
    let mark = slashRoot(definition)
    if mark.kind == nnkDotExpr and
        (mark[1].eqIdent("entry") or mark[1].eqIdent("exit")):
      error(
        "`region` was renamed to `group` in 2.0.0; write `" &
          (if inText: "group " else: "") & mark.repr & " / ...`",
        line,
      )

proc refuseNotGuard*(guard: NimNode) =
  ## Stops at `not Guard`. The negation of a guard has the one form `!Guard`.
  if guard.kind == nnkPrefix and guard[0].eqIdent("not"):
    error(
      "`not` does not negate a guard; write `!" & guard[1].repr & "`", guard
    )

proc refuseGroupSyntax*(line: NimNode) =
  ## Stops at a `group` line that declares no group.
  error(
    "`group` syntax is `group name = {StateA, StateB}`; its effects are `name.entry / {Effect}` and `name.exit / {Effect}`",
    line,
  )

# A macro cannot tell whether an effect operand is one effect or a set. It
# emits `fefsmEffectSet(operand)`, and the compiler takes the right overload.

func fefsmEffectSet*[E](effects: set[E]): set[E] {.inline.} =
  effects

func fefsmEffectSet*[E: enum](effect: E): set[E] {.inline.} =
  {effect}
