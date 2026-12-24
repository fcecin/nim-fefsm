## Declarative `machine` macro for both fixed and parameterized state machines.
##
## A fixed machine generates pure enums (`NameState`, `NameTrigger`, optional
## `NameGuard` and `NameEffect`), `NameMachine`, exported aliases/groups, and a
## compile-time-verified constant `name`. It declares no arrow operators
## (call `useNotation` from `fefsm/fsm_uml` for standalone raw arrows):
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
##
## In a debug build, each call of such a builder verifies its result and raises
## `AssertionDefect` on a finding. `machine unchecked fetch(...)` declares a
## builder that never does so, for code that looks at the findings of a wrong
## variant itself. `-d:release` and `-d:danger` builds verify only with
## `-d:fefsmVerifyBuilders`, and `-d:fefsmNoVerifyBuilders` turns the check off in
## a debug build.
##
## `machine private turnstile:` and `machine private fetch(cache: bool):`
## generate the same declarations without exporting them. Both words together
## are `machine private unchecked fetch(...)`.

import std/[macros, strutils]
import ./[fsm_core, fsm_uml, fsm_verification]
import ./private/[contract, nodes, parts, uml_internal]

const
  fefsmVerifyBuilders {.booldefine.} = false
    ## `-d:fefsmVerifyBuilders` keeps the check of the builder results in
    ## `-d:release` and `-d:danger` builds.

  verifiesBuilders =
    fefsmVerifyBuilders or
    not (defined(release) or defined(danger) or defined(fefsmNoVerifyBuilders))
    ## Whether a builder that is not `unchecked` verifies its result.

type
  MachineNames = object
    ## The names and the type nodes that `machine` generates for one machine.
    exported: bool ## False for `machine private`.
    unchecked: bool ## True for `machine unchecked`: the builder verifies nothing.
    machineName: string
    prefix: string ## The machine name with a capital first letter.
    stateType, triggerType: NimNode
    guardName, effectName: string
    guardType, effectType: NimNode
      ## The enum identifiers or the placeholders `FsmNoGuard` and `FsmNoEffect`.
    effectNames: seq[string]
    machineVar: NimNode ## The variable of the block that builds the machine.

# --- Arrows ---------------------------------------------------------------------

proc qualifyEffects(
    c: Contract, n: NimNode, effectType: NimNode, locals: openArray[string] = []
): NimNode =
  ## Qualifies a set expression of effects. An empty set gets its type, because
  ## `{}` alone does not tell the compiler which `/` to take.
  if n.kind == nnkCurly and n.len == 0:
    result = nnkCall.newTree(
      nnkBracketExpr.newTree(bindSym"set", effectType), nnkCurly.newTree()
    )
    result.copyLineInfo(n)
    return result
  c.qualifySetExpr(n, effectType, locals)

const chainedSlashError =
  "chained `/` is not allowed because effects are an unordered set; write `/ {A, B}`"

proc qualifyExpr(
    c: Contract, names: MachineNames, n: NimNode, scope: Scope, inRoutine = false
): NimNode

proc effectOperand(
    c: Contract, n: NimNode, names: MachineNames, locals: openArray[string]
): NimNode =
  ## The effects after a `/`: a set expression of declared effects, or, in a
  ## parameterized machine, Nim code that computes effects. Such code, or a local,
  ## can give one effect or a set, and `fefsmEffectSet` takes both.
  if c.parameterized and isDynamicEffectNode(n):
    result = c.qualifyExpr(names, n, Scope(locals: @locals))
  else:
    c.expect(n, Effect, locals)
    result = c.qualifyEffects(n, names.effectType, locals)
    var bare = n
    while bare.kind == nnkPar and bare.len == 1:
      bare = bare[0]
    if bare.kind != nnkIdent or not locals.hasName($bare):
      return
  result = newCall(bindSym"fefsmEffectSet", result)
  result.copyLineInfo(n)

proc triggersOf(
    c: Contract, n: NimNode, triggerType: NimNode, locals: openArray[string]
): NimNode =
  ## The triggers of a label: one trigger, or a set expression of triggers.
  c.expect(n, Trigger, locals)
  if n.kind == nnkIdent and c.aliasIndex($n) < 0:
    c.qualify(n, triggerType, locals)
  else:
    c.qualifySetExpr(n, triggerType, locals)

proc guardedLabelOf(
    c: Contract, n: NimNode, names: MachineNames, locals: openArray[string]
): NimNode =
  ## Qualifies the guards of `Trigger[Guard, !Other]`, leaving locals alone.
  if n.len < 2:
    error("empty guard list `[]` is not allowed", n)
  result = newCall(
    bindSym"fefsmGuardLabel", c.triggersOf(n[0], names.triggerType, locals)
  )
  result.copyLineInfo(n)
  for guard in n[1 ..^ 1]:
    let (name, negated) = guardNameOf(guard)
    let qualified =
      if locals.hasName($name):
        name
      else:
        if not c.guardsLine.isNil and not c.declaredGuards.hasName($name):
          error(
            "`" & $name & "` is not declared in `guards` of `" & c.machineName & "`",
            name,
          )
        let dotted = newDotExpr(names.guardType, ident($name))
        dotted.copyLineInfo(name)
        dotted
    let term =
      if negated:
        newCall(bindSym"!", qualified)
      else:
        newCall(bindSym"fefsmGuardTerm", qualified)
    term.copyLineInfo(guard)
    result.add(term)

proc labelOf(
    c: Contract, n: NimNode, names: MachineNames, locals: openArray[string]
): NimNode =
  ## The label of a transition: `Trigger`, `Trigger[Guards]`, each with at most
  ## one `/ Effects` after it.
  if n.kind == nnkInfix and n[0].eqIdent("/"):
    if n[1].kind == nnkInfix and n[1][0].eqIdent("/"):
      error(chainedSlashError, n)
    let effects = c.effectOperand(n[2], names, locals)
    result = copyNimNode(n)
    result.add(bindSym"/", c.labelOf(n[1], names, locals), effects)
  elif n.kind == nnkBracketExpr:
    result = c.guardedLabelOf(n, names, locals)
  else:
    result = c.triggersOf(n, names.triggerType, locals)

proc statesOf(c: Contract, n: NimNode, stateType: NimNode, scope: Scope): NimNode =
  ## The source of an arrow or the subject of a state mark: one state, or a
  ## set expression of states. A local that hides an alias is one state.
  if n.kind == nnkIdent and (
    scope.shadowed.hasName($n) or
    (c.aliasIndex($n) < 0 and not scope.groups.hasName($n))
  ):
    c.qualify(n, stateType, scope.locals)
  else:
    c.qualifySetExpr(n, stateType, scope.locals, scope.groups)

func isStateMark(n: NimNode): bool =
  ## True for `Subject.entry / Effects` and `Subject.exit / Effects`.
  if n.kind != nnkInfix or not n[0].eqIdent("/"):
    return false
  let root = slashRoot(n)
  root.kind == nnkDotExpr and (root[1].eqIdent("entry") or root[1].eqIdent("exit"))

proc markOf(c: Contract, n: NimNode, names: MachineNames, scope: Scope): NimNode =
  ## The entry or exit effects of a state, of a set of states or of a group:
  ## `Subject.entry / Effects`.
  let (markNode, effectParts) = splitSlash(n)
  if effectParts.len > 1:
    error(chainedSlashError, n)
  let subject = markNode[0]
  let isExit = markNode[1].eqIdent("exit")
  if subject.kind == nnkIdent and scope.groups.hasName($subject):
    let mark =
      if isExit:
        bindSym"groupExit"
      else:
        bindSym"groupEntry"
    result = newCall(nnkBracketExpr.newTree(mark, names.stateType), newLit($subject))
  else:
    c.expect(subject, State, scope.locals)
    result = newCall(
      if isExit: bindSym"exit" else: bindSym"entry",
      c.statesOf(subject, names.stateType, scope),
    )
  result.copyLineInfo(markNode)
  if effectParts.len == 1:
    result = nnkInfix.newTree(
      bindSym"/", result, c.effectOperand(effectParts[0], names, scope.locals)
    )
    result.copyLineInfo(n)

proc sourceCall(names: MachineNames, source, label, place: NimNode): NimNode =
  ## Emits `fefsmSource[S, T, G, E](source, label)` without requiring `notation`.
  result = newCall(
    nnkBracketExpr.newTree(
      bindSym"fefsmSource",
      names.stateType,
      names.triggerType,
      names.guardType,
      names.effectType,
    ),
    source,
    label,
  )
  result.copyLineInfo(place)

proc arrowOf(c: Contract, n: NimNode, names: MachineNames, scope: Scope): NimNode =
  ## Rewrites one arrow of the block into the expression that `add` takes:
  ## a transition, an internal transition, or state/group effects.
  if n.kind == nnkInfix and n[0].eqIdent("-->"):
    let source = n[1]
    if source.kind != nnkInfix or not source[0].eqIdent("--"):
      error("expected transition syntax `From -- Trigger --> To`", n)
    c.expect(source[1], State, scope.locals)
    if n[2].kind != nnkIdent or scope.groups.hasName($n[2]) or
        (c.aliasIndex($n[2]) >= 0 and not scope.shadowed.hasName($n[2])):
      error("transition target must be a single state", n[2])
    if not scope.locals.hasName($n[2]):
      c.expect(n[2], State, scope.locals)
    let sourceStates = c.statesOf(source[1], names.stateType, scope)
    let target = c.qualify(n[2], names.stateType, scope.locals)
    let boundSource = names.sourceCall(
      sourceStates, c.labelOf(source[2], names, scope.locals), source
    )
    result = copyNimNode(n)
    result.add(bindSym"-->", boundSource, target)
  elif n.kind == nnkInfix and n[0].eqIdent("--"):
    c.expect(n[1], State, scope.locals)
    let sourceStates = c.statesOf(n[1], names.stateType, scope)
    result = names.sourceCall(
      sourceStates, c.labelOf(n[2], names, scope.locals), n
    )
  elif n.isStateMark:
    result = c.markOf(n, names, scope)
  else:
    error(
      "expected `initial`, `final`, `states`, `ambient`, `triggers`, `effects`, `guards`, `group`, `exclusive`, `exhaustive`, `oneOf`, `implies`, `const`, a transition, or state/group effects",
      n,
    )

proc addCallOf(
    c: Contract, names: MachineNames, arrow: NimNode, scope: Scope
): NimNode =
  ## `add(machine, arrow)` at the line of `arrow`, so the transition gets the
  ## line of the user as its `FsmCodeOrigin`.
  result = newCall(
    bindSym"add", names.machineVar, c.arrowOf(arrow, names, scope)
  )
  result.copyLineInfo(arrow)

proc constraintCall(
    c: Contract, names: MachineNames, constraint: ConstraintStmt
): NimNode =
  ## The call that adds a guard constraint to the machine.
  for guard in constraint.args:
    if not c.guardsLine.isNil and not c.declaredGuards.hasName($guard):
      error(
        "`" & $guard & "` is not declared in `guards` of `" & c.machineName & "`",
        guard,
      )
  let args = constraint.args
  if constraint.kind == ckImplies:
    if args[0].eqIdent(args[1]):
      error("`implies` requires two distinct guards", constraint.place)
    return newCall(
      bindSym"addImplies",
      names.machineVar,
      newDotExpr(names.guardType, ident($args[0])).withPlace(args[0]),
      newDotExpr(names.guardType, ident($args[1])).withPlace(args[1]),
    ).withPlace(constraint.place)
  let guards = nnkCurly.newTree()
  for guard in args:
    guards.add(newDotExpr(names.guardType, ident($guard)).withPlace(guard))
  let adder =
    case constraint.kind
    of ckExclusive, ckImplies: bindSym"addExclusive"
    of ckExhaustive: bindSym"addExhaustive"
    of ckOneOf: bindSym"addOneOf"
  newCall(adder, names.machineVar, guards).withPlace(constraint.place)

func requireVerified[S, T, G, E](m: FsmMachine[S, T, G, E], name: string) =
  ## Raises `AssertionDefect` when the result of the builder `name` has findings
  ## (including `TooManyGuards` or `SatLimitExceeded`).
  let findings = fsm_verification.verify(m)
  if system.len(findings) > 0:
    raiseAssert "machine `" & name & "` failed verification (" & $system.len(findings) &
      (if system.len(findings) == 1: " finding" else: " findings") & "):\n" &
      fsm_verification.`$`(findings)

func verifiedResult[S, T, G, E](
    m: FsmMachine[S, T, G, E], name: string
): FsmMachine[S, T, G, E] =
  ## Returns `m` after verifying it with `requireVerified`.
  requireVerified(m, name)
  m

# --- The block of a parameterized machine -------------------------------------

proc qualifyExpr(
    c: Contract, names: MachineNames, n: NimNode, scope: Scope, inRoutine = false
): NimNode =
  ## Qualifies the names of the machine in Nim code of the block: each state,
  ## trigger, guard and effect that no local, group or alias hides. Leaves
  ## field names, named-argument labels, the callee of a call, and the type of
  ## an object constructor or a `cast` as they are. Also wraps non-nested
  ## `return <expr>` values with `verifiedResult` when debug verification is on.
  case n.kind
  of nnkIdent:
    if not scope.locals.hasName($n) and not scope.groups.hasName($n) and
        c.aliasIndex($n) < 0:
      if c.states.hasName($n):
        return newDotExpr(names.stateType, ident($n)).withPlace(n)
      if c.triggers.hasName($n):
        return newDotExpr(names.triggerType, ident($n)).withPlace(n)
      if c.guards.hasName($n):
        return newDotExpr(names.guardType, ident($n)).withPlace(n)
      if names.effectNames.hasName($n):
        return newDotExpr(names.effectType, ident($n)).withPlace(n)
    return n
  of nnkDotExpr:
    result = copyNimNode(n)
    result.add(c.qualifyExpr(names, n[0], scope, inRoutine), n[1])
  of nnkTableConstr, nnkBracket:
    var inner = scope
    result = copyNimNode(n)
    for child in n:
      if child.kind == nnkExprColonExpr:
        var entry = copyNimNode(child)
        entry.add(c.qualifyExpr(names, child[0], inner, inRoutine))
        inner.bindNames(conditionNames(child[0]))
        entry.add(c.qualifyExpr(names, child[1], inner, inRoutine))
        inner.bindNames(conditionNames(child[1]))
        result.add(entry)
      else:
        result.add(c.qualifyExpr(names, child, inner, inRoutine))
        inner.bindNames(conditionNames(child))
  of nnkExprColonExpr, nnkExprEqExpr:
    result = copyNimNode(n)
    result.add(n[0], c.qualifyExpr(names, n[1], scope, inRoutine))
  of nnkCast, nnkObjConstr:
    # Child 0 is a type name (e.g. `Depot` or `mod.Depot`), never a machine value.
    result = copyNimNode(n)
    if n.len > 0:
      var inner = scope
      result.add(n[0])
      for i in 1 ..< n.len:
        result.add(c.qualifyExpr(names, n[i], inner, inRoutine))
        inner.bindNames(conditionNames(n[i]))
  of nnkPragma, nnkCallStrLit:
    result = n
  of nnkAccQuoted:
    if n.len == 1 and n[0].kind == nnkIdent:
      let q = c.qualifyExpr(names, n[0], scope, inRoutine)
      result = if q.kind == nnkDotExpr: q else: n
    else:
      result = n
  of nnkPrefix:
    result = copyNimNode(n)
    if n.len > 0:
      result.add(n[0])
      for i in 1 ..< n.len:
        result.add(c.qualifyExpr(names, n[i], scope, inRoutine))
  of nnkAsgn, nnkBracketExpr:
    var inner = scope
    result = copyNimNode(n)
    for child in n:
      result.add(c.qualifyExpr(names, child, inner, inRoutine))
      inner.bindNames(conditionNames(child))
  of nnkCall, nnkCommand:
    if n.len > 0 and n[0].kind == nnkIdent and not scope.locals.hasName($n[0]) and (
        n[0].eqIdent("defined") or n[0].eqIdent("declared") or
        n[0].eqIdent("declaredInScope")):
      # Compile-time symbol/define queries expect raw identifiers, not enum fields.
      return n

    proc qualifyCallee(callee: NimNode, curScope: Scope): NimNode =
      case callee.kind
      of nnkIdent, nnkAccQuoted:
        result = callee
      of nnkDotExpr:
        result = copyNimNode(callee)
        result.add(c.qualifyExpr(names, callee[0], curScope, inRoutine), callee[1])
      of nnkBracketExpr:
        result = copyNimNode(callee)
        if callee.len > 0:
          result.add(qualifyCallee(callee[0], curScope))
          let qualifyIndex =
            (callee[0].kind == nnkIdent and curScope.locals.hasName($callee[0])) or
            callee[0].kind notin {nnkIdent, nnkDotExpr}
          for j in 1 ..< callee.len:
            result.add(
              if qualifyIndex:
                c.qualifyExpr(names, callee[j], curScope, inRoutine)
              else:
                callee[j]
            )
      else:
        result = c.qualifyExpr(names, callee, curScope, inRoutine)

    result = copyNimNode(n)
    if n.len > 0:
      var inner = scope
      result.add(qualifyCallee(n[0], inner))
      inner.bindNames(conditionNames(n[0]))
      for i in 1 ..< n.len:
        result.add(c.qualifyExpr(names, n[i], inner, inRoutine))
        inner.bindNames(conditionNames(n[i]))
  of nnkBlockStmt, nnkBlockExpr, nnkPragmaBlock:
    result = copyNimNode(n)
    if n.len >= 2:
      result.add(n[0], c.qualifyExpr(names, n[1], scope, inRoutine))
    else:
      for child in n:
        result.add(child)
  of nnkBreakStmt:
    result = n
  of nnkReturnStmt:
    result = copyNimNode(n)
    for child in n:
      result.add(c.qualifyExpr(names, child, scope, inRoutine))
    if not inRoutine and verifiesBuilders and not names.unchecked and
        result.len > 0 and result[0].kind != nnkEmpty:
      let checked =
        newCall(bindSym"verifiedResult", result[0], newLit(names.machineName))
      checked.copyLineInfo(n)
      result[0] = checked
  of nnkFormalParams:
    # A parameter is a new binding; only its default value is an expression.
    result = copyNimNode(n)
    for def in n:
      if def.kind != nnkIdentDefs:
        result.add(def)
        continue
      var qualified = copyNimNode(def)
      for i in 0 ..< def.len - 1:
        qualified.add(def[i])
      qualified.add(c.qualifyExpr(names, def[^1], scope, inRoutine))
      result.add(qualified)
  of nnkLambda, nnkDo, nnkProcDef, nnkFuncDef, nnkIteratorDef, nnkTemplateDef,
      nnkMethodDef, nnkConverterDef, nnkMacroDef:
    # Type parameters shadow machine names in the whole routine, and the other
    # parameters in the body (the last child). Children 0, 2 and 4 are the
    # declared name, generic parameters and pragmas.
    var header = scope
    if n[2].kind == nnkGenericParams:
      for def in n[2]:
        header.bindNames(bindingNames(def))
    var inner = header
    for def in n[3]:
      inner.bindNames(bindingNames(def))
    if n.kind in {
        nnkLambda, nnkDo, nnkProcDef, nnkFuncDef, nnkMethodDef, nnkConverterDef,
        nnkMacroDef
      } and n[3].kind == nnkFormalParams and n[3].len > 0 and
        n[3][0].kind != nnkEmpty and not n[3][0].eqIdent("void"):
      inner.bindNames(["result"])
    result = copyNimNode(n)
    for i, child in n:
      result.add(
        if i in [0, 2, 4]:
          child
        elif i == n.len - 1:
          c.qualifyExpr(names, child, inner, inRoutine = true)
        else:
          c.qualifyExpr(names, child, header, inRoutine)
      )
  of nnkInfix:
    result = copyNimNode(n)
    if n.len == 3 and n[0].eqIdent("=>"):
      # A `std/sugar` lambda. Its parameters shadow machine names in its body.
      var inner = scope
      inner.bindNames(lambdaNames(n[1]))
      let lhs = patternTarget(n[1])
      if lhs.kind == nnkInfix and lhs.len == 3 and lhs[0].eqIdent("->") and
          not lhs[2].eqIdent("void"):
        inner.bindNames(["result"])
      result.add(n[0], n[1], c.qualifyExpr(names, n[2], inner, inRoutine = true))
    elif n.len == 3 and
        (n[0].eqIdent("of") or n[0].eqIdent("is") or n[0].eqIdent("isnot")):
      # Right-hand side of `of`/`is`/`isnot` is always a type expression.
      result.add(n[0], c.qualifyExpr(names, n[1], scope, inRoutine), n[2])
    else:
      var inner = scope
      if n.len > 0:
        result.add(n[0])
        for i in 1 ..< n.len:
          result.add(c.qualifyExpr(names, n[i], inner, inRoutine))
          if i == 1:
            # A local of the left operand hides a machine name in the right one.
            inner.bindNames(conditionNames(n[i]))
  of nnkTupleConstr, nnkCurly:
    var inner = scope
    result = copyNimNode(n)
    for child in n:
      result.add(c.qualifyExpr(names, child, inner, inRoutine))
      inner.bindNames(conditionNames(child))
  of nnkTypeSection:
    result = n
  of nnkExceptBranch:
    var inner = scope
    inner.bindNames(exceptNames(n))
    result = copyNimNode(n)
    for i in 0 ..< n.len - 1:
      result.add(n[i])
    if n.len >= 1:
      result.add(c.qualifyExpr(names, n[^1], inner, inRoutine))
  of nnkStmtList, nnkStmtListExpr:
    # Statements see local bindings introduced by earlier statements in the block.
    var inner = scope
    result = copyNimNode(n)
    for stmt in n:
      result.add(c.qualifyExpr(names, stmt, inner, inRoutine))
      inner.bindStmt(stmt, localConsts = true)
  of nnkForStmt:
    var inner = scope
    inner.bindNames(loopNames(n))
    result = copyNimNode(n)
    for i, child in n:
      result.add(
        if i < n.len - 2:
          child
        elif i == n.len - 1:
          c.qualifyExpr(names, child, inner, inRoutine)
        else:
          c.qualifyExpr(names, child, scope, inRoutine)
      )
  of nnkCaseStmt:
    result = copyNimNode(n)
    if n.len > 0:
      var inner = scope
      inner.bindNames(conditionNames(n[0]))
      result.add(c.qualifyExpr(names, n[0], scope, inRoutine))
      for i in 1 ..< n.len:
        result.add(c.qualifyExpr(names, n[i], inner, inRoutine))
  of nnkElifBranch, nnkElifExpr, nnkWhileStmt:
    var inner = scope
    if n.len > 0:
      inner.bindNames(conditionNames(n[0]))
    result = copyNimNode(n)
    for i, child in n:
      result.add(c.qualifyExpr(names, child, (if i == 0: scope else: inner), inRoutine))
  of nnkLetSection, nnkVarSection, nnkConstSection:
    # Each definition sees the names of the definitions before it.
    var inner = scope
    result = copyNimNode(n)
    for def in n:
      let hasValue =
        if n.kind == nnkConstSection:
          (def.kind == nnkConstDef and def.len >= 3) or
            (def.kind == nnkVarTuple and def.len >= 2)
        else:
          def.kind in {nnkIdentDefs, nnkVarTuple}
      if not hasValue:
        result.add(def)
        continue
      let valueAt = def.len - 1
      var qualified = copyNimNode(def)
      for i in 0 ..< valueAt:
        qualified.add(def[i])
      qualified.add(c.qualifyExpr(names, def[valueAt], inner, inRoutine))
      result.add(qualified)
      inner.bindNames(bindingNames(def))
      if n.kind != nnkConstSection:
        inner.bindNames(conditionNames(def[valueAt]))
  else:
    result = copyNimNode(n)
    for child in n:
      result.add(c.qualifyExpr(names, child, scope, inRoutine))

proc triggerSetOf(
    c: Contract, names: MachineNames, triggers: NimNode, scope: Scope
): NimNode =
  ## The trigger set of a `triggers` or `ambient` line: a qualified set
  ## expression (locals are lifted via `fefsmEffectSet` so both single triggers
  ## and sets work).
  c.qualifySetExpr(triggers, names.triggerType, scope.locals)

proc rewriteDirective(
    c: Contract, names: MachineNames, n: NimNode, inControlFlow: bool, scope: Scope
): NimNode =
  ## Rewrites a command of the block: a directive becomes a call on the
  ## machine, or nothing when the contract holds all of it. Each other
  ## command is Nim code.
  if n[0].kind != nnkIdent:
    return c.qualifyExpr(names, n, scope)
  let head = directiveHead($n[0])
  var constraintKind: ConstraintKind
  if constraintKindOf(head, constraintKind):
    return c.constraintCall(names, parseGuardConstraint(n, constraintKind))
  case head
  of "initial":
    if c.startEffects.len == 0:
      return newEmptyNode()
    var combined: NimNode
    for effects in c.startEffects:
      let term =
        if isDynamicEffectNode(effects):
          newCall(bindSym"fefsmEffectSet", c.qualifyExpr(names, effects, scope))
        else:
          var bare = effects
          while bare.kind == nnkPar and bare.len == 1:
            bare = bare[0]
          if bare.kind == nnkIdent and scope.locals.hasName($bare):
            newCall(bindSym"fefsmEffectSet", bare)
          else:
            c.qualifyEffects(c.asSet(effects), names.effectType, scope.locals)
      combined =
        if combined.isNil: term
        else: newCall(bindSym"fefsmSetUnion", combined, term)
    newCall(
      bindSym"add",
      names.machineVar,
      nnkObjConstr.newTree(
        nnkBracketExpr.newTree(bindSym"FsmStartArrow", names.stateType, names.effectType),
        nnkExprColonExpr.newTree(
          ident"target", newDotExpr(names.machineVar, ident"initial")
        ),
        nnkExprColonExpr.newTree(ident"effects", combined),
      ),
    ).withPlace(n)
  of "final", "states", "effects", "guards":
    newEmptyNode()
  of "ambient":
    if not inControlFlow and not c.ambientLine.isNil and n == c.ambientLine and (
        n.len == 2 or (
          n[1].kind == nnkIdent and n[2].kind == nnkIdent and
          not scope.groups.hasName($n[1]) and
          not c.isAmbientStateTarget(n[1], scope.shadowed)
        )):
      return newEmptyNode()
    let triggers =
      c.triggerSetOf(names, setOf(n, 2, "`ambient` takes state(s) and triggers"), scope)
    let states =
      if n[1].kind == nnkIdent and
          (scope.locals.hasName($n[1]) or scope.groups.hasName($n[1])):
        n[1]
      elif n[1].kind == nnkIdent and c.aliasIndex($n[1]) < 0:
        c.qualifyExpr(names, n[1], scope)
      else:
        c.qualifySetExpr(n[1], names.stateType, scope.locals, scope.groups)
    newCall(bindSym"setAmbient", names.machineVar, states, triggers).withPlace(n)
  of "group":
    let groupName = $n[1][0]
    if not inControlFlow:
      return newEmptyNode()
    let states = c.qualifySetExpr(n[1][1], names.stateType, scope.locals, scope.groups)
    let groupIdent = ident(groupName)
    newStmtList(
      nnkLetSection.newTree(
        nnkIdentDefs.newTree(groupIdent, newEmptyNode(), states)
      ).withPlace(n),
      newCall(
        bindSym"addGroup", names.machineVar, newLit(groupName), groupIdent
      ).withPlace(n),
    )
  of "triggers":
    let triggers =
      c.triggerSetOf(names, setOf(n, 2, "`triggers` takes trigger names"), scope)
    newCall(
      bindSym"setTriggers", names.machineVar, c.qualifyExpr(names, n[1], scope), triggers
    ).withPlace(n)
  else:
    c.qualifyExpr(names, n, scope)

proc rewrite(
    c: Contract, names: MachineNames, n: NimNode, inControlFlow: bool, scope: Scope
): NimNode =
  ## Rewrites the block of a parameterized machine into the body of its
  ## builder: arrows and directives become calls on the machine, and the Nim
  ## code around them stays, with the names of the machine qualified.
  ## `inControlFlow` is true below the top level of the block. A statement
  ## that leaves nothing gives an empty node.
  case n.kind
  of nnkStmtList:
    var inner = scope
    result = newStmtList()
    for stmt in n:
      let rewritten = c.rewrite(names, stmt, inControlFlow, inner)
      if rewritten.kind != nnkEmpty:
        result.add(rewritten)
      inner.bindStmt(stmt, localConsts = inControlFlow)
  of nnkCommentStmt:
    result = newEmptyNode()
  of nnkConstSection:
    # At the top level a `const` section declares aliases, which are hoisted.
    if not inControlFlow:
      return newEmptyNode()
    result = c.qualifyExpr(names, n, scope)
  of nnkCommand:
    result = c.rewriteDirective(names, n, inControlFlow, scope)
  of nnkInfix:
    if n[0].eqIdent("-->") or n[0].eqIdent("--") or n.isStateMark:
      return c.addCallOf(names, n, scope)
    result = c.qualifyExpr(names, n, scope)
  of nnkIfStmt, nnkWhenStmt, nnkTryStmt:
    result = copyNimNode(n)
    for child in n:
      result.add(c.rewrite(names, child, inControlFlow = true, scope))
  of nnkCaseStmt:
    result = copyNimNode(n)
    if n.len > 0:
      var inner = scope
      inner.bindNames(conditionNames(n[0]))
      result.add(c.qualifyExpr(names, n[0], scope))
      for i in 1 ..< n.len:
        result.add(c.rewrite(names, n[i], inControlFlow = true, inner))
  of nnkForStmt:
    var inner = scope
    inner.bindNames(loopNames(n))
    result = copyNimNode(n)
    for i, child in n:
      if i == n.len - 1:
        result.add(c.rewrite(names, child, inControlFlow = true, inner))
      elif i == n.len - 2:
        result.add(c.qualifyExpr(names, child, scope))
      else:
        result.add(child)
  of nnkElifBranch, nnkOfBranch, nnkElse, nnkWhileStmt, nnkBlockStmt,
      nnkExceptBranch, nnkFinally:
    var inner = scope
    if n.kind in {nnkElifBranch, nnkWhileStmt} and n.len > 0:
      inner.bindNames(conditionNames(n[0]))
    elif n.kind == nnkExceptBranch:
      inner.bindNames(exceptNames(n))
    result = copyNimNode(n)
    for i, child in n:
      if i == n.len - 1:
        result.add(c.rewrite(names, child, inControlFlow = true, inner))
      elif (n.kind == nnkBlockStmt and i == 0) or n.kind == nnkExceptBranch:
        result.add(child)
      else:
        result.add(c.qualifyExpr(names, child, scope))
  of nnkPragmaBlock:
    # A pragma block is not control flow and opens no scope, matching `scan`.
    result = copyNimNode(n)
    for i, child in n:
      result.add(
        if i == n.len - 1: c.rewrite(names, child, inControlFlow, scope) else: child
      )
  else:
    result = c.qualifyExpr(names, n, scope)

# --- Emission -------------------------------------------------------------------

proc visibleName(names: MachineNames, name: string): NimNode =
  ## `name` as the name of a declaration, with the export marker unless the
  ## machine is private.
  if names.exported:
    postfix(ident(name), "*")
  else:
    ident(name)

proc visibleType(names: MachineNames, name: string, pragmas: varargs[NimNode]): NimNode =
  ## As `visibleName`, for a generated type. A private one gets `used`: a module
  ## need not name each type of its own machine.
  let list = nnkPragma.newTree(pragmas)
  if not names.exported:
    list.add(ident"used")
  if list.len == 0:
    names.visibleName(name)
  else:
    nnkPragmaExpr.newTree(names.visibleName(name), list)

proc enumDef(names: MachineNames, name: string, values: openArray[string]): NimNode =
  let body = nnkEnumTy.newTree(newEmptyNode())
  for value in values:
    body.add(ident(value))
  nnkTypeDef.newTree(
    names.visibleType(name, ident"pure"), newEmptyNode(), body
  )

proc emitDeclarations(c: Contract, names: MachineNames, name: NimNode): NimNode =
  ## Emits the enum types, the machine type, and the free-name checks.
  ## `machine` arrows bind `fefsmSource` directly, so no `notation` operators
  ## need to be exported into the caller's namespace.
  let prefix = names.prefix
  let types = nnkTypeSection.newTree(
    names.enumDef(prefix & "State", c.states),
    names.enumDef(prefix & "Trigger", c.triggers),
  )
  if c.guards.len > 0:
    types.add(names.enumDef(names.guardName, c.guards))
  if names.effectNames.len > 0:
    types.add(names.enumDef(names.effectName, names.effectNames))
  let machineType = nnkBracketExpr.newTree(
    bindSym"FsmMachine", names.stateType, names.triggerType, names.guardType,
    names.effectType,
  )
  types.add(
    nnkTypeDef.newTree(
      names.visibleType(prefix & "Machine"), newEmptyNode(), machineType
    )
  )

  result = newStmtList()
  if names.exported:
    result.add(topLevelCheck("machine", name))
  var declared = @[prefix & "State", prefix & "Trigger", prefix & "Machine"]
  if c.guards.len > 0:
    declared.add(names.guardName)
  if names.effectNames.len > 0:
    declared.add(names.effectName)
  for typeName in declared:
    result.add(freeNameCheck(typeName, "type", names.machineName, name))
  result.add(
    freeNameCheck(
      names.machineName,
      (if c.parameterized: "builder func" else: "constant"),
      names.machineName,
      name,
    )
  )
  if not c.parameterized:
    for alias in c.aliases:
      result.add(
        freeNameCheck(
          alias.name,
          (if alias.isGroup: "group" else: "alias"),
          names.machineName,
          alias.place,
          "the alias/group",
        )
      )
  result.add(types)

proc aliasValue(c: Contract, names: MachineNames, alias: Alias): NimNode =
  ## The value of an alias, with its names qualified by the type of their kind.
  let prefix =
    case alias.kind
    of State: names.stateType
    of Trigger: names.triggerType
    of Effect: names.effectType
  c.qualifySetExpr(alias.value, prefix)

proc addGroupCalls(c: Contract, names: MachineNames, buildLines: NimNode) =
  ## Adds each group of the top level to the machine. A group is an alias
  ## too, so its state set has the name of the group.
  for group in c.groups:
    buildLines.add(
      newCall(
        bindSym"addGroup", names.machineVar, newLit(group.name), ident(group.name)
      ).withPlace(group.place)
    )

proc initCallOf(
    c: Contract, names: MachineNames, name: NimNode
): NimNode =
  ## `NameMachine.init(initial = ..., final = ..., ambient = ..., startEffects = ...)`.
  let machineIdent = ident(names.prefix & "Machine")
  machineIdent.copyLineInfo(name)
  result = newCall(bindSym"init", machineIdent)
  result.copyLineInfo(name)
  result.add(nnkExprEqExpr.newTree(ident"initial", c.qualify(c.initial, names.stateType)))
  if not c.final.isNil:
    result.add(
      nnkExprEqExpr.newTree(ident"final", c.qualifySetExpr(c.final, names.stateType))
    )
  if not c.ambient.isNil:
    result.add(
      nnkExprEqExpr.newTree(
        ident"ambient", c.qualifySetExpr(c.ambient, names.triggerType)
      )
    )
  if not c.parameterized and c.startEffects.len > 0:
    var combined: NimNode
    for effects in c.startEffects:
      let term = c.qualifyEffects(c.asSet(effects), names.effectType)
      combined =
        if combined.isNil: term
        else: newCall(bindSym"fefsmSetUnion", combined, term)
    result.add(nnkExprEqExpr.newTree(ident"startEffects", combined))

proc machineNamesOf(name, head: NimNode): MachineNames =
  ## The names that `machine name` generates. `guardType`, `effectType` and
  ## `effectNames` wait for the contract.
  if name.kind != nnkIdent:
    error("machine syntax is `machine name:` or `machine name(param: Type):`", head)
  let machineName = $name
  if machineName[0] notin {'a' .. 'z'}:
    error(
      "machine names must start with a lowercase letter (e.g. `send`); generated types are capitalized",
      name,
    )
  let prefix = machineName[0].toUpperAscii & machineName[1 .. ^1]
  MachineNames(
    machineName: machineName,
    prefix: prefix,
    stateType: ident(prefix & "State"),
    triggerType: ident(prefix & "Trigger"),
    guardName: prefix & "Guard",
    effectName: prefix & "Effect",
    machineVar: genSym(nskVar, "machine"),
  )

proc machineBlock(
    c: Contract,
    names: MachineNames,
    name, aliases, buildLines: NimNode,
): NimNode =
  ## The block that gives the machine: the aliases, `var machine = init(...)`,
  ## and the lines that fill it.
  let initCall = c.initCallOf(names, name)
  result = nnkBlockStmt.newTree(
    newEmptyNode(),
    newStmtList(
      aliases,
      nnkVarSection.newTree(newIdentDefs(names.machineVar, newEmptyNode(), initCall)),
      buildLines,
      names.machineVar,
    ),
  )
  result.copyLineInfo(name)

proc emitConstant(c: Contract, names: MachineNames, name: NimNode): NimNode =
  ## Emits the aliases and the verified constant. Check arrows first for
  ## diagnostics, but apply constraints before adding transitions.
  var scope: Scope
  for group in c.groups:
    scope.groups.addName(group.name)
  let arrows = newStmtList()
  for arrow in c.arrows:
    arrows.add(c.addCallOf(names, arrow, scope))
  let constraints = newStmtList()
  for constraint in c.constraints:
    constraints.add(c.constraintCall(names, constraint))

  result = newStmtList()
  for i in c.aliasOrder:
    let alias = c.aliases[i]
    result.add(newConstStmt(names.visibleName(alias.name), c.aliasValue(names, alias)))
  let buildLines = newStmtList()
  c.addGroupCalls(names, buildLines)
  buildLines.add(constraints, arrows)
  for (state, triggers, _) in c.triggerDecls:
    buildLines.add(
      newCall(
        bindSym"setTriggers",
        names.machineVar,
        c.qualify(state, names.stateType),
        c.qualifySetExpr(triggers, names.triggerType),
      )
    )
  for (states, triggers, _) in c.ambientDecls:
    buildLines.add(
      newCall(
        bindSym"setAmbient",
        names.machineVar,
        c.statesOf(states, names.stateType, Scope()),
        c.qualifySetExpr(triggers, names.triggerType),
      )
    )
  let machine = c.machineBlock(names, name, newStmtList(), buildLines)
  let checked = newCall(bindSym"verified", machine)
  checked.copyLineInfo(name)
  result.add(newConstStmt(names.visibleName(names.machineName), checked))

proc emitBuilder(
    c: Contract,
    names: MachineNames,
    name, body, formalParams: NimNode,
    paramLocals: seq[string],
): NimNode =
  ## Emits the builder `func name*(params)` of a parameterized machine. The
  ## `const` aliases and the `group` state sets of the top level come first in
  ## it, in the order of their dependencies, so `final`, `ambient`,
  ## `initial / effects` and a reference to a later alias all work.
  let aliases = newStmtList()
  var scope = Scope(locals: paramLocals)
  for i in c.aliasOrder:
    let alias = c.aliases[i]
    if alias.isGroup:
      scope.groups.addName(alias.name)
    aliases.add(
      newConstStmt(ident(alias.name), c.aliasValue(names, alias)).withPlace(alias.place)
    )
  let buildLines = newStmtList()
  c.addGroupCalls(names, buildLines)
  buildLines.add(c.rewrite(names, body, inControlFlow = false, scope))
  if verifiesBuilders and not names.unchecked:
    buildLines.add(
      newCall(bindSym"requireVerified", names.machineVar, newLit(names.machineName))
    )
  result = nnkFuncDef.newTree(
    names.visibleName(names.machineName),
    newEmptyNode(),
    newEmptyNode(),
    formalParams,
    newEmptyNode(),
    newEmptyNode(),
    newStmtList(c.machineBlock(names, name, aliases, buildLines)),
  )
  result.copyLineInfo(name)

type MachineHead = object
  ## The head of a `machine` block: `private unchecked name(params)`.
  isPrivate, isUnchecked: bool
  declaration: NimNode ## `name` or `name(params)`.

func machineHead(head: NimNode): MachineHead =
  ## Takes the words before the name off. A word and a name parse as a command.
  func takes(at: var NimNode, word: string): bool =
    result = at.kind == nnkCommand and at.len == 2 and at[0].eqIdent(word)
    if result:
      at = at[1]

  result.declaration = head
  result.isPrivate = result.declaration.takes("private")
  result.isUnchecked = result.declaration.takes("unchecked")

proc buildMachine(
    name, body: NimNode, head: MachineHead, parameterized: bool
): NimNode =
  ## Scan and validate the block before emitting its types and value.
  var names = machineNamesOf(name, head.declaration)
  names.exported = not head.isPrivate
  names.unchecked = head.isUnchecked
  var formalParams: NimNode
  var paramLocals: seq[string]
  var stateParams: seq[string]
  if parameterized:
    (formalParams, paramLocals) =
      parseFormalParams(head.declaration, ident(names.prefix & "Machine"))
    let stateTypeName = names.prefix & "State"
    for i in 1 ..< formalParams.len:
      let def = formalParams[i]
      if def.kind == nnkIdentDefs and def.len >= 3:
        let ty = def[^2]
        let isStateTy =
          ty.eqIdent(stateTypeName) or (
            ty.kind == nnkBracketExpr and ty.len == 2 and
            ty[0].eqIdent("set") and ty[1].eqIdent(stateTypeName)
          )
        if isStateTy:
          for j in 0 ..< def.len - 2:
            if def[j].kind == nnkIdent:
              stateParams.addName($def[j])

  var c = Contract(
    machineName: names.machineName,
    parameterized: parameterized,
    stateParams: stateParams,
    setType: bindSym"set",
    asSet: bindSym"fefsmEffectSet",
    setUnion: bindSym"fefsmSetUnion",
    setDiff: bindSym"fefsmSetDiff",
    setInter: bindSym"fefsmSetInter",
  )
  c.scan(body, paramLocals)
  c.validate(
    body,
    paramLocals,
    generatedNames = @[
      names.machineName,
      names.prefix & "State",
      names.prefix & "Trigger",
      names.guardName,
      names.effectName,
      names.prefix & "Machine",
    ],
  )
  if not c.guardsLine.isNil:
    c.guards = c.declaredGuards
  names.guardType =
    if c.guards.len > 0: ident(names.guardName) else: bindSym"FsmNoGuard"
  for effect in c.effects:
    names.effectNames.add($effect)
  names.effectType =
    if names.effectNames.len > 0: ident(names.effectName) else: bindSym"FsmNoEffect"

  result = c.emitDeclarations(names, name)
  result.add(
    if parameterized:
      c.emitBuilder(names, name, body, formalParams, paramLocals)
    else:
      c.emitConstant(names, name)
  )

macro machine*(head, body: untyped): untyped =
  ## Declares either a fixed verified machine (`machine turnstile:`) or a
  ## parameterized machine builder (`machine fetch(cache, retry: bool):`).
  ##
  ## `machine private name:` and `machine private name(params...):` declare the
  ## same without exporting anything: the enums, the machine type, the groups,
  ## the aliases and the machine stay in the module.
  ##
  ## In a debug build a builder raises `AssertionDefect` when its result does not
  ## pass `verify`. `machine unchecked name(params...):` declares a builder with no
  ## such check, and `machine private unchecked name(params...):` a private one.
  let parsed = machineHead(head)
  let declaration = parsed.declaration
  if declaration.kind == nnkIdent:
    if parsed.isUnchecked:
      error(
        "`unchecked` is only for a builder `machine unchecked " & $declaration &
          "(params...):`; a machine with no parameters is verified when it compiles",
        head,
      )
    buildMachine(declaration, body, parsed, parameterized = false)
  elif declaration.kind in {nnkCall, nnkObjConstr} and declaration.len >= 2:
    buildMachine(declaration[0], body, parsed, parameterized = true)
  else:
    error(
      "expected `machine name:` or `machine name(params...):`, with `private` or `unchecked` before the name",
      declaration,
    )
