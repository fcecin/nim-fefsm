## Shared compile-time clause normalizer and context-hook code generator used
## by both `implement` (`fefsm/fsm_implementation`) and `drive` (`fefsm/fsm_driver`).
##
## Invariants:
## * The generated hooks are `holds*`, `runEffect*` (a 2-argument overload for
##   start, state and group effects, and a 3-argument overload that also gets
##   the event) and `unhandled*`. Each one has `raises: []`, and each hook of a
##   driver is `gcsafe` too. `withGcsafe` is the one place that adds it.
## * The body of a guard or of an effect is emitted one time, in a helper proc.
##   A body in two overloads would have two copies of each `once` block and of
##   each `{.global.}` variable.
## * This module binds only symbols of its own scope, so a module that imports
##   only `implement` or `drive` needs no other name.
## * Each error and each `gcsafe` probe points to a node of the block of the
##   user. `placeExports` gives the exported routines the place of the macro
##   call, so that documentation and "declared here" notes point there.
## * The order of the emitted statements is a part of the behavior: forward
##   declarations come before the bodies, so that an effect that steps a peer
##   instance of the same machine sees every hook.
## * One module of a program binds one machine type to one context type. The compiler
##   keeps one instance of `step`, `start` and `newFsmDriver` for each set of types, so
##   a block in a second module would run the hooks of the first one. `fefsmBindOnce`
##   stops at that block.

import std/[macrocache, macros, strutils]
import ../fsm_core
import ./[identuse, nodes, parts]

func eventEffectProblem*[S, T, G, E](m: FsmMachine[S, T, G, E], effect: E): string =
  ## Checks that an effect referencing the event payload is never attached to
  ## start, state entry/exit, or group entry/exit (which run without an event).
  if system.contains(fsm_core.lifecycleEffects(m), effect):
    "effect `" & system.`$`(effect) &
      "` reads the event, so it cannot be used as a start, state, or group entry/exit effect"
  else:
    ""

type
  HookBranch* = tuple[name: string, code, place: NimNode]
    ## The binding of one guard or effect: its name, its body, and the node of
    ## the name for an error about the binding.

  HookTarget* = object
    ## What `implement` or `drive` binds: a machine, the context that its
    ## hooks take, and the event that they see.
    machine*: NimNode ## The machine argument: a machine value or a machine type.
    machineName*: string
    isType*: bool ## `machine` is a type, so no machine value is known here.
    stateType*, triggerType*, guardType*, effectType*: NimNode
    states*, triggers*, guards*, effects*: seq[string]
      ## The value names of the enum types. `triggers` is empty unless
      ## `hookTargetOf` was asked for it.
    ctxName*, ctxType*: NimNode
    withData*: bool ## The head names an event type, and events carry data.
    eventParam*, eventType*: NimNode
      ## The event of a hook: the declared name and type, or `event` and the
      ## trigger type.

  HookClauses* = object
    ## The clauses of a block that bind hooks.
    guards*, effects*: seq[HookBranch]
    unhandled*: NimNode ## The body of `unhandled`, or `nil`.

const unhandledValueText =
  "`unhandled` must not return a value; unhandled events observe only and never change state"

macro fefsmRefuse*(problem: static string, place: untyped) =
  if problem.len > 0:
    error(problem, place)

template fefsmCheckBinding*(problem: string, place: untyped) =
  ## Fails compilation at `place` if `problem` is non-empty and statically
  ## evaluable; otherwise raises `AssertionDefect` at runtime initialization.
  when compiles(static(problem)):
    fefsmRefuse(problem, place)
  else:
    let text = problem
    if system.len(text) > 0:
      raiseAssert text

const bindings = CacheTable"fefsm.bindings"
  ## The types and then the place of each block that binds hooks, by a number (see
  ## `slotOf`). The compiler keeps one table for the whole program.

const hookless = CacheTable"fefsm.hookless"
  ## The same for the first `drive` block that binds no hooks (including
  ## `hooks external`). Its constructor makes the instance of `newFsmDriver` and
  ## `step` for these types, so the hooks of a later block would never run.

proc slotOf(table: CacheTable, types: openArray[NimNode]): string =
  ## The slot of `table` that has these `types`, or the first free one. Only
  ## `sameType` decides, because the compiler compares types too when it looks for
  ## an instance of `step`. One type can have many names: a plain, a qualified or a
  ## generic alias, and an equal tuple type of another module.
  var slot = 0
  while table.hasKey($slot):
    let entry = table[$slot]
    var same = entry.len == types.len + 1 # The last child is the place.
    for i, known in types:
      if same and not sameType(entry[i], known):
        same = false
    if same:
      break
    inc slot
  $slot

macro fefsmBindOnce*(
    machineName: static string,
    machineType, ctxType, eventType: typed,
    byEvent, hasHooks: static bool,
    place: untyped,
): untyped =
  ## Stops at a second hooked block for types already bound (whether in another
  ## module, via `include`, or in the same module, e.g. `var Ctx` vs `Ctx`).
  ## A `drive` block without `hasHooks` (including `hooks external`) is only
  ## recorded, and any later hooked `drive` or `implement` block for the same
  ## types stops because the constructor already cached `newFsmDriver` / `step`.
  result = newStmtList()
  var types = @[machineType, ctxType]
  if byEvent:
    types.add(eventType)
  let entry = nnkBracket.newTree(types)
  entry.add(place)
  let bound = bindings.slotOf(types)
  let quiet = hookless.slotOf(types)
  if not hasHooks:
    if not bindings.hasKey(bound) and not hookless.hasKey(quiet):
      hookless[quiet] = entry
    return
  if hookless.hasKey(quiet):
    error(
      "`" & machineName & "` has a `drive` that binds no hooks for the context `" &
        ctxType.repr & "` at " & $hookless[quiet][^1].lineInfoObj &
        " already, so the hooks of this block would never run; put this block before that one, or give it a context type of its own",
      place,
    )
  if not bindings.hasKey(bound):
    bindings[bound] = entry
  else:
    error(
      "`" & machineName & "` has its hooks for the context `" & ctxType.repr & "` at " &
        $bindings[bound][^1].lineInfoObj &
        " already; one module can bind them, so give this block a context type of its own (or use `hooks external`)",
      place,
    )

func lastExpression(n: NimNode): NimNode =
  result = n
  while result.kind in {nnkStmtList, nnkStmtListExpr} and result.len > 0:
    result = result[^1]

macro fefsmNoValue*(code: typed): untyped =
  if code.typeKind != ntyVoid:
    let place = newLit(0)
    place.copyLineInfo(lastExpression(code))
    let probeBody = nnkBlockStmt.newTree(
      newEmptyNode(),
      newStmtList(code.copyNimTree, nnkDiscardStmt.newTree(newEmptyNode())),
    )
    return nnkWhenStmt.newTree(
      nnkElifBranch.newTree(newCall(bindSym"compiles", probeBody), code),
      nnkElse.newTree(newCall(bindSym"fefsmRefuse", newLit(unhandledValueText), place)),
    )
  code

proc givesState(n: NimNode, states: openArray[string], stateType: NimNode): bool =
  ## True when the last expression of `n` looks like a state: the body of an
  ## `unhandled` clause that tries to give the next state.
  case n.kind
  of nnkStmtList, nnkStmtListExpr, nnkPar:
    n.len > 0 and givesState(n[^1], states, stateType)
  of nnkBlockStmt, nnkBlockExpr:
    n.len >= 2 and givesState(n[1], states, stateType)
  of nnkIdent:
    states.hasName($n) or n.eqIdent("state")
  of nnkDotExpr:
    n[0].kind == nnkIdent and n[0].eqIdent($stateType) and
      n[1].kind == nnkIdent and states.hasName($n[1])
  of nnkIfExpr, nnkIfStmt, nnkWhenStmt, nnkCaseStmt, nnkTryStmt:
    for i, branch in n:
      if n.kind == nnkTryStmt and i == 0:
        if givesState(branch, states, stateType):
          return true
      elif branch.kind in {
          nnkElifBranch, nnkElifExpr, nnkElse, nnkElseExpr, nnkOfBranch, nnkExceptBranch
      } and givesState(branch[^1], states, stateType):
        return true
    false
  else:
    false

proc placeExports*(n, place: NimNode) =
  ## Gives each exported routine of `n`, and its name, the line info of `place`.
  if n.kind == nnkStmtList:
    for child in n:
      child.placeExports(place)
  elif n.kind in RoutineNodes and n[0].kind == nnkPostfix:
    n.copyLineInfo(place)
    n[0].copyLineInfo(place)
    for part in n[0]:
      part.copyLineInfo(place)

proc immutableType(t: NimNode): NimNode =
  if t.kind == nnkVarTy:
    t[0].copyNimTree
  else:
    t.copyNimTree

# --- The head and the clauses of `implement` and `drive` ----------------------

proc checkHead*(head: NimNode, macroName: string) =
  ## Stops unless `head` is `machine(ctx: Type)` or `machine(ctx: Type, ev: EventType)`.
  func isTypedArg(arg: NimNode): bool =
    arg.kind == nnkExprColonExpr and arg[0].kind == nnkIdent

  if head.kind notin {nnkCall, nnkObjConstr} or head.len notin {2, 3} or
      not head[1].isTypedArg or (head.len == 3 and not head[2].isTypedArg):
    error(
      "expected `" & macroName & " machine(ctx: Type):` or `" & macroName &
        " machine(ctx: Type, ev: EventType):`",
      head,
    )

proc freshParamIdent(base: string, avoid: openArray[NimNode]): NimNode =
  var name = base
  var suffix = 0
  while true:
    var clash = false
    for taken in avoid:
      if taken.kind in {nnkIdent, nnkSym} and eqIdent($taken, name):
        clash = true
        break
    if not clash:
      return ident(name)
    inc suffix
    name = base & $suffix

proc headName(param: NimNode, unnamed: string, avoid: openArray[NimNode]): NimNode =
  ## The name of a head parameter in the generated code. That code passes the
  ## parameter on, and Nim does not let it read `_`, so `_` gets a fresh name.
  let name = $param
  if name == "_":
    freshParamIdent(unnamed, avoid)
  else:
    ident(name)

proc hookTargetOf*(
    machine, context, eventArg: NimNode,
    macroName: string,
    reserved: openArray[string],
    withTriggers = false,
): HookTarget =
  ## Reads the head `machine(ctx: Type)` or `machine(ctx: Type, ev: EventType)`
  ## of the macro `macroName`. `reserved` are the names that the generated
  ## code of the macro uses, so the context and the event cannot have them.
  ## `implement` has no use for the trigger names, and it does not ask for them.
  let args = machineArgs(machine)
  let withData = eventArg.kind == nnkExprColonExpr
  let ctxName =
    if withData: headName(context[0], "fefsmContext", [eventArg[0]])
    else: headName(context[0], "fefsmContext", [])
  result = HookTarget(
    machine: machine,
    machineName: machine.repr,
    isType: isMachineTypeDesc(machine),
    stateType: args[0],
    triggerType: args[1],
    guardType: args[2],
    effectType: args[3],
    ctxName: ctxName,
    ctxType: context[1],
    withData: withData,
  )
  result.states = enumNames(result.stateType, machine)
  if withTriggers:
    result.triggers = enumNames(result.triggerType, machine)
  result.guards = enumNames(result.guardType, machine)
  result.effects = enumNames(result.effectType, machine)
  result.eventParam =
    if result.withData: headName(eventArg[0], "fefsmEvent", [result.ctxName])
    else: ident"event"
  result.eventType = if result.withData: eventArg[1] else: result.triggerType

  if reserved.hasName($ctxName) or (not result.withData and ctxName.eqIdent("event")):
    error(
      "`" & $ctxName & "` is reserved in `" & macroName & "`; choose another context name",
      context[0],
    )
  if result.withData and
      (reserved.hasName($result.eventParam) or result.eventParam.eqIdent($ctxName)):
    error(
      "`" & $result.eventParam & "` is reserved or conflicts with context name",
      eventArg[0],
    )

func isBlankClause*(raw: NimNode): bool =
  ## True for a comment and for a `discard` with no value: lines that bind nothing.
  raw.kind == nnkCommentStmt or (raw.kind == nnkDiscardStmt and raw[0].kind == nnkEmpty)

proc normalizeClause*(raw: NimNode): tuple[line: NimNode, oneLine: bool] =
  ## Normalizes single-line `=` clauses (`cmd a = expr`, `cmd a, b = expr`,
  ## `cmd(a, b) = expr`, `cmd = expr`) into uniform command/call AST nodes
  ## whose final child is an `nnkStmtList`.
  if raw.kind == nnkCommand and raw.len == 2 and raw[1].kind == nnkExprEqExpr:
    return (nnkCommand.newTree(raw[0], raw[1][0], newStmtList(raw[1][1])), true)
  if raw.kind == nnkCommand and raw.len == 3 and raw[2].kind == nnkExprEqExpr:
    return (
      nnkCommand.newTree(raw[0], raw[1], raw[2][0], newStmtList(raw[2][1])), true
    )
  if raw.kind == nnkAsgn and raw[0].kind == nnkCommand and raw[0].len == 2:
    return (nnkCommand.newTree(raw[0][0], raw[0][1], newStmtList(raw[1])), true)
  if raw.kind == nnkAsgn and raw[0].kind == nnkCommand and raw[0].len == 3:
    return (
      nnkCommand.newTree(raw[0][0], raw[0][1], raw[0][2], newStmtList(raw[1])), true
    )
  if raw.kind == nnkAsgn and raw[0].kind == nnkCall and raw[0].len >= 2:
    var call = copyNimNode(raw[0])
    for child in raw[0]:
      call.add(child)
    call.add(newStmtList(raw[1]))
    return (call, true)
  if raw.kind == nnkAsgn and raw[0].kind == nnkIdent:
    return (nnkCall.newTree(raw[0], newStmtList(raw[1])), true)
  (raw, false)

func clauseHead*(line: NimNode): string =
  ## The keyword of a normalized clause, or `""` for a line that is no clause.
  if line.kind in {nnkCommand, nnkCall} and line[0].kind == nnkIdent: $line[0] else: ""

proc clauseBody*(line: NimNode): NimNode =
  ## The code of a normalized clause: its last child.
  if line[^1].kind != nnkStmtList:
    error("expected block or `= expression` for `" & $line[0] & "`", line)
  line[^1]

func withArticle(what: string): string =
  (if what.len > 0 and what[0] in {'a', 'e', 'i', 'o', 'u'}: "an " else: "a ") & what

proc clauseName*(line: NimNode, what, example: string): (string, NimNode) =
  ## The name that a clause like `guard Ready = expr` binds, and its node.
  ## `what` tells what the name is a name of, for the error.
  if line.len != 3 or line[1].kind != nnkIdent:
    error(
      "`" & $line[0] & "` expects " & what.withArticle & " name, e.g. `" & example & "`",
      line[0],
    )
  ($line[1], line[1])

proc addBinding(
    branches: var seq[HookBranch],
    line: NimNode,
    what, example: string,
    known: openArray[string],
    machineName: string,
) =
  let (name, place) = line.clauseName(what, example)
  if not known.hasName(name):
    error("`" & name & "` is not " & what.withArticle & " of `" & machineName & "`", place)
  for (other, _, _) in branches:
    if other.eqIdent(name):
      error("duplicate binding for " & what & " `" & name & "`", place)
  branches.add((name, clauseBody(line), place))

proc addGuardClause*(clauses: var HookClauses, target: HookTarget, line: NimNode) =
  ## Reads `guard Name = expr` or `guard Name:` with a block.
  clauses.guards.addBinding(
    line, "guard", "guard Ready = expr", target.guards, target.machineName
  )

proc addEffectClause*(clauses: var HookClauses, target: HookTarget, line: NimNode) =
  ## Reads `effect Name = code` or `effect Name:` with a block.
  clauses.effects.addBinding(
    line, "effect", "effect Beep = code", target.effects, target.machineName
  )

proc setUnhandledClause*(clauses: var HookClauses, target: HookTarget, line: NimNode) =
  ## Takes the body of an `unhandled` clause. The caller has checked the
  ## shape of the clause and that it is the first one.
  clauses.unhandled = clauseBody(line)
  if givesState(clauses.unhandled, target.states, target.stateType):
    error(unhandledValueText, clauses.unhandled)

# --- Compile-time probes --------------------------------------------------------

proc gcsafeCheck*(
    closure: NimNode, what, machineName: string, place: NimNode
): NimNode =
  ## Emits a compile-time `gcsafe` probe: an error at the first statement of
  ## `place` when `closure` compiles only with `gcsafe` taken on trust.
  let message =
    what & " in `drive` for `" & machineName &
    "` is not gcsafe (drivers invoke callbacks from the chronos event loop)"
  let stop = nnkPragma.newTree(nnkExprColonExpr.newTree(ident"error", newLit(message)))
  var first = place
  while first.kind in {nnkStmtList, nnkStmtListExpr} and first.len > 0:
    first = first[0]
  let trusted = closure.copyNimTree
  trusted.body = nnkPragmaBlock.newTree(
    nnkPragma.newTree(nnkCast.newTree(newEmptyNode(), ident"gcsafe")), trusted.body
  )
  nnkWhenStmt.newTree(
    nnkElifBranch.newTree(
      infix(
        newCall(bindSym"compiles", nnkPar.newTree(trusted)),
        "and",
        prefix(newCall(bindSym"compiles", nnkPar.newTree(closure)), "not"),
      ),
      stop.withPlace(first),
    )
  )

proc lambdaOf(param, paramType, body: NimNode): NimNode =
  ## `(proc(param: paramType) = body)`
  nnkPar.newTree(
    nnkLambda.newTree(
      newEmptyNode(),
      newEmptyNode(),
      newEmptyNode(),
      nnkFormalParams.newTree(
        newEmptyNode(), nnkIdentDefs.newTree(param, paramType, newEmptyNode())
      ),
      newEmptyNode(),
      newEmptyNode(),
      newStmtList(body),
    )
  )

proc emitEventTypeCheck*(target: HookTarget, eventArg: NimNode): NimNode =
  ## Verifies at compile time that the event type of `target` has a `.trigger`
  ## field of the trigger type. Works for `{.requiresInit.}` and `not nil` types.
  let eventType = target.eventType
  let message =
    "event type `" & eventType.repr & "` for `" & target.machineName &
    "` must have a `trigger` field of type `" & $target.triggerType & "`"
  let stop = newCall(bindSym"fefsmRefuse", newLit(message), eventArg[0])
  let fieldEvent = genSym(nskParam, "ev")
  let hasField = lambdaOf(
    fieldEvent,
    eventType.copyNimTree,
    nnkDiscardStmt.newTree(newDotExpr(fieldEvent, ident"trigger")),
  )
  let typedEvent = genSym(nskParam, "ev")
  let rightType = lambdaOf(
    typedEvent,
    eventType.copyNimTree,
    nnkWhenStmt.newTree(
      nnkElifBranch.newTree(
        infix(
          newCall(bindSym"typeof", newDotExpr(typedEvent, ident"trigger")),
          "isnot",
          target.triggerType,
        ),
        nnkPragma.newTree(nnkExprColonExpr.newTree(ident"error", newLit("mismatch"))),
      )
    ),
  )
  nnkWhenStmt.newTree(
    nnkElifBranch.newTree(
      prefix(newCall(bindSym"compiles", hasField), "not"), stop
    ),
    nnkElifBranch.newTree(
      prefix(newCall(bindSym"compiles", rightType), "not"), stop.copyNimTree
    ),
  )

# --- Hook emission --------------------------------------------------------------

const pragmaSlot = 4 ## The child of a routine node that holds its pragmas.

proc withGcsafe(routine: NimNode, gcsafe: bool): NimNode =
  ## The one place that makes a generated hook `gcsafe`: adds the pragma
  ## before `raises`, which each hook has as its last pragma.
  if gcsafe:
    let pragmas = routine[pragmaSlot]
    pragmas.insert(pragmas.len - 1, ident"gcsafe")
  routine

proc definitionOf(forward, body: NimNode): NimNode =
  ## The definition of the routine that `forward` declares. The body is the
  ## last child of a routine. It goes through `quote`, which gives it the place
  ## of this module, as `quote` does for the body of each other hook.
  let code = quote:
    `body`
  result = forward.copyNimTree
  result[^1] = newStmtList(code)

proc stripTrailingComments(body: NimNode): NimNode =
  result = body.copyNimTree
  if result.kind == nnkStmtList:
    while result.len > 0 and result[^1].kind == nnkCommentStmt:
      result.del(result.len - 1)

func isBound(branches: openArray[HookBranch], name: string): bool =
  for (bound, _, _) in branches:
    if bound.eqIdent(name):
      return true
  false

proc checkComplete(target: HookTarget, clauses: HookClauses, bodyPlace: NimNode) =
  ## Stops with one error that names each guard and each effect of the
  ## machine that the block does not bind.
  var missing: seq[string]
  for guard in target.guards:
    if not clauses.guards.isBound(guard):
      missing.add("guard " & guard)
  for effect in target.effects:
    if not clauses.effects.isBound(effect):
      missing.add("effect " & effect)
  if missing.len > 0:
    error(
      "missing bindings for `" & target.machineName & "`: " & missing.join(", "), bodyPlace
    )

proc hookProbe(
    target: HookTarget, what: string, ctxType, param, paramType, returnType, code: NimNode
): NimNode =
  ## The `gcsafe` probe of the body of one hook, `code`. `param` is the
  ## parameter between the context and the event.
  let ctxName = target.ctxName
  let eventParam = target.eventParam
  let eventType = target.eventType
  let probeBody = code.copyNimTree
  gcsafeCheck(
    quote do:
      proc(
          `ctxName`: `ctxType`, `param`: `paramType`, `eventParam`: `eventType`
      ): `returnType` {.gcsafe.} =
        `probeBody`,
    what,
    target.machineName,
    code,
  )

proc emitGuardHook(target: HookTarget, clauses: HookClauses, gcsafe: bool): NimNode =
  ## `holds*(ctx, guard, event)`, with one helper proc for each guard.
  result = newStmtList()
  let ctxName = target.ctxName
  let guardCtxType = immutableType(target.ctxType)
  let guardType = target.guardType
  let eventParam = target.eventParam
  let eventType = target.eventType
  if gcsafe:
    for (name, code, _) in clauses.guards:
      let probeGuard = genSym(nskParam, "guard")
      result.add hookProbe(
        target, "guard `" & name & "`", guardCtxType, probeGuard, guardType, bindSym"bool",
        code,
      )
  let guardParam = genSym(nskParam, "guard")
  let helpers = newStmtList()
  let dispatch = nnkCaseStmt.newTree(guardParam)
  for (name, code, _) in clauses.guards:
    let helper = genSym(nskProc, "guard_" & name)
    let helperBody = stripTrailingComments(code)
    let helperDef = quote:
      proc `helper`(
          `ctxName`: `guardCtxType`, `eventParam`: `eventType`
      ): bool {.inline, raises: [].} =
        `helperBody`
    helpers.add(helperDef.withGcsafe(gcsafe))
    let call = newCall(helper, ctxName, eventParam)
    call.copyLineInfo(code)
    dispatch.add(nnkOfBranch.newTree(newDotExpr(guardType, ident(name)), call))
  let returnDispatch = nnkReturnStmt.newTree(dispatch)
  let holds = quote:
    proc holds*(
        `ctxName`: `guardCtxType`, `guardParam`: `guardType`, `eventParam`: `eventType`
    ): bool {.raises: [].} =
      `helpers`
      `returnDispatch`
  result.add(holds.withGcsafe(gcsafe))

proc unhandledForward(target: HookTarget, gcsafe: bool): NimNode =
  ## The forward declaration of `unhandled*(ctx, state, event)`.
  let ctxName = target.ctxName
  let ctxType = target.ctxType
  let stateParam = ident"state"
  let stateType = target.stateType
  let eventParam = target.eventParam
  let eventType = target.eventType
  let forward = quote:
    proc unhandled*(
        `ctxName`: `ctxType`, `stateParam`: `stateType`, `eventParam`: `eventType`
    ) {.raises: [].}
  forward.withGcsafe(gcsafe)

proc effectHelper(
    target: HookTarget, name: string, code: NimNode, readsEvent, gcsafe: bool
): tuple[definition, call: NimNode] =
  ## The proc that holds the body of one effect, and the call that runs it. It
  ## takes the event only when the body reads it.
  let helper = genSym(nskProc, "effect_" & name)
  let params = nnkFormalParams.newTree(
    newEmptyNode(), newIdentDefs(target.ctxName, target.ctxType.copyNimTree)
  )
  result.call = newCall(helper, target.ctxName)
  if readsEvent:
    params.add(newIdentDefs(target.eventParam, target.eventType.copyNimTree))
    result.call.add(target.eventParam)
  result.call.copyLineInfo(code)
  let raisesNothing = nnkExprColonExpr.newTree(ident"raises", nnkBracket.newTree())
  let definition = nnkProcDef.newTree(
    helper,
    newEmptyNode(),
    newEmptyNode(),
    params,
    nnkPragma.newTree(ident"inline", raisesNothing),
    newEmptyNode(),
    code,
  )
  result.definition = definition.withGcsafe(gcsafe)

proc emitEffectHooks(
    target: HookTarget,
    clauses: HookClauses,
    gcsafe, staticChecks: bool,
): NimNode =
  ## The two `runEffect*` overloads, with one helper proc for each effect.
  ## An effect that reads the event cannot run as a start, state or group
  ## effect: the 2-argument overload raises for it, and with `staticChecks`
  ## a check of the machine refuses such a use when the module compiles.
  result = newStmtList()
  let ctxName = target.ctxName
  let ctxType = target.ctxType
  let effectType = target.effectType
  let eventParam = target.eventParam
  let eventType = target.eventType
  # Plain identifiers, because each overload has a forward declaration and a
  # definition, and the names of their parameters must be the same.
  let effectParam = freshParamIdent("fefsmEffect", [ctxName, eventParam])
  let transitionCase = nnkCaseStmt.newTree(effectParam)
  let lifecycleCase = nnkCaseStmt.newTree(effectParam)
  let helpers = newStmtList()
  var anyReadsEvent = false
  for (name, code, place) in clauses.effects:
    if gcsafe:
      let probeEffect = genSym(nskParam, "effect")
      result.add hookProbe(
        target, "effect `" & name & "`", ctxType, probeEffect, effectType, newEmptyNode(),
        code,
      )
    let effectValue = newDotExpr(effectType, ident(name))
    let readsEvent = usesIdent(code, $eventParam)
    let helper = target.effectHelper(name, code, readsEvent, gcsafe)
    helpers.add(helper.definition)
    transitionCase.add(nnkOfBranch.newTree(effectValue, newStmtList(helper.call)))
    if readsEvent:
      anyReadsEvent = true
      if staticChecks:
        result.add newCall(
          bindSym"fefsmCheckBinding",
          newCall(bindSym"eventEffectProblem", target.machine, effectValue.copyNimTree),
          place,
        )
      let message = newLit(
        "effect `" & name &
          "` reads the event `" & eventType.repr &
          "` and cannot run as a state, group, or start effect"
      )
      lifecycleCase.add(
        nnkOfBranch.newTree(
          effectValue.copyNimTree,
          newStmtList(newCall(bindSym"raiseAssert", message)),
        )
      )
    else:
      lifecycleCase.add(
        nnkOfBranch.newTree(effectValue.copyNimTree, newStmtList(helper.call.copyNimTree))
      )

  let withEvent = target.withData or anyReadsEvent
  if withEvent:
    let plainCtxType = immutableType(ctxType)
    result.add quote do:
      template fefsmEventType*(
          _: typedesc[`plainCtxType`], _: typedesc[`effectType`]
      ): typedesc =
        `eventType`

  # Forward-declare both `runEffect` overloads and `unhandled` before emitting
  # bodies so an effect that steps a peer instance of the same machine sees
  # every hook.
  let lifecycleForward = withGcsafe(
    quote do:
      proc runEffect*(`ctxName`: `ctxType`, `effectParam`: `effectType`) {.raises: [].},
    gcsafe,
  )
  let transitionForward = withGcsafe(
    quote do:
      proc runEffect*(
          `ctxName`: `ctxType`, `effectParam`: `effectType`, `eventParam`: `eventType`
      ) {.raises: [].},
    gcsafe,
  )
  result.add(lifecycleForward)
  if withEvent:
    result.add(transitionForward)
  if not clauses.unhandled.isNil:
    result.add(unhandledForward(target, gcsafe))

  result.add(helpers)
  result.add(lifecycleForward.definitionOf(lifecycleCase))
  if withEvent:
    result.add(transitionForward.definitionOf(transitionCase))

proc emitUnhandledHook(target: HookTarget, body: NimNode, gcsafe: bool): NimNode =
  ## `unhandled*(ctx, state, event)`, which must give no value.
  result = newStmtList()
  let forward = unhandledForward(target, gcsafe)
  if gcsafe:
    result.add hookProbe(
      target, "`unhandled`", target.ctxType, ident"state", target.stateType,
      newEmptyNode(), body,
    )
  result.add(forward.definitionOf(newCall(bindSym"fefsmNoValue", body)))

proc emitBindOnce*(
    target: HookTarget, bodyPlace: NimNode, hasHooks: bool
): NimNode =
  ## The call of `fefsmBindOnce` for the block. `start` takes no event, so a
  ## machine with effects has one binding for all event types.
  let place = newLit(0)
  place.copyLineInfo(bodyPlace)
  newCall(
    bindSym"fefsmBindOnce",
    newLit(target.machineName),
    nnkBracketExpr.newTree(
      bindSym"FsmMachine", target.stateType, target.triggerType, target.guardType,
      target.effectType,
    ),
    immutableType(target.ctxType),
    target.eventType.copyNimTree,
    newLit(target.effects.len == 0),
    newLit(hasHooks),
    place,
  )

proc emitContextHooks*(
    target: HookTarget,
    clauses: HookClauses,
    bodyPlace: NimNode,
    gcsafe, staticChecks: bool,
): NimNode =
  ## Checks guard/effect completeness and emits `holds*`, 2-arg and optional
  ## 3-arg `runEffect*`, and optional `unhandled*` hooks. `bodyPlace` is the
  ## node for the error about a missing binding. With `gcsafe`, each hook is
  ## `gcsafe` and each body has a probe. `staticChecks` holds when the machine
  ## is a value that a check can read when the module compiles.
  checkComplete(target, clauses, bodyPlace)
  result = newStmtList()
  if target.guards.len > 0 or target.effects.len > 0 or not clauses.unhandled.isNil:
    result.add(emitBindOnce(target, bodyPlace, hasHooks = true))
  if target.guards.len > 0:
    result.add(emitGuardHook(target, clauses, gcsafe))
  if target.effects.len > 0:
    result.add(emitEffectHooks(target, clauses, gcsafe, staticChecks))
  if not clauses.unhandled.isNil:
    result.add(emitUnhandledHook(target, clauses.unhandled, gcsafe))
