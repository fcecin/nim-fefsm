## Context hook binding (`implement`) and binding-consistency checks.
##
## `implement` binds a machine (or machine type) to a context type by
## generating `holds`, `runEffect`, and optional `unhandled` hooks with
## `{.raises: [].}`. It has no dependency on `chronos`.
##
## ```nim
## implement turnstile(booth: Booth):
##   effect Alarm = echo "  alarm"
##   effect Thanks = inc booth.coins
## ```
##
## For async chronos drivers (activities, timers, lifecycle callbacks, and a
## real exported `proc newFoo*(...)` constructor), use `drive` from
## `fefsm/fsm_driver`.

import std/macros
import ./private/[hookgen, parts]

const reservedNames = ["state", "guard", "effect", "result"]
  ## The names that the code of `implement` uses for its own parameters.

macro implementFor(
    machine: typed, context, eventArg: untyped, body: untyped
): untyped =
  let place = newEmptyNode()
  place.copyLineInfo(machine)
  let target = hookTargetOf(machine, context, eventArg, "implement", reservedNames)

  var clauses: HookClauses
  for raw in body:
    if raw.isBlankClause:
      continue
    let (line, _) = normalizeClause(raw)
    case line.clauseHead
    of "guard":
      clauses.addGuardClause(target, line)
    of "effect":
      clauses.addEffectClause(target, line)
    of "unhandled":
      if line.kind != nnkCall or line.len != 2 or line[1].kind != nnkStmtList:
        error("`unhandled` syntax is `unhandled:` or `unhandled = code`", line)
      if not clauses.unhandled.isNil:
        error("duplicate `unhandled` binding", line[0])
      clauses.setUnhandledClause(target, line)
    else:
      error(
        "expected `guard`, `effect`, or `unhandled` in `implement` (use `drive` from `fefsm/fsm_driver` for activities and timers)",
        line,
      )

  result = newStmtList()
  if target.withData:
    result.add emitEventTypeCheck(target, eventArg)
  result.add emitContextHooks(
    target,
    clauses,
    body,
    gcsafe = false,
    staticChecks = not target.isType,
  )
  result.placeExports(place)

macro implement*(head, body: untyped): untyped =
  ## Binds a machine (or machine type) to a context for standalone `step`/`start`
  ## execution:
  ##
  ## * `implement turnstile(booth: Booth):` — events are bare triggers (`event` in scope)
  ## * `implement door(hall: Hall, attempt: Attempt):` — events carry payload data
  ## * `implement FetchMachine(job: Job):` — binds to a parameterized machine type
  ##
  ## One module of a program binds a machine type to a context type, above the
  ## first `step`/`start` call for those types. A second binding needs a context
  ## type of its own (or `distinct` type).
  checkHead(head, "implement")
  newStmtList(
    topLevelCheck("implement", head),
    newCall(
      bindSym"implementFor",
      head[0],
      head[1],
      (if head.len == 3: head[2] else: newEmptyNode()),
      body,
    ),
  )
