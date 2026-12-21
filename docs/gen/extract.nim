## AST extraction helpers for the documentation generator.
## `declarationsOf(path)` splices an example's declarations into a generator
## module without executing its top-level demo statements.

import std/[macros, os]

const here = currentSourcePath().parentDir()
const kept = ["machine", "implement", "drive", "notation"]

proc parsed(path: string): NimNode =
  let full = here / path
  parseStmt(staticRead(full), full)

proc isKept(node: NimNode): bool =
  if node.kind notin {nnkCommand, nnkCall} or node[0].kind != nnkIdent:
    return false
  for name in kept:
    if node[0].eqIdent(name):
      return true
  false

macro declarationsOf*(path: static string): untyped =
  result = newStmtList()
  for node in parsed(path):
    case node.kind
    of nnkImportStmt, nnkFromStmt, nnkTypeSection, nnkConstSection, nnkLetSection,
        nnkVarSection, nnkProcDef, nnkFuncDef, nnkMethodDef, nnkTemplateDef,
        nnkMacroDef, nnkIteratorDef, nnkConverterDef:
      result.add(node)
    of nnkCommand, nnkCall:
      if node.isKept:
        result.add(node)
    of nnkCommentStmt, nnkForStmt, nnkWhileStmt, nnkAsgn, nnkDiscardStmt, nnkStaticStmt:
      discard
    of nnkWhenStmt:
      if node.len != 1 or not node[0][0].eqIdent("isMainModule"):
        error("unsupported `when` in example (only `when isMainModule` is skipped)", node)
    else:
      error("unsupported top-level statement in example: " & $node.kind, node)

macro timersOf*(path, name: static string): untyped =
  ## Extracts `after` timer declarations from `drive name(...)` in `path`.
  let timers = genSym(nskVar, "timers")
  result = newStmtList(newVarStmt(timers, newCall(ident"newJArray")))
  var found = false
  for node in parsed(path):
    if node.kind notin {nnkCommand, nnkCall} or node.len != 3 or
        not node[0].eqIdent("drive") or node[1].kind notin {nnkCall, nnkObjConstr} or
        not node[1][0].eqIdent(name):
      continue
    found = true
    for line in node[2]:
      if line.kind notin {nnkCommand, nnkCall} or not line[0].eqIdent("after"):
        continue
      if line.len != 4 or line[3].kind != nnkIdent:
        error("expected `after State, delay, Trigger`", line)
      var states: seq[NimNode]
      case line[1].kind
      of nnkIdent:
        states.add(line[1])
      of nnkCurly:
        for state in line[1]:
          states.add(state)
      else:
        error("expected a state or set of states in `after`", line[1])
      for state in states:
        result.add(
          newCall(
            ident"add",
            timers,
            newCall(
              ident"%*",
              nnkTableConstr.newTree(
                newColonExpr(newLit("state"), newLit($state)),
                newColonExpr(
                  newLit("delay"), newCall(ident"milliseconds", line[2].copyNimTree)
                ),
                newColonExpr(newLit("trigger"), newLit($line[3])),
              ),
            ),
          )
        )
  if not found:
    error("example has no `drive " & name & "` block")
  result = newBlockStmt(result.add(timers))

import fefsm

macro expansionOf*(path, name: static string): untyped =
  ## Returns the one-level macro expansion of `machine name:` in `path`.
  for node in parsed(path):
    if node.kind in {nnkCommand, nnkCall} and node.len == 3 and
        node[0].eqIdent("machine") and node[1].kind == nnkIdent and
        node[1].eqIdent(name):
      return newLit(getAst(machine(node[1], node[2])).repr)
  error("example has no `machine " & name & "` block")
