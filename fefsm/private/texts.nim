## The one source of the text of labels, origins and verification findings.
##
## Invariants:
## * Each builder takes names and places as strings. So the typed `verify` of
##   `FsmMachine` and the erased `verify` of `FsmModel` give the same text for
##   the same finding, and a change of the text is a change in one place.
## * The text is a part of the contract of the library: tests, the compile
##   errors of `machine` and the site compare it letter by letter.
## * A `place` is the text of `originPrefix`: `file.nim(line): ` or `""`. An
##   `arrow` is a transition in arrow notation between backticks.
## * No builder raises an exception.

{.push raises: [].}

import std/strutils
import ../fsm_core

func guardLabels*(guards, negated: openArray[string]): seq[string] =
  ## Formats positive guards as `G` and negated guards as `!G`.
  for g in guards:
    result.add(g)
  for g in negated:
    result.add("!" & g)

func braced*(names: openArray[string]): string =
  ## Formats names as a set: `{A, B}`.
  "{" & names.join(", ") & "}"

func setNames*[T](values: set[T]): seq[string] =
  ## The names of the enum values in `values`.
  for value in values:
    result.add($value)

func bracedSet*[T](values: set[T]): string =
  ## Formats a set of enum values: `{A, B}`. Generic code calls this and not `$`,
  ## because the module of the caller can have a `$` of its own for the set.
  texts.braced(setNames(values))

func dotQuoted*(text: string): string =
  ## `text` as a quoted string of Graphviz DOT.
  "\"" & text.multiReplace(("\\", "\\\\"), ("\"", "\\\""), ("\n", "\\n")) & "\""

func arrowLabel*(
    triggers, guards, negated, effects: openArray[string]
): string =
  ## Formats a transition label: `Triggers[Guards] / {Effects}`.
  result =
    if triggers.len == 1:
      triggers[0]
    else:
      braced(triggers)
  let terms = guardLabels(guards, negated)
  if terms.len > 0:
    result &= "[" & terms.join(", ") & "]"
  if effects.len > 0:
    result &= " / " & braced(effects)

func startLine*(state: string, effects: openArray[string]): string =
  ## Formats a start transition with effects: `initial Idle / {Setup}`.
  "initial " & state & " / " & braced(effects)

func originText*(origin: FsmCodeOrigin): string =
  ## Formats a source location as `file.nim(line)` (or `""` if unknown).
  if origin.file.len == 0:
    return ""
  origin.file & "(" & $origin.line & ")"

func originPrefix*(origin: FsmCodeOrigin): string =
  ## Returns `file.nim(line): ` when `origin` has a filename, else `""`.
  let place = originText(origin)
  if place.len > 0: place & ": " else: ""

func hopText*(trigger: string, facts: openArray[string], target: string): string =
  ## Appends `-- Trigger[Facts] --> Target` after the source state of a witness path.
  result = " -- " & trigger
  if facts.len > 0:
    result &= "[" & facts.join(", ") & "]"
  result &= " --> " & target

# --- Verification findings ----------------------------------------------------

const contradictionText* =
  "impossible: guard constraints are contradictory (no guard assignment can satisfy them)."

func guardLimitText*(state, trigger: string, count: int): string =
  ## The text of the limit of `FsmMaxCandidateGuards` on one `(state, trigger)`.
  "state " & state & " has " & $count & " distinct guards on trigger " & trigger &
    " (verification limit is " & $FsmMaxCandidateGuards & ")"

func unhandledText*(state, trigger, facts, path: string): string =
  "unhandled: state " & state & " accepts " & trigger &
    ", but no transition fires when guards " & facts & " hold (path: " & path & ")"

func impossibleText*(place, arrow: string): string =
  place & "impossible: " & arrow & " can never fire because its guards are unsatisfiable."

func shadowedText*(place, arrow, triggers, earlier: string): string =
  ## `earlier` is the place of the one earlier transition that covers
  ## `triggers`, or `""` when earlier transitions and guard constraints cover
  ## them together.
  let cause =
    if earlier.len > 0:
      " (covered by " & earlier & ")."
    else:
      " (covered by earlier transitions and guard constraints)."
  place & "shadowed: " & arrow & " never fires on " & triggers & cause

func emptyText*(place, arrow: string): string =
  place & "empty: " & arrow & " has no triggers."

func undeclaredText*(place, arrow, triggers, state: string): string =
  place & "undeclared: " & arrow & " fires on " & triggers & ", which " & state &
    " does not accept."

func unreachableText*(state: string, origins: openArray[FsmCodeOrigin]): string =
  ## `origins` are the origins of the transitions out of `state`. The text
  ## names the ones that have a file.
  result = "unreachable: state " & state & " cannot be reached from initial."
  var places: seq[string]
  for origin in origins:
    let place = originText(origin)
    if place.len > 0:
      places.add(place)
  if places.len == 1:
    result &= " Transition out of " & state & " at " & places[0] & "."
  elif places.len > 1:
    result &=
      " Transitions out of " & state & " at " & places[0 ..^ 2].join(", ") & " and " &
      places[^1] & "."

func finalExitText*(place, arrow, state: string): string =
  place & "final exit: " & arrow & " leaves final state " & state & "."

func finalTriggersText*(state, triggers: string): string =
  "final triggers: final state " & state & " declares triggers " & triggers &
    ", but final states do not accept events."

func trapText*(state, path: string): string =
  "trap: state " & state & " has no path to a final state (path: " & path & ")"

func deadEndText*(state, path: string): string =
  "dead end: state " & state & " has no transition on its local triggers (path: " & path &
    ")"
