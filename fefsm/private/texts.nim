## Shared formatting helpers for transition labels, origins, and diagnostics.

{.push raises: [].}

import std/strutils
import ../fsm_core

func guardLabels*(guards, negated: openArray[string]): seq[string] =
  ## Formats positive guards as `G` and negated guards as `!G`.
  for g in guards:
    result.add(g)
  for g in negated:
    result.add("!" & g)

func arrowLabel*(
    triggers, guards, negated, effects: openArray[string]
): string =
  ## Formats a transition label: `Triggers[Guards] / {Effects}`.
  result =
    if triggers.len == 1:
      triggers[0]
    else:
      "{" & triggers.join(", ") & "}"
  let terms = guardLabels(guards, negated)
  if terms.len > 0:
    result &= "[" & terms.join(", ") & "]"
  if effects.len > 0:
    result &= " / {" & effects.join(", ") & "}"

func startLine*(state: string, effects: openArray[string]): string =
  ## Formats a start transition with effects: `initial Idle / {Setup}`.
  "initial " & state & " / {" & effects.join(", ") & "}"

func originText*(origin: FsmCodeOrigin): string =
  ## Formats a source location as `file.nim(line)` (or `""` if unknown).
  if origin.file.len == 0:
    return ""
  origin.file & "(" & $origin.line & ")"

func originPrefix*(origin: FsmCodeOrigin): string =
  ## Returns `file.nim(line): ` when `origin` has a filename, else `""`.
  let loc = originText(origin)
  if loc.len > 0: loc & ": " else: ""
