## Nim identifier equality for names that the library keeps as strings at run
## time, such as the name of a group.
##
## Invariants:
## * This module imports only `std/strutils`, so `fsm_core` can import it.
## * `nimIdentEq` is the rule of the Nim language: the first character must be
##   the same, and the rest is compared with no regard to letter case or
##   underscores. An empty name is equal to no name, not even to itself.
## * At compile time `eqIdent` of `std/macros` applies the same rule to nodes.
##   A macro that compares a name with a name of a run-time table (a group
##   name) uses `nimIdentEq`, so that both sides agree on each name.

{.push raises: [].}

import std/strutils

func nimIdentEq*(a, b: string): bool {.inline.} =
  ## True when `a` and `b` are the same Nim identifier.
  a.len > 0 and b.len > 0 and a[0] == b[0] and cmpIgnoreStyle(a, b) == 0
