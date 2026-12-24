## Tests that `build`, `verified`, and `addText` work with minimal imports
## and without calling `notation(...)`.

import std/unittest
import fefsm/fsm_uml
from fefsm/fsm_core import FsmMachine, FsmNoGuard, FsmNoEffect
from fefsm/fsm_core import nil
from fefsm/fsm_verification import verified

type
  A = enum X, Y
  B = enum Go
  C = enum Ping

type M = FsmMachine[A, B, FsmNoGuard, FsmNoEffect]

type
  P = enum P0, P1
  Q = enum Hop, Stay

type N = FsmMachine[P, Q, FsmNoGuard, C]

suite "Minimal imports":
  test "uml macros bind internal symbols without requiring full fefsm import or notation":
    let built = M.build(initial = X, final = {Y}):
      X -- Go --> Y
    const checked = verified(M.build(initial = X, final = {Y}) do:
      X -- Go --> Y)
    var added = M.build(initial = X):
      discard
    added.addText("X -- Go --> Y")
    check:
      fsm_core.transitions(built, X).len == 1
      fsm_core.transitions(checked, X).len == 1
      fsm_core.transitions(added, X).len == 1

  test "groups, constraints, and start arrows work with minimal imports and no notation":
    let rich = N.build(initial = P0 / {Ping}, final = {P1}, ambient = {Stay}):
      group r = {P0}
      r.entry / {Ping}
      P0 -- Hop / {Ping} --> P1
      P0 -- Stay / {Ping}
      triggers P0, {Hop}
      ambient P1, {}
    check:
      fsm_core.transitions(rich, P0).len == 2
      fsm_core.transitions(rich, P0)[1].internal
      rich.startEffects == {Ping}
      fsm_core.groups(rich).len == 1
      fsm_core.groups(rich)[0].entries == {Ping}
      fsm_core.triggers(rich, P0) == {Hop}
      fsm_core.ambientOf(rich, P1) == {}
