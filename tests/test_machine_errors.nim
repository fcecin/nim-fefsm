## Compile-time error message and diagnostic location tests for `machine`,
## `build`, `implement`, `drive`, and `newFsmDriver`.

import std/strutils
import ./compile_check

const prelude =
  when defined(fefsmNoChronos):
    """import fefsm

"""
  else:
    """import fefsm, fefsm/fsm_driver

"""

const cases: seq[Case] = @[
  (
    "m_missing_initial",
    2,
    "machine without initial fails at block",
    """machine bad:
  A -- Go --> B
  triggers A, Go
""",
    "machine requires an `initial` state",
  ),
  (
    "m_uppercase_name",
    1,
    "machine starting with uppercase letter fails at name",
    """machine Bad:
  initial A
  final B
  A -- Go --> B
  triggers A, Go
""",
    "machine names must start with a lowercase letter",
  ),
  (
    "m_unknown_state",
    4,
    "misspelled state in arrow fails at arrow",
    """machine bad:
  initial Idle
  final Done
  Idle -- Go --> Typo
  triggers Idle, Go
""",
    "`Typo` is not a state of `bad`",
  ),
  (
    "m_unknown_guard",
    5,
    "undeclared guard with explicit `guards` line fails at guard",
    """machine bad:
  initial Idle
  final Done
  guards Ready
  Idle -- Go[Redy] --> Done
  Idle -- Go --> Done
  triggers Idle, Go
""",
    "`Redy` is not declared in `guards` of `bad`",
  ),
  (
    "m_dup_initial",
    3,
    "duplicate initial line fails at second line",
    """machine bad:
  initial A
  initial B
  final C
  A -- Go --> C
  triggers A, Go
""",
    "duplicate `initial` declaration",
  ),
  (
    "m_verify_unhandled",
    1,
    "machine with unhandled trigger fails verification at machine name",
    """machine bad:
  initial Idle
  final Done
  Idle -- Go[Ready] --> Done
  triggers Idle, Go
""",
    "machine verification failed (1 finding):",
  ),
  (
    "m_verify_impossible",
    1,
    "machine with contradictory guard fails with Impossible",
    """machine bad:
  initial Idle
  final Done
  Idle -- Go[Ready, !Ready] --> Done
  Idle -- Go --> Done
  triggers Idle, Go
""",
    "impossible:",
  ),
  (
    "m_verify_multi_shadow",
    1,
    "machine with [G] + [!G] shadowing fallback fails with Shadowed",
    """machine bad:
  initial Idle
  final Done
  Idle -- Go[Ready] --> Done
  Idle -- Go[!Ready] --> Done
  Idle -- Go --> Done
  triggers Idle, Go
""",
    "shadowed:",
  ),
  (
    "i_missing_binding",
    11,
    "implement missing an effect binding fails clearly",
    """machine m:
  initial A
  final B
  effects One, Two
  A -- Go / {One, Two} --> B
  triggers A, Go

type C = ref object

implement m(c: C):
  effect One: discard
""",
    "missing bindings for `m`: effect Two",
  ),
  (
    "i_lifecycle_reads_event",
    16,
    "implement rejects state entry effect that reads the event payload",
    """machine m:
  initial A
  final B
  effects EnterB
  A -- Go --> B
  B.entry / {EnterB}
  triggers A, Go

type
  C = ref object
  Ev = object
    trigger: MTrigger
    note: string

implement m(c: C, ev: Ev):
  effect EnterB = echo ev.note
""",
    "cannot be used as a start, state, or group entry/exit effect",
  ),
  (
    "i_unhandled_returns_value",
    10,
    "implement rejects unhandled returning a state or value",
    """machine m:
  initial A
  final B
  A -- Go --> B
  triggers A, Go

type C = ref object

implement m(c: C):
  unhandled = A
""",
    "`unhandled` must not return a value",
  ),
  (
    "i_effect_raises",
    12,
    "implement rejects effect that can raise an exception",
    """machine m:
  initial A
  final B
  effects Boom
  A -- Go / {Boom} --> B
  triggers A, Go

type C = ref object
proc risky() = raise newException(ValueError, "boom")

implement m(c: C):
  effect Boom = risky()
""",
    "can raise an unlisted exception",
  ),
  (
    "d_activity_final",
    10,
    "drive rejects activity on a final state",
    """machine m:
  initial A
  final B
  A -- Go --> B
  triggers A, Go

type C = ref object

drive m(c: C):
  activity B:
    return Go
""",
    "state `B` is final and has no visit",
  ),
  (
    "d_timer_unaccepted",
    12,
    "drive rejects timer emitting trigger not accepted by state",
    """machine m2:
  initial A
  final Done
  A -- Go --> B
  B -- Finish --> Done
  triggers A, Go
  triggers B, Finish

type C = ref object

drive m2(c: C):
  after B, 10.milliseconds, Go
""",
    "timer emits `Go`, which state `B` does not accept",
  ),
  (
    "d_group_timer_unaccepted",
    13,
    "drive rejects group timer emitting trigger not accepted by every state in group",
    """machine m:
  initial A
  final Done
  group r = {A, B}
  A -- Go --> B
  B -- Finish --> Done
  triggers A, Go
  triggers B, Finish

type C = ref object

drive m(c: C):
  afterGroup r, 10.milliseconds, Go
""",
    "group timer emits `Go`, which state `B` of group `r` does not accept",
  ),
  (
    "d_gcsafe_effect",
    12,
    "drive rejects non-gcsafe effect with clear diagnostic at the effect",
    """machine m:
  initial A
  final B
  effects Log
  A -- Go / {Log} --> B
  triggers A, Go

var globalLog: seq[string]
type C = ref object

drive m(c: C):
  effect Log = globalLog.add("hi")
""",
    "effect `Log` in `drive` for `m` is not gcsafe",
  ),
  (
    "d_gcsafe_group_deadline",
    12,
    "drive names atGroup for a group deadline that is not gcsafe",
    """import fefsm/fsm_driver
machine m:
  initial A
  final B
  group busy = {A}
  A -- Go --> B
  triggers A, Go

type C = ref object
var due = @[Moment.high]
drive m(c: C):
  atGroup busy, due[0], Go
""",
    "deadline of `atGroup` in `drive` for `m` is not gcsafe",
  ),
  (
    "d_manual_gcsafe_guard",
    13,
    "newFsmDriver rejects a non-gcsafe hand-written guard at its declaration",
    """type
  S = enum A, B
  T = enum Go
  G = enum Open
notation(S, T, G, FsmNoEffect)
let m = FsmMachine[S, T, G, FsmNoEffect].build(initial = A, final = {B}):
  A -- Go[Open] --> B
  A -- Go --> A

var answers = @[true]
type C = object

proc holds(c: C, g: G): bool =
  answers[0]

discard newFsmDriver(m, C(), T)
""",
    "hook `holds` for context `C` is not gcsafe",
  ),
  (
    "d_manual_gcsafe_hook",
    12,
    "newFsmDriver rejects non-gcsafe hand-written hook at hook declaration",
    """type
  S = enum A, B
  T = enum Go
  E = enum Log
notation(S, T, FsmNoGuard, E)
let m = FsmMachine[S, T, FsmNoGuard, E].build(initial = A, final = {B}):
  A -- Go / {Log} --> B

var globalLog: seq[string]
type C = ref object

proc runEffect(c: C, e: E) =
  globalLog.add($e)

discard newFsmDriver(m, C(), T)
""",
    "hook `runEffect` for context `C` is not gcsafe",
  ),
  (
    "d_valid_global_in_implement",
    0,
    "implement allows global access when not using chronos driver",
    """machine m:
  initial A
  final B
  effects Log
  A -- Go / {Log} --> B
  triggers A, Go

var globalLog: seq[string]
type C = ref object
  state: MState

implement m(c: C):
  effect Log = globalLog.add("ok")

let c = C(state: m.initial)
discard m.step(c, c.state, Go)
doAssert globalLog == @["ok"]
""",
    "",
  ),
  (
    "m_empty_guards",
    4,
    "machine rejects empty guard brackets `[]`",
    """machine bad:
  initial A
  final B
  A -- Go[] --> B
  triggers A, Go
""",
    "empty guard list `[]` is not allowed",
  ),
  (
    "m_dup_guard",
    4,
    "machine rejects duplicate guard name in `guards`",
    """machine bad:
  initial A
  final B
  guards Ready, Ready
  A -- Go[Ready] --> B
  A -- Go --> B
  triggers A, Go
""",
    "duplicate guard `Ready`",
  ),
  (
    "m_param_dup_effect",
    4,
    "parameterized machine rejects duplicate effect name",
    """machine bad(flag: bool):
  initial A
  final B
  effects Log, Log
  A -- Go / {Log} --> B
  triggers A, Go
""",
    "duplicate effect `Log`",
  ),
  (
    "m_param_bad_start_fx",
    2,
    "parameterized machine rejects undeclared start effect",
    """machine bad(flag: bool):
  initial A / {Missing}
  final B
  A -- Go --> B
  triggers A, Go
""",
    "`Missing` is not an effect of `bad`",
  ),
  (
    "m_param_name_collision",
    3,
    "parameterized machine checks for type name collisions",
    """type BadState = int

machine bad(flag: bool):
  initial A
  final B
  A -- Go --> B
  triggers A, Go
""",
    "which is already declared in this scope",
  ),
  (
    "d_var_context",
    9,
    "drive rejects var value context with clear message pointing to var type",
    """machine m:
  initial A
  final B
  A -- Go --> B
  triggers A, Go

type C = object

drive m(c: var C):
  onPause:
    discard
""",
    "`drive` requires a reference/value handle context (not `var`)",
  ),
  (
    "d_external_with_inline",
    10,
    "drive rejects hooks external combined with inline effect clause",
    """machine m:
  initial A
  final B
  effects Ping
  A -- Go / {Ping} --> B
  triggers A, Go

type C = ref object
drive m(c: C):
  hooks external
  effect Ping:
    discard
""",
    "`hooks external` cannot be combined with inline",
  ),
  (
    "d_reserved_scheduler",
    8,
    "drive rejects reserved context parameter name scheduler",
    """machine m:
  initial A
  final B
  A -- Go --> B
  triggers A, Go

type C = ref object
drive m(scheduler: C):
  onPause:
    discard
""",
    "`scheduler` is reserved in `drive`",
  ),
  (
    "i_multi_effect_name",
    10,
    "implement rejects multi-target effect clause instead of silently dropping names",
    """machine m:
  initial A
  final B
  effects E1, E2
  A -- Go / {E1, E2} --> B
  triggers A, Go

type C = ref object
implement m(c: C):
  effect E1, E2 = echo ""
""",
    "`effect` expects an effect name",
  ),
  (
    "m_final_in_if",
    4,
    "parameterized machine rejects final declared inside control flow",
    """machine bad(flag: bool):
  initial A
  if flag:
    final B
  A -- Go --> B
  triggers A, Go
""",
    "`final` must be declared at the top level of `machine`, not inside control flow",
  ),
  (
    "m_param_bare_return",
    9,
    "a builder rejects a bare return that would give an empty machine (L8B-01)",
    """machine bad(cache: bool):
  initial Idle
  final Done
  Idle -- Go --> Busy
  Busy -- Finish --> Done
  triggers Idle, Go
  if not cache:
    triggers Busy, Finish
    return
  Busy -- Miss --> Idle
  triggers Busy, {Finish, Miss}
""",
    "a bare `return` would give an empty machine",
  ),
  (
    "m_param_bare_break",
    9,
    "a builder rejects a bare break outside a loop or block (L8B-01)",
    """machine bad(cache: bool):
  initial Idle
  final Done
  Idle -- Go --> Busy
  Busy -- Finish --> Done
  triggers Idle, Go
  if not cache:
    triggers Busy, Finish
    break
  Busy -- Miss --> Idle
  triggers Busy, {Finish, Miss}
""",
    "a bare `break` outside a loop or block would give an empty machine",
  ),
  (
    "m_exhaustive_empty",
    4,
    "machine exhaustive {} reports at least one guard",
    """machine bad:
  initial A
  final B
  exhaustive {}
  A -- Go --> B
  triggers A, Go
""",
    "`exhaustive` requires at least one guard",
  ),
  (
    "m_group_collides_state",
    5,
    "machine rejects group colliding with state name",
    """machine bad:
  initial A
  final B
  states C
  group C = {A}
  A -- Go --> B
  triggers A, Go
""",
    "alias/group `C` collides with state `C`",
  ),
  (
    "i_table_key_reads_event",
    15,
    "implement detects event usage in table constructor key inside lifecycle effect",
    """machine m:
  initial A / {Boot}
  final B
  effects Boot
  A -- Go --> B
  triggers A, Go

type
  Ev = object
    trigger: MTrigger
    id: int
  C = ref object

implement m(c: C, ev: Ev):
  effect Boot:
    let t = {ev.id: 1}
    discard t
""",
    "cannot be used as a start, state, or group entry/exit effect",
  ),
  (
    "d_unsafe_var_hook",
    12,
    "newFsmDriver catches non-gcsafe var C hook",
    """import fefsm/fsm_driver

machine m:
  initial A
  final B
  effects Ping
  A -- Go / {Ping} --> B
  triggers A, Go

var globalLog: seq[string]
type C = object
proc runEffect(c: var C, e: MEffect) {.raises: [].} =
  globalLog.add($e)

let d = newFsmDriver(m, C(), MTrigger)
discard d
""",
    "hook `runEffect` for context `C` is not gcsafe",
  ),
  (
    "c_immutable_val_start_effect",
    -1,
    "start with immutable value context rejects var C lifecycle runEffect instead of skipping it",
    """machine m:
  initial A / {Boot}
  final B
  effects Boot
  A -- Go --> B
  triggers A, Go

type C = object
  ran: int
proc runEffect(c: var C, e: MEffect) = inc c.ran

let ctx = C()
var st = MState.A
m.start(ctx, st)
""",
    "start/step requires a mutable `var` context variable because 2-argument `runEffect` takes `var`",
  ),
  (
    "c_immutable_val_unhandled",
    9,
    "step with immutable value context rejects var C unhandled hook instead of skipping it",
    """machine m:
  initial A
  final B
  A -- Go --> B
  triggers A, Go

type C = object
  seen: int
proc unhandled(c: var C, s: MState, ev: MTrigger) = inc c.seen

let ctx = C()
var st = MState.A
discard m.step(ctx, st, MTrigger.Go)
""",
    "`unhandled` takes `var C`, so `step` requires a mutable `var` context variable",
  ),
  (
    "d_var_unhandled_returns_value",
    -1,
    "newFsmDriver rejects var C unhandled hook that returns a value",
    """machine m:
  initial A
  final B
  A -- Go --> B
  triggers A, Go

type C = object
proc unhandled(c: var C, s: MState, ev: MTrigger): bool {.gcsafe, raises: [].} =
  true

let d = newFsmDriver(m, C(), MTrigger)
discard d
""",
    "`unhandled` must have no return value",
  ),
  (
    "i_strformat_reads_event_lifecycle",
    17,
    "implement detects strformat interpolation reading event inside lifecycle effect",
    """import std/strformat

machine m:
  initial A / {Boot}
  final B
  effects Boot
  A -- Go --> B
  triggers A, Go

type
  Ev = object
    trigger: MTrigger
    id: int
  C = ref object

implement m(c: C, ev: Ev):
  effect Boot:
    let s = fmt"id={ev.id}"
    discard s
""",
    "cannot be used as a start, state, or group entry/exit effect",
  ),
  (
    "m_duplicate_guard_constraint",
    5,
    "machine rejects duplicate guard inside exclusive constraint",
    """machine bad:
  initial A
  final B
  guards G1
  exclusive {G1, G1}
  A -- Go --> B
  triggers A, Go
""",
    "duplicate guard `G1` in `exclusive`",
  ),
  (
    "m_dup_triggers_param",
    6,
    "parameterized machine rejects duplicate top-level triggers for same state",
    """machine bad(flag: bool):
  initial A
  final B
  A -- Go --> B
  triggers A, Go
  triggers A, Go
""",
    "duplicate `triggers` declaration",
  ),
  (
    "m_exported_const_param",
    4,
    "parameterized machine rejects exported const alias",
    """machine bad(flag: bool):
  initial A
  final B
  const x* = {A}
  A -- Go --> B
  triggers A, Go
""",
    "alias syntax is `const name = {A, B}`",
  ),
  (
    "m_cond_group_collides_lower_top",
    5,
    "parameterized machine rejects control-flow group colliding with lower top-level group",
    """machine bad(flag: bool):
  initial A
  final B
  if flag:
    group r = {A}
  group r = {A}
  A -- Go --> B
  triggers A, Go
""",
    "duplicate alias or group `r` in `bad`",
  ),
  (
    "m_param_in_initial",
    2,
    "parameterized machine rejects parameter reference in initial",
    """machine bad(flag: bool):
  initial flag
  final B
  A -- Go --> B
  triggers A, Go
""",
    "`flag` is a local variable or parameter and cannot be used in `initial`",
  ),
  (
    "c_var_state_unhandled",
    8,
    "unhandled with var state parameter fails instead of silently skipping",
    """machine m:
  initial A
  final B
  A -- Go --> B
  triggers A, Go

type C = ref object
proc unhandled(c: C, s: var MState, ev: MTrigger) {.gcsafe, raises: [].} =
  s = MState.B

let c = C()
var st = MState.A
discard m.step(c, st, MTrigger.Go)
""",
    "must take state `MState` by value, not `var`",
  ),
  (
    "i_unhandled_returns_int",
    11,
    "implement unhandled returning non-state int value fails via fefsmNoValue",
    """machine m:
  initial A
  final B
  A -- Go --> B
  triggers A, Go

type C = ref object
implement m(c: C):
  unhandled:
    let x = 42
    x
""",
    "must not return a value",
  ),
  (
    "i_strformat_amp_lifecycle",
    17,
    "implement detects &\"...\" strformat interpolation reading event inside lifecycle effect",
    """import std/strformat

machine m:
  initial A / {Boot}
  final B
  effects Boot
  A -- Go --> B
  triggers A, Go

type
  Ev = object
    trigger: MTrigger
    id: int
  C = ref object

implement m(c: C, ev: Ev):
  effect Boot:
    let s = &"id={ev.id}"
    discard s
""",
    "cannot be used as a start, state, or group entry/exit effect",
  ),
  (
    "i_strformat_call_lifecycle",
    17,
    "implement detects fmt(\"...\") call reading event inside lifecycle effect",
    """import std/strformat

machine m:
  initial A / {Boot}
  final B
  effects Boot
  A -- Go --> B
  triggers A, Go

type
  Ev = object
    trigger: MTrigger
    id: int
  C = ref object

implement m(c: C, ev: Ev):
  effect Boot:
    let s = fmt("id={ev.id}")
    discard s
""",
    "cannot be used as a start, state, or group entry/exit effect",
  ),
  (
    "u_build_header_line",
    7,
    "build header error reports at build call site rather than enum definition",
    """type
  S = enum A, B
  T = enum Go
notation(S, T, FsmNoGuard, FsmNoEffect)
type M = FsmMachine[S, T, FsmNoGuard, FsmNoEffect]

let m = M.build(final = {B}):
  A -- Go --> B
discard m
""",
    "type mismatch",
  ),
  (
    "u_build_bare_break",
    9,
    "build rejects a bare break that would leave its hidden block (L10B-01)",
    """type
  S = enum A, B
  T = enum Go
  M = FsmMachine[S, T, FsmNoGuard, FsmNoEffect]

proc make(short: bool): M =
  M.build(initial = B, final = {A}):
    if short:
      break
    B -- Go --> A

discard make(true)
""",
    "a bare `break` outside a loop or block would give an empty machine",
  ),
  (
    "u_build_inner_break_ok",
    0,
    "build keeps a break inside a user loop and a return (L10B-01)",
    """type
  S = enum A, B
  T = enum Go
  M = FsmMachine[S, T, FsmNoGuard, FsmNoEffect]

proc make(early: bool): M =
  result = M.init(initial = A)
  let made = M.build(initial = B, final = {A}):
    for state in [B, A]:
      if state == A:
        break
      state -- Go --> A
    if early:
      return
  result = made

doAssert make(false).initial == B and make(false).transitions(B).len == 1
doAssert make(true).initial == A and make(true).transitions(B).len == 0
""",
    "",
  ),
  (
    "m_cond_group_collides_state",
    5,
    "parameterized machine rejects conditional group colliding with state name",
    """machine bad(flag: bool):
  initial A
  final B
  if flag:
    group A = {B}
  A -- Go --> B
  triggers A, Go
""",
    "alias/group `A` collides with state `A`",
  ),
  (
    "m_cond_group_empty",
    5,
    "parameterized machine rejects empty conditional group",
    """machine bad(flag: bool):
  initial A
  final B
  if flag:
    group r = {}
  A -- Go --> B
  triggers A, Go
""",
    "group `r` must contain at least one state",
  ),
  (
    "m_param_constraint_local",
    6,
    "parameterized machine rejects local variable in guard constraint",
    """machine bad(flag: bool):
  initial A
  final B
  guards G1
  let loc = G1
  exclusive {loc, G1}
  A -- Go --> B
  triggers A, Go
""",
    "`loc` is a local variable or parameter and cannot be used in `exclusive`",
  ),
  (
    "m_param_alias_wrong_kind",
    5,
    "parameterized machine rejects trigger alias used in state position",
    """machine bad(flag: bool):
  initial A
  final B
  const ts = {Go}
  ts -- Go --> B
  triggers A, Go
""",
    "expected a state",
  ),
  (
    "c_generic_var_ctx_unhandled",
    8,
    "generic unhandled taking var C on immutable ctx fails instead of silently skipping",
    """machine m:
  initial A
  final B
  A -- Go --> B
  triggers A, Go

type C = object
proc unhandled(c: var C, s: MState, ev: auto) {.gcsafe, raises: [].} =
  discard

let c = C()
var st = MState.A
discard m.step(c, st, MTrigger.Go)
""",
    "`unhandled` takes `var C`",
  ),
  (
    "m_group_subtract_typo",
    5,
    "machine rejects undeclared state typo on right-hand side of set subtraction",
    """machine bad:
  initial A
  final B
  const all = {A, B}
  group r = all - {Typo}
  A -- Go --> B
  triggers A, Go
""",
    "`Typo` is not a state of `bad`",
  ),
  (
    "m_group_collides_guard",
    5,
    "machine rejects group colliding with declared guard name",
    """machine bad:
  initial A
  final B
  guards G1
  group G1 = {A}
  A -- Go --> B
  triggers A, Go
""",
    "alias/group `G1` collides with guard `G1`",
  ),
  (
    "m_group_collides_param",
    4,
    "parameterized machine rejects group colliding with parameter name",
    """machine bad(flag: bool):
  initial A
  final B
  group flag = {A}
  A -- Go --> B
  triggers A, Go
""",
    "alias/group `flag` collides with parameter `flag`",
  ),
  (
    "i_strformat_suffix_lifecycle",
    17,
    "implement detects strformat interpolation with numeric suffix reading event in lifecycle effect",
    """import std/strformat

machine m:
  initial A / {Boot}
  final B
  effects Boot
  A -- Go --> B
  triggers A, Go

type
  Ev = object
    trigger: MTrigger
    id: int
  C = ref object

implement m(c: C, ev: Ev):
  effect Boot:
    let s = fmt"{ev.id + 1'i32}"
    discard s
""",
    "cannot be used as a start, state, or group entry/exit effect",
  ),
  (
    "i_ufcs_fmt_receiver_lifecycle",
    17,
    "implement detects UFCS ev.fmt(\"short\") receiver reading event in lifecycle effect",
    """machine m:
  initial A / {Boot}
  final B
  effects Boot
  A -- Go --> B
  triggers A, Go

type
  Ev = object
    trigger: MTrigger
    id: int
  C = ref object

proc fmt(ev: Ev, tag: string): string = tag & $ev.id

implement m(c: C, ev: Ev):
  effect Boot:
    let s = ev.fmt("short")
    discard s
""",
    "cannot be used as a start, state, or group entry/exit effect",
  ),
  (
    "d_type_typo_state_timer",
    14,
    "drive on machine type rejects misspelled state timer target instead of dropping it silently",
    """import fefsm/fsm_driver

machine m(flag: bool):
  initial Asking
  final Done
  if flag:
    group active = {Asking}
  Asking -- Timeout --> Done
  triggers Asking, Timeout

type C = ref object

drive MMachine(c: C):
  after Askng, 10.milliseconds, Timeout
""",
    "`Askng` is not a state or visible state set of `MMachine`; name a group with `afterGroup Askng, ...`",
  ),
  (
    "d_type_dotted_timer",
    10,
    "drive on a machine type reports the full dotted timer subject",
    """machine m:
  initial Asking
  final Done
  Asking -- Timeout --> Done
  triggers Asking, Timeout

type C = ref object

drive MMachine(c: C):
  after mymod.busy, 10.milliseconds, Timeout
""",
    "`mymod.busy` is not a state or visible state set of `MMachine`; name a group with `afterGroup busy, ...`",
  ),
  (
    "d_type_dotted_timer_no_metadata",
    7,
    "drive reports a dotted timer subject on a manually defined machine type",
    """type
  S = enum Shut, Open
  T = enum Unlock
  Gate = FsmMachine[S, T, FsmNoGuard, FsmNoEffect]
  C = ref object
drive Gate(c: C):
  after DoorState.Opne, 2.milliseconds, Unlock
""",
    "`DoorState.Opne` is not a state or visible state set of `Gate`",
  ),
  (
    "d_after_group_typo",
    13,
    "afterGroup rejects a name that is no group",
    """import fefsm/fsm_driver

machine m:
  initial Asking
  final Done
  group active = {Asking}
  Asking -- Timeout --> Done
  triggers Asking, Timeout

type C = ref object

drive m(c: C):
  afterGroup typoReg, 10.milliseconds, Timeout
""",
    "unknown group `typoReg` (groups: active)",
  ),
  (
    "d_after_group_state",
    13,
    "afterGroup rejects a state",
    """import fefsm/fsm_driver

machine m:
  initial Asking
  final Done
  group active = {Asking}
  Asking -- Timeout --> Done
  triggers Asking, Timeout

type C = ref object

drive m(c: C):
  afterGroup Asking, 10.milliseconds, Timeout
""",
    "unknown group `Asking` (groups: active)",
  ),
  (
    "d_after_group_typo_context_event",
    18,
    "afterGroup rejects a name that is no group when the event reads the context (L20B-02)",
    """import fefsm/fsm_driver

machine m:
  initial Asking
  final Done
  group active = {Asking}
  Asking -- Timeout --> Done
  triggers Asking, Timeout

type
  Ev = object
    trigger: MTrigger
    tag: string
  C = ref object
    tag: string

drive m(c: C, ev: Ev):
  afterGroup typoReg, 10.milliseconds, Ev(trigger: MTrigger.Timeout, tag: c.tag)
""",
    "unknown group `typoReg` (groups: active)",
  ),
  (
    "d_after_final_context_event",
    17,
    "after rejects a final state statically even when the event reads the context (L20B-02)",
    """import fefsm/fsm_driver

machine m:
  initial Asking
  final Done
  Asking -- Timeout --> Done
  triggers Asking, Timeout

type
  Ev = object
    trigger: MTrigger
    tag: string
  C = ref object
    tag: string

drive m(c: C, ev: Ev):
  after Done, 10.milliseconds, Ev(trigger: MTrigger.Timeout, tag: c.tag)
""",
    "state `Done` is final and has no visit, so this timer can never fire",
  ),
  (
    "d_unknown_clause",
    13,
    "drive names each clause that it knows when it finds another one",
    """import fefsm/fsm_driver

machine m:
  initial Asking
  final Done
  group active = {Asking}
  Asking -- Timeout --> Done
  triggers Asking, Timeout

type C = ref object

drive m(c: C):
  onHandofStall(state, count):
    discard
""",
    "expected `guard`, `effect`, `activity`, `after`, `at`, `afterGroup`, `atGroup`, `onStep`, `onDrop`, `onPause`, `onResume`, `onClose`, `onAbort`, `onInvalidEvent`, `onHandoffStall`, `unhandled`, `handoff`, or `hooks external`",
  ),
  (
    "d_after_region_renamed",
    15,
    "drive points the 1.x clause afterRegion at its new name",
    """import fefsm/fsm_driver

machine m:
  initial Asking
  final Done
  group active = {Asking, Backoff}
  Asking -- Fail --> Backoff
  {Asking, Backoff} -- Timeout --> Done
  triggers Asking, {Fail, Timeout}
  triggers Backoff, Timeout

type C = ref object

drive m(c: C):
  afterRegion active, 10.milliseconds, Timeout
""",
    "`afterRegion` was renamed; use `afterGroup` / `atGroup` in 2.0.0",
  ),
  (
    "d_at_region_renamed",
    15,
    "drive points the 1.x clause atRegion at its new name",
    """import fefsm/fsm_driver

machine m:
  initial Asking
  final Done
  group active = {Asking, Backoff}
  Asking -- Fail --> Backoff
  {Asking, Backoff} -- Timeout --> Done
  triggers Asking, {Fail, Timeout}
  triggers Backoff, Timeout

type C = ref object

drive m(c: C):
  atRegion "active", Moment.high, Timeout
""",
    "`atRegion` was renamed; use `afterGroup` / `atGroup` in 2.0.0",
  ),
  (
    "d_on_stop_renamed",
    15,
    "drive points the 1.x clause onStop at onPause and onClose",
    """import fefsm/fsm_driver

machine m:
  initial Asking
  final Done
  group active = {Asking, Backoff}
  Asking -- Fail --> Backoff
  {Asking, Backoff} -- Timeout --> Done
  triggers Asking, {Fail, Timeout}
  triggers Backoff, Timeout

type C = ref object

drive m(c: C):
  onStop st:
    discard st
""",
    "`onStop` was renamed; use `onPause` in 2.0.0, and `onClose` for the end of the driver",
  ),
  (
    "d_after_names_group",
    15,
    "after refuses the name of a group",
    """import fefsm/fsm_driver

machine m:
  initial Asking
  final Done
  group active = {Asking, Backoff}
  Asking -- Fail --> Backoff
  {Asking, Backoff} -- Timeout --> Done
  triggers Asking, {Fail, Timeout}
  triggers Backoff, Timeout

type C = ref object

drive m(c: C):
  after active, 10.milliseconds, Timeout
""",
    "`active` is a group; write `afterGroup active, ...` for one timer over the group, or `after {State, ...}, ...` for one in each state",
  ),
  (
    "d_at_names_group",
    15,
    "at refuses the name of a group",
    """import fefsm/fsm_driver

machine m:
  initial Asking
  final Done
  group active = {Asking, Backoff}
  Asking -- Fail --> Backoff
  {Asking, Backoff} -- Timeout --> Done
  triggers Asking, {Fail, Timeout}
  triggers Backoff, Timeout

type C = ref object

drive m(c: C):
  at active, Moment.high, Timeout
""",
    "`active` is a group; write `atGroup active, ...` for one timer over the group",
  ),
  (
    "d_after_quoted_group",
    15,
    "after refuses the name of a group in quotes",
    """import fefsm/fsm_driver

machine m:
  initial Asking
  final Done
  group active = {Asking, Backoff}
  Asking -- Fail --> Backoff
  {Asking, Backoff} -- Timeout --> Done
  triggers Asking, {Fail, Timeout}
  triggers Backoff, Timeout

type C = ref object

drive m(c: C):
  after "active", 10.milliseconds, Timeout
""",
    "`after` expects a state or a set of states; name a group with `afterGroup \"active\", ...`",
  ),
  (
    "d_after_unknown_name",
    15,
    "after on a constant machine refuses a name that is no state",
    """import fefsm/fsm_driver

machine m:
  initial Asking
  final Done
  group active = {Asking, Backoff}
  Asking -- Fail --> Backoff
  {Asking, Backoff} -- Timeout --> Done
  triggers Asking, {Fail, Timeout}
  triggers Backoff, Timeout

type C = ref object

drive m(c: C):
  after Askng, 10.milliseconds, Timeout
""",
    "`Askng` is not a state or visible state set of `m`; name a group with `afterGroup Askng, ...`",
  ),
  (
    "d_after_short",
    15,
    "after with a missing trigger shows its own syntax",
    """import fefsm/fsm_driver

machine m:
  initial Asking
  final Done
  group active = {Asking, Backoff}
  Asking -- Fail --> Backoff
  {Asking, Backoff} -- Timeout --> Done
  triggers Asking, {Fail, Timeout}
  triggers Backoff, Timeout

type C = ref object

drive m(c: C):
  after Asking, 10.milliseconds
""",
    "`after` syntax is `after StateOrSet, delay, Trigger`",
  ),
  (
    "d_on_close_two",
    15,
    "onClose shows its forms",
    """import fefsm/fsm_driver

machine m:
  initial Asking
  final Done
  group active = {Asking, Backoff}
  Asking -- Fail --> Backoff
  {Asking, Backoff} -- Timeout --> Done
  triggers Asking, {Fail, Timeout}
  triggers Backoff, Timeout

type C = ref object

drive m(c: C):
  onClose(a, b):
    discard
""",
    "expected `onClose:`, `onClose = code`, `onClose state:`, or `onClose state = code`",
  ),
  (
    "d_after_group_set",
    13,
    "afterGroup rejects a set of states",
    """import fefsm/fsm_driver

machine m:
  initial Asking
  final Done
  group active = {Asking}
  Asking -- Timeout --> Done
  triggers Asking, Timeout

type C = ref object

drive m(c: C):
  afterGroup {Asking}, 10.milliseconds, Timeout
""",
    "`afterGroup` expects the name of a group",
  ),
  (
    "d_at_group_short",
    13,
    "atGroup with a missing trigger shows its own syntax",
    """import fefsm/fsm_driver

machine m:
  initial Asking
  final Done
  group active = {Asking}
  Asking -- Timeout --> Done
  triggers Asking, Timeout

type C = ref object

drive m(c: C):
  atGroup active, Moment.high
""",
    "`atGroup` syntax is `atGroup groupName, deadline, Trigger`",
  ),
  (
    "u_build_verified_rejects_defect",
    7,
    "verified(M.build(...)) rejects machine with verification defect at compile time",
    """type
  S = enum A, B
  T = enum Go
  G = enum Ok
type M = FsmMachine[S, T, G, FsmNoEffect]

const bad = verified(M.build(initial = A, final = {B}) do:
  A -- Go[Ok] --> B)
discard bad
""",
    "unhandled: state A accepts Go",
  ),
  (
    "u_chained_slash_rejected",
    5,
    "chained `/` is rejected in machine declarations",
    """machine m:
  initial A
  final B
  effects E1, E2
  A -- Go / E1 / E2 --> B
  triggers A, Go
""",
    "chained `/` is not allowed",
  ),
  (
    "c_generic_unhandled_bad_constraint",
    8,
    "generic unhandled with failing event type constraint reports error instead of skipping silently",
    """machine m:
  initial A
  final B
  A -- Go --> B
  triggers A, Go

type C = ref object
proc unhandled[Ev: int](c: C, s: MState, ev: Ev) {.gcsafe, raises: [].} =
  discard

let c = C()
var st = MState.A
discard m.step(c, st, MTrigger.Go)
""",
    "`unhandled` matches",
  ),
  (
    "m_group_intersect_typo",
    5,
    "machine rejects undeclared state typo inside set intersection",
    """machine bad:
  initial A
  final B
  const all = {A, B}
  group r = all * {A, Typo}
  A -- Go --> B
  triggers A, Go
""",
    "`Typo` is not a state of `bad`",
  ),
  (
    "i_step_wrong_event_type_compile_error",
    14,
    "implement with payload event rejects stepping with bare trigger at compile time",
    """machine m:
  initial A
  final B
  effects Log
  A -- Go / {Log} --> B
  triggers A, Go

type
  Ev = object
    trigger: MTrigger
    id: int
  C = ref object

implement m(c: C, ev: Ev):
  effect Log:
    discard ev.id

let c = C()
var st = MState.A
discard m.step(c, st, MTrigger.Go)
""",
    "transition effect hook expects bound event type",
  ),
  (
    "i_callstrlit_ufcs_fmt_lifecycle",
    17,
    "implement detects ev.fmt\"tag\" receiver reading event in lifecycle effect",
    """machine m:
  initial A / {Boot}
  final B
  effects Boot
  A -- Go --> B
  triggers A, Go

type
  Ev = object
    trigger: MTrigger
    id: int
  C = ref object

proc fmt(ev: Ev, tag: string): string = tag & $ev.id

implement m(c: C, ev: Ev):
  effect Boot:
    let s = ev.fmt"short"
    discard s
""",
    "cannot be used as a start, state, or group entry/exit effect",
  ),
  (
    "i_fmt_custom_delims_lifecycle",
    17,
    "implement detects fmt(\"<ev.id>\", '<', '>') custom delimiters in lifecycle effect",
    """import std/strformat

machine m:
  initial A / {Boot}
  final B
  effects Boot
  A -- Go --> B
  triggers A, Go

type
  Ev = object
    trigger: MTrigger
    id: int
  C = ref object

implement m(c: C, ev: Ev):
  effect Boot:
    let s = fmt("<ev.id>", '<', '>')
    discard s
""",
    "cannot be used as a start, state, or group entry/exit effect",
  ),
  (
    "i_fmt_concat_lifecycle",
    17,
    "implement detects fmt(\"id=\" & \"{ev.id}\") concatenated literal in lifecycle effect",
    """import std/strformat

machine m:
  initial A / {Boot}
  final B
  effects Boot
  A -- Go --> B
  triggers A, Go

type
  Ev = object
    trigger: MTrigger
    id: int
  C = ref object

implement m(c: C, ev: Ev):
  effect Boot:
    let s = fmt("id=" & "{ev.id}")
    discard s
""",
    "cannot be used as a start, state, or group entry/exit effect",
  ),
  (
    "m_fixed_implicit_guard_collides_const",
    4,
    "fixed machine without guards line rejects const alias colliding with implicit guard",
    """machine bad:
  initial A
  final B
  const G1 = {A}
  A -- Go[G1] --> B
  A -- Go --> B
  triggers A, Go
""",
    "alias/group `G1` collides with guard `G1`",
  ),
  (
    "i_wrong_event_second_binding_line",
    27,
    "refuseWrongEvent points to the matching second implement block, not the first",
    # Regression: template formal params represent `typedesc[T]` as
    # `nnkCall(OpenSymChoice "[]", typedesc, T)` rather than `nnkBracketExpr`, so
    # `unwrapTypeDesc` previously missed it and fell back to the first sym in
    # `nnkClosedSymChoice` (whose order depended on which modules were imported).
    """machine m1:
  initial A
  final B
  effects L1
  A -- Go / {L1} --> B
  triggers A, Go

machine m2:
  initial A
  final B
  effects L2
  A -- Go / {L2} --> B
  triggers A, Go

type
  Ev1 = object
    trigger: M1Trigger
  Ev2 = object
    trigger: M2Trigger
  C1 = ref object
  C2 = ref object

implement m1(c: C1, ev: Ev1):
  effect L1:
    discard ev.trigger

implement m2(c: C2, ev: Ev2):
  effect L2:
    discard ev.trigger

let c2 = C2()
var st2 = M2State.A
discard m2.step(c2, st2, M2Trigger.Go)
""",
    "transition effect hook expects bound event type `Ev2`, got `M2Trigger`",
  ),
  (
    "i_nopayload_event_reader_rejects_payload",
    14,
    "implement without payload whose effect reads event rejects stepping with payload event",
    """machine m:
  initial A
  final B
  effects Log
  A -- Go / {Log} --> B
  triggers A, Go

type
  Ev = object
    trigger: MTrigger
    id: int
  C = ref object

implement m(c: C):
  effect Log:
    discard event

let c = C()
var st = MState.A
discard m.step(c, st, Ev(trigger: MTrigger.Go, id: 1))
""",
    "transition effect hook expects bound event type `MTrigger`, got `Ev`",
  ),
  (
    "m_group_in_triggers_error",
    5,
    "machine rejects using a state group name in triggers",
    """machine bad:
  initial A
  final B
  group Go = {A}
  triggers A, Go
  A -- Ping --> B
""",
    "`Go` is a state group and cannot be used as a trigger",
  ),
  (
    "m_guard_collides_state",
    2,
    "machine reports a guard clash at its first use before the guards line",
    """machine bad:
  initial A
  final B
  exclusive A, Other
  guards A, Other
  A -- Go[A] --> B
  triggers A, Go
""",
    "m_guard_collides_state.nim(" & $(linesOf(prelude) + 4) & ", 13)",
  ),
  (
    "m_guard_collides_trigger",
    2,
    "machine rejects guard sharing name with trigger",
    """machine bad:
  initial A
  final B
  A -- Go[Go] --> B
  A -- Go --> B
  triggers A, Go
""",
    "`Go` is already a state or trigger, cannot also be a guard",
  ),
  (
    "u_build_rejects_initial_arrow",
    9,
    "build rejects initial start arrow inside block",
    """type
  S = enum A, B
  T = enum Go
  E = enum Fx
notation(S, T, FsmNoGuard, E)
type M = FsmMachine[S, T, FsmNoGuard, E]

let m = M.build(initial = A, final = {B}):
  initial B / {Fx}
  A -- Go --> B
discard m
""",
    "`initial` belongs in the `build(initial = ...)` header",
  ),
  (
    "m_region_renamed",
    4,
    "machine points a 1.x region at its new name",
    """machine bad:
  initial A
  final B
  region busy = {A}
  A -- Go --> B
  triggers A, Go
""",
    "`region` was renamed to `group` in 2.0.0; write `group busy = ...`",
  ),
  (
    "m_region_renamed_builder",
    5,
    "a builder points a 1.x region in control flow at its new name",
    """machine bad(flag: bool):
  initial A
  final B
  if flag:
    region busy = {A}
  A -- Go --> B
  triggers A, Go
""",
    "`region` was renamed to `group` in 2.0.0; write `group busy = ...`",
  ),
  (
    "m_region_renamed_effect",
    6,
    "machine points the effects of a 1.x region at the line that it takes",
    """machine bad:
  initial A
  final B
  effects Fx
  group busy = {A}
  region busy.entry / {Fx}
  A -- Go --> B
  triggers A, Go
""",
    "`region` was renamed to `group` in 2.0.0; write `busy.entry / ...`",
  ),
  (
    "u_region_renamed_effect",
    11,
    "build points the effects of a 1.x region at the line that it takes",
    """type
  S = enum A, B
  T = enum Go
  G = enum Ok
  E = enum Fx
notation(S, T, G, E)
type M = FsmMachine[S, T, G, E]

let m = M.build(initial = A, final = {B}):
  group busy = {A}
  region busy.exit / {Fx}
  A -- Go --> B
discard m
""",
    "`region` was renamed to `group` in 2.0.0; write `busy.exit / ...`",
  ),
  (
    "u_region_renamed",
    10,
    "build points a 1.x region at its new name",
    """type
  S = enum A, B
  T = enum Go
  G = enum Ok
  E = enum Fx
notation(S, T, G, E)
type M = FsmMachine[S, T, G, E]

let m = M.build(initial = A, final = {B}):
  region busy = {A}
  A -- Go --> B
discard m
""",
    "`region` was renamed to `group` in 2.0.0; write `group busy = ...`",
  ),
  (
    "u_region_renamed_text",
    10,
    "addText points the text of a 1.x machine at the new name",
    """type
  S = enum A, B
  T = enum Go
  G = enum Ok
  E = enum Fx
notation(S, T, G, E)
type M = FsmMachine[S, T, G, E]

var m = M.init(initial = A, final = {B})
m.addText("region busy = {A}")
""",
    "`region` was renamed to `group` in 2.0.0; write `group busy = ...`",
  ),
  (
    "u_region_renamed_text_effect",
    10,
    "addText points the effects of a 1.x region at the new name",
    """type
  S = enum A, B
  T = enum Go
  G = enum Ok
  E = enum Fx
notation(S, T, G, E)
type M = FsmMachine[S, T, G, E]

var m = M.init(initial = A, final = {B})
m.addText("region busy.entry / {Fx}")
""",
    "`region` was renamed to `group` in 2.0.0; write `group busy.entry / ...`",
  ),
  (
    "m_not_guard",
    4,
    "machine refuses `not` before a guard",
    """machine bad:
  initial A
  final B
  A -- Go[not Ready] --> B
  triggers A, Go
""",
    "`not` does not negate a guard; write `!Ready`",
  ),
  (
    "u_not_guard",
    10,
    "build refuses `not` before a guard",
    """type
  S = enum A, B
  T = enum Go
  G = enum Ok
  E = enum Fx
notation(S, T, G, E)
type M = FsmMachine[S, T, G, E]

let m = M.build(initial = A, final = {B}):
  A -- Go[not Ok]
  A -- Go --> B
discard m
""",
    "`not` does not negate a guard; write `!Ok`",
  ),
  (
    "m_group_effect_in_group_line",
    5,
    "machine tells how to write the effects of a group",
    """machine bad:
  initial A
  final B
  effects Fx
  group busy.entry / {Fx}
  A -- Go --> B
  triggers A, Go
""",
    "its effects are `name.entry / {Effect}`",
  ),
  (
    "u_group_effect_in_group_line",
    10,
    "build tells how to write the effects of a group",
    """type
  S = enum A, B
  T = enum Go
  G = enum Ok
  E = enum Fx
notation(S, T, G, E)
type M = FsmMachine[S, T, G, E]

let m = M.build(initial = A, final = {B}):
  group busy.entry / {Fx}
  A -- Go --> B
discard m
""",
    "its effects are `name.entry / {Effect}`",
  ),
  (
    "u_group_call_mark",
    11,
    "build has one form for the effects of a group",
    """type
  S = enum A, B
  T = enum Go
  G = enum Ok
  E = enum Fx
notation(S, T, G, E)
type M = FsmMachine[S, T, G, E]

let m = M.build(initial = A, final = {B}):
  group busy = {A}
  entry(busy) / {Fx}
  A -- Go --> B
discard m
""",
    "write the entry effects of a group as `busy.entry / {Effects}`",
  ),
  (
    "u_group_collides_state",
    10,
    "build refuses a group with the name of a state",
    """type
  S = enum A, B
  T = enum Go
  G = enum Ok
  E = enum Fx
notation(S, T, G, E)
type M = FsmMachine[S, T, G, E]

let m = M.build(initial = A, final = {B}):
  group B = {A}
  A -- Go --> B
discard m
""",
    "group `B` collides with state `B`",
  ),
  (
    "u_final_line",
    10,
    "build refuses a `final` line in the block",
    """type
  S = enum A, B
  T = enum Go
  G = enum Ok
  E = enum Fx
notation(S, T, G, E)
type M = FsmMachine[S, T, G, E]

let m = M.build(initial = A, final = {B}):
  final {B}
  A -- Go --> B
discard m
""",
    "`final` belongs in the `build(final = ...)` header",
  ),
  (
    "u_ambient_line",
    10,
    "build refuses a machine-wide `ambient` line in the block",
    """type
  S = enum A, B
  T = enum Go
  G = enum Ok
  E = enum Fx
notation(S, T, G, E)
type M = FsmMachine[S, T, G, E]

let m = M.build(initial = A, final = {B}):
  ambient {Go}
  A -- Go --> B
discard m
""",
    "`ambient` belongs in the `build(ambient = ...)` header",
  ),
  (
    "u_initial_line",
    10,
    "build refuses an `initial` line with no effects",
    """type
  S = enum A, B
  T = enum Go
  G = enum Ok
  E = enum Fx
notation(S, T, G, E)
type M = FsmMachine[S, T, G, E]

let m = M.build(initial = A, final = {B}):
  initial A
  A -- Go --> B
discard m
""",
    "`initial` belongs in the `build(initial = ...)` header",
  ),
  (
    "u_free_operators",
    11,
    "no operator of the library takes the enums of other code",
    """type
  S = enum A, B
  T = enum Go
  G = enum Ok
  E = enum Fx
  Free = enum One
notation(S, T, G, E)



discard One / Fx
""",
    "type mismatch",
  ),
  (
    "m_unchecked_fixed",
    1,
    "`unchecked` needs a builder",
    """machine unchecked bad:
  initial A
  final B
  A -- Go --> B
  triggers A, Go
""",
    "`unchecked` is only for a builder `machine unchecked bad(params...):`",
  ),
  (
    "m_wrong_word_order",
    1,
    "the words before a machine name have one order",
    """machine unchecked private bad(flag: bool):
  initial A
  final B
  A -- Go --> B
  triggers A, Go
""",
    "expected `machine name:` or `machine name(params...):`",
  ),
  (
    "u_addtext_empty_guard_points_at_call",
    8,
    "addText empty guard error reports at addText call site in user file",
    """type
  S = enum A, B
  T = enum Go
notation(S, T, FsmNoGuard, FsmNoEffect)
type M = FsmMachine[S, T, FsmNoGuard, FsmNoEffect]

var m = M.init(initial = A, final = {B})
m.addText("A -- Go[] --> B")
""",
    "empty guard list `[]` is not allowed",
  ),
  (
    "c_missing_lifecycle_effect_unrelated_in_scope",
    -1,
    "start fails at compile time when only unrelated runEffect overloads exist",
    # Regression: execLifecycleEffect previously fell back to a runtime `raiseAssert`
    # whenever ANY `runEffect` symbol was declared in scope (even for an unrelated
    # context/effect pair), deferring a forgotten hook binding from compile time to runtime.
    """type
  S = enum A, B
  T = enum Go
  E = enum Boot
  OtherCtx = ref object
  OtherEff = enum Ping
notation(S, T, FsmNoGuard, E)
type M = FsmMachine[S, T, FsmNoGuard, E]
let m = M.build(initial = A / {Boot}, final = {B}):
  A -- Go --> B

proc runEffect(c: OtherCtx, e: OtherEff) = discard

type C = ref object
let c = C()
var st = A
m.start(c, st)
""",
    "missing `runEffect(ctx, effect)` hook for start/state/group effects",
  ),
  (
    "c_lifecycle_effect_raises_surfaces_real_error",
    -1,
    "start with raising 2-arg runEffect reports raises error instead of missing hook",
    # Regression: when a matching 2-arg `runEffect(ctx, effect)` exists but fails
    # `compiles(...)` (e.g. raises an unlisted exception), refuseMissingLifecycleEffect
    # must emit the real call so Nim surfaces the actual raises error rather than a
    # misleading "missing runEffect" diagnostic.
    """type
  S = enum A, B
  T = enum Go
  E = enum Boot
notation(S, T, FsmNoGuard, E)
type M = FsmMachine[S, T, FsmNoGuard, E]
let m = M.build(initial = A / {Boot}, final = {B}):
  A -- Go --> B

type C = ref object
proc runEffect(c: C, e: E) =
  raise newException(ValueError, "boom")

let c = C()
var st = A
m.start(c, st)
""",
    "can raise an unlisted exception",
  ),
  (
    "c_lifecycle_var_effect_raises_surfaces_real_error",
    -1,
    "start with a raising 2-arg runEffect on a var context reports the raises error",
    # The same for a hook that takes `var`: the check must try both forms of the
    # context, or this hook looks like a missing one and fails at run time.
    """type
  S = enum A, B
  T = enum Go
  E = enum Boot
notation(S, T, FsmNoGuard, E)
type M = FsmMachine[S, T, FsmNoGuard, E]
let m = M.build(initial = A / {Boot}, final = {B}):
  A -- Go --> B

type C = object
  n: int
proc runEffect(c: var C, e: E) =
  inc c.n
  raise newException(ValueError, "boom")

var c = C()
var st = A
m.start(c, st)
""",
    "can raise an unlisted exception",
  ),
  (
    "i_lifecycle_elif_expr_reads_event",
    16,
    "implement catches event read inside nnkElifExpr in lifecycle effect",
    # Regression: usesIdent in fefsm/private/identuse.nim previously handled nnkElifBranch
    # (statement `if`) but not nnkElifExpr (expression `if`), missing event references
    # inside expression-position `elif` conditions in lifecycle effects.
    """machine m:
  initial A / {Boot}
  final B
  effects Boot
  A -- Go --> B
  triggers A, Go

type
  Ev = object
    trigger: MTrigger
    id: int
  C = ref object
    n: int

implement m(c: C, ev: Ev):
  effect Boot:
    c.n = (if false: 1 elif ev.id > 0: 2 else: 3)
""",
    "effect `Boot` reads the event",
  ),
  (
    "i_lifecycle_block_expr_shadows_event",
    0,
    "implement allows nnkBlockExpr shadowing event name in lifecycle effect",
    # Regression: usesIdent previously handled nnkBlockStmt label shadowing but not
    # nnkBlockExpr (`x = block ev: ...`), falsely flagging the block label as a read
    # of the outer event parameter in lifecycle effects.
    """machine m:
  initial A / {Boot}
  final B
  effects Boot
  A -- Go --> B
  triggers A, Go

type
  Ev = object
    trigger: MTrigger
    id: int
  C = ref object
    n: int

implement m(c: C, ev: Ev):
  effect Boot:
    c.n = block ev:
      break ev
      1
    c.n = (block ev: 42)

let c = C()
var st = MState.A
m.start(c, st)
doAssert c.n == 42
""",
    "",
  ),
  (
    "m_param_ambient_local_ref",
    4,
    "parameterized machine rejects parameter reference in machine-wide ambient list",
    # Regression: when a machine parameter shared a name with the first trigger in a
    # top-level machine-wide `ambient Cancel, Reset` list, isAmbientStateTarget treated
    # the parameter as a per-state target instead of hitting checkNoLocalRef.
    """machine bad(Cancel: bool):
  initial A
  final B
  ambient Cancel, Reset
  A -- Go --> B
  triggers A, Go
""",
    "`Cancel` is a local variable or parameter and cannot be used in `ambient`",
  ),
  (
    "m_verify_final_ambient",
    1,
    "machine with a per-state ambient on a final state fails verification",
    # Regression: `ambient Done, {Cancel}` on a final state was stored and then
    # ignored, because a final state accepts no event.
    """machine bad:
  initial Idle
  final Done
  Idle -- Go --> Done
  triggers Idle, Go
  ambient Done, {Cancel}
""",
    "final triggers: final state Done declares triggers {Cancel}",
  ),
  (
    "m_final_ambient_empty_ok",
    0,
    "an empty per-state ambient on a final state and a machine-wide ambient pass",
    """machine fine:
  initial Idle
  final Done
  ambient Cancel
  Idle -- Go --> Done
  Idle -- Cancel --> Done
  triggers Idle, Go
  ambient Done, {}

doAssert fine.verify().len == 0
doAssert fine.ambientOf(FineState.Done) == {}
doAssert fine.ambientOf(FineState.Idle) == {FineTrigger.Cancel}
""",
    "",
  ),
  (
    "m_toplevel_proc",
    2,
    "machine inside a proc fails at the machine name",
    """proc make() =
  machine nested:
    initial A
    final B
    A -- Go --> B
    triggers A, Go
""",
    "`machine` declares exported symbols, so it works only at the top level of a module",
  ),
  (
    "m_toplevel_block",
    2,
    "machine inside a block fails at the machine name",
    """block:
  machine nested:
    initial A
    final B
    A -- Go --> B
    triggers A, Go
""",
    "`machine` declares exported symbols, so it works only at the top level of a module",
  ),
  (
    "m_toplevel_param_proc",
    2,
    "parameterized machine inside a proc fails at the machine name",
    """proc make() =
  machine nested(extra: bool):
    initial A
    final B
    A -- Go --> B
    if extra:
      A -- Go --> B
    triggers A, Go
""",
    "`machine` declares exported symbols, so it works only at the top level of a module",
  ),
  (
    "i_toplevel_proc",
    13,
    "implement inside a proc fails at the implement line",
    """machine m:
  initial A
  final B
  effects Beep
  A -- Go / {Beep} --> B
  triggers A, Go

type C = ref object
  n: int

proc attach() =
  var unused = 0
  implement m(c: C):
    effect Beep = inc c.n
""",
    "`implement` declares exported symbols, so it works only at the top level of a module",
  ),
  (
    "d_toplevel_block",
    12,
    "drive inside a block fails at the drive line",
    """machine m:
  initial A
  final B
  effects Beep
  A -- Go / {Beep} --> B
  triggers A, Go

type C = ref object
  n: int

block:
  drive m(c: C):
    effect Beep = inc c.n
""",
    "`drive` declares exported symbols, so it works only at the top level of a module",
  ),
  (
    "m_toplevel_when_ok",
    0,
    "machine and implement inside a top-level when and a nested when pass",
    """when true:
  machine first:
    initial A
    final B
    effects Beep
    A -- Go / {Beep} --> B
    triggers A, Go

  type C = ref object
    n: int

  when not defined(fefsmNeverDefined):
    implement first(c: C):
      effect Beep = inc c.n

    machine second(extra: bool):
      initial A
      final B
      A -- Go --> B
      if extra:
        A -- Skip --> B
      triggers A, {Go, Skip}

let c = C()
var st: FirstState
first.start(c, st)
discard first.step(c, st, FirstTrigger.Go)
doAssert st == FirstState.B and c.n == 1
doAssert second(true).verify().len == 0
""",
    "",
  ),
  (
    "d_toplevel_when_ok",
    0,
    "drive inside a top-level when passes",
    """machine m:
  initial A
  final B
  effects Beep
  A -- Go / {Beep} --> B
  triggers A, Go

type C = ref object
  n: int

when true:
  drive m(c: C):
    effect Beep = inc c.n

let c = C()
let d = newM(c)
d.start(Go)
doAssert d.isFinal and c.n == 1
""",
    "",
  ),
  (
    "d_callback_local_reuses_ctx",
    0,
    "a local in a drive callback or at expression can reuse the context name (L8B-02)",
    """machine m:
  initial A
  final B
  effects Ring
  A -- Go / {Ring} --> B
  triggers A, Go

type C = ref object
  log: seq[string]

proc note(c: C, text: string) = c.log.add(text)

drive m(c: C):
  effect Ring:
    c.note("effect")
    let c = "local"
    doAssert c == "local"
  at A, (let c = Moment.high; c), Go
  onStep fired:
    c.note("step")
    let c = $fired
    doAssert c == "A -- Go / {Ring} --> B"

let ctx = C()
let d = newM(ctx)
d.start(Go)
doAssert d.isFinal and ctx.log == @["effect", "step"]
""",
    "",
  ),
  (
    "d_timer_caller_dollar",
    15,
    "a drive error names declared state and trigger rather than caller `$` (L10B-02)",
    """machine m:
  initial A
  final Done
  A -- Go --> B
  B -- Finish --> Done
  triggers A, Go
  triggers B, Finish

func `$`(state: MState): string {.used.} = "state number " & $ord(state)
func `$`(trigger: MTrigger): string {.used.} = "trigger number " & $ord(trigger)

type C = ref object

drive m(c: C):
  after B, 10.milliseconds, Go
""",
    "timer emits `Go`, which state `B` does not accept",
  ),
  (
    "d_impure_caller_dollar",
    0,
    "drive compiles when caller `$` for state, trigger, or effect has side effects (L10B-02)",
    """machine m:
  initial A
  final B
  effects Note
  A -- Go / {Note} --> B
  triggers A, Go

type
  Ev = object
    trigger: MTrigger
    id: int
  C = ref object
    seen: int

var calls = 0
proc `$`(state: MState): string {.used.} =
  inc calls
  system.`$`(state)
proc `$`(trigger: MTrigger): string {.used.} =
  inc calls
  system.`$`(trigger)
proc `$`(effect: MEffect): string {.used.} =
  inc calls
  system.`$`(effect)

drive m(c: C, ev: Ev):
  effect Note:
    c.seen = ev.id
  activity A:
    return Ev(trigger: Go, id: 7)
  after A, 1.hours, Ev(trigger: Go, id: 1)

let c = C()
let d = newM(c)
d.start()
waitFor d.waitFinal().wait(2.seconds)
doAssert c.seen == 7 and calls == 0
waitFor d.close()
""",
    "",
  ),
  (
    "d_after_locals_keep_scope",
    0,
    "locals in drive timer expressions do not leak into later clauses (L10B-03)",
    """machine m:
  initial A
  final Done
  A -- Go --> B
  B -- Go --> Done
  triggers A, Go
  triggers B, Go

type C = ref object
  inner: C
  delay: Duration

drive m(c: C):
  after (let c = c.inner; {A}), (let c = c.inner; c.delay), (let c = c.inner; Go)
  after B, c.delay, Go
  after B, (let d = c.delay; d), Go
  after B, (let d = c.delay; d + d), Go

let wired = newM(C(inner: C(delay: ZeroDuration), delay: 1.hours))
wired.start()
waitFor sleepAsync(20.milliseconds)
doAssert wired.state == MState.B and wired.snapshot.armedTimers == 3
waitFor wired.close()
""",
    "",
  ),
  (
    "c_guard_caller_dollar",
    0,
    "a guarded step compiles and names declared guards when the caller defines `$` for them (L11A-01)",
    """import std/strutils

machine gate:
  initial Idle
  final Done
  exclusive Ready, Fast
  Idle -- Go[!Ready]
  Idle -- Go[!Fast] --> Done
  triggers Idle, Go

# `%` can raise `ValueError`, while `resolve` is `{.raises: [].}`.
proc `$`(guard: GateGuard): string {.used.} = "guard $1" % [$ord(guard)]

type Facts = object
  holding: set[GateGuard]

proc holds(facts: Facts, guard: GateGuard): bool = guard in facts.holding

var state = gate.initial
var message = ""
try:
  discard gate.step(Facts(holding: {Ready, Fast}), state, Go)
except AssertionDefect as problem:
  message = problem.msg
doAssert message ==
  "guard constraint violated in state Idle on trigger Go: evaluated guards " &
  "{Ready, Fast} with holding facts {Ready, Fast}"
""",
    "",
  ),
  (
    "i_fmt_computed_pattern",
    0,
    "an effect receives the event for computed fmt patterns, named delimiters, and local const patterns (L13B-02)",
    """import std/[strformat, strutils]

machine m:
  initial A
  final B
  effects Dedented, Stripped, Named, Reordered, Constant
  A -- Go / {Dedented, Stripped, Named, Reordered, Constant} --> B
  triggers A, Go

type
  Ev = object
    trigger: MTrigger
    id: int
  C = ref object
    log: seq[string]

implement m(c: C, ev: Ev):
  effect Dedented = c.log.add("  id={ev.id}".dedent(2).fmt)
  effect Stripped = c.log.add("  id={ev.id}".strip.fmt)
  effect Named = c.log.add(fmt("id=<ev.id>", openChar = '<', closeChar = '>'))
  effect Reordered = c.log.add(fmt(openChar = '<', closeChar = '>', pattern = "id=<ev.id>"))
  effect Constant:
    const line = "id={ev.id}"
    c.log.add(line.fmt)

let c = C()
var st = MState.A
discard m.step(c, st, Ev(trigger: MTrigger.Go, id: 7))
doAssert c.log == @["id=7", "id=7", "id=7", "id=7", "id=7"]
""",
    "",
  ),
  (
    "i_lifecycle_scope_shadows_event",
    0,
    "a local of a pragma block or a `case` selector shadows the implicit event (L16B-01)",
    """machine m:
  initial A / {Boot, Count}
  final B
  effects Boot, Count
  A -- Go --> B
  triggers A, Go

type C = ref object
  log: seq[string]

implement m(c: C):
  effect Boot:
    {.cast(gcsafe).}:
      let event = "boot"
    c.log.add(event)
  effect Count:
    case (let event = c.log.len; event)
    of 0: c.log.add("none")
    else: c.log.add("after " & $event)

let c = C()
var st = MState.A
m.start(c, st)
doAssert c.log == @["boot", "after 1"]
""",
    "",
  ),
  (
    "i_lifecycle_case_selector_reads_event",
    11,
    "a `case` selector reading the event still triggers lifecycle refusal (L16B-01)",
    """machine m:
  initial A / {Boot}
  final B
  effects Boot
  A -- Go --> B
  triggers A, Go

type C = ref object

implement m(c: C):
  effect Boot:
    case (let event = ord(event); event)
    of 0: discard
    else: discard
""",
    "effect `Boot` reads the event",
  ),
  (
    "i_fmt_backslash",
    0,
    "fmt patterns with raw backslash strings, doubled quotes, and escaped colons/braces parse like std/strformat (L17B-01)",
    """import std/[strformat, strutils]

machine m:
  initial A / {Boot}
  final B
  effects Boot, Slashed, Quoted, Chosen, Braced
  A -- Go / {Slashed, Quoted, Chosen, Braced} --> B
  triggers A, Go

type
  Ev = object
    trigger: MTrigger
    path: string
  C = ref object
    loud: bool
    log: seq[string]

implement m(c: C, ev: Ev):
  effect Boot = c.log.add(fmt"{if c.loud\: (let ev = 1; ev) else\: 2}")
  effect Slashed = c.log.add(fmt("{ev.path.replace(r\"\\\", \"/\")}"))
  effect Quoted = c.log.add(fmt("{ev.path.replace(r\"a\"\"\\\", \"/\")}"))
  effect Chosen = c.log.add(fmt"{if c.loud\: ev.path else\: c.log[0]}")
  effect Braced = c.log.add(fmt"{$(\{ev.path: 1\})}")

let c = C(loud: true)
var st = MState.A
m.start(c, st)
discard m.step(c, st, Ev(trigger: MTrigger.Go, path: "a\"\\b"))
doAssert c.log == @["1", "a\"/b", "/b", "a\"\\b", "[(\"a\\\"\\\\b\", 1)]"]
""",
    "",
  ),
  (
    "i_lifecycle_calls_event_routine",
    0,
    "a lifecycle effect can call a routine or bind a generic param with the name of the event (L18B-01)",
    """machine m:
  initial A / {Boot}
  final B
  effects Boot, Note
  A -- Go / {Note} --> B
  triggers A, Go

type C = ref object
  log: seq[string]

proc event(c: C, name: string) = c.log.add(name)

implement m(c: C):
  effect Boot:
    proc keep[event](x: event): event = x
    event(c, keep("boot"))
    event c, "ready"
  effect Note = c.log.add($event)

let c = C()
var st = MState.A
m.start(c, st)
discard m.step(c, st, MTrigger.Go)
doAssert c.log == @["boot", "ready", "Go"]
""",
    "",
  ),
  (
    "i_unnamed_head_parameters",
    0,
    "`_` in the head of implement and fefsmEffect context name compile and run cleanly (L18B-02)",
    """machine m:
  initial A
  final B
  guards Ready
  effects Note
  A -- Go[Ready] / {Note} --> B
  A -- Go[!Ready] --> A
  triggers A, Go

type
  Ev = object
    trigger: MTrigger
    id: int
  C = ref object
    ready: bool
    notes: int
  Quiet = ref object
  Dual = ref object
  Clash = ref object
    notes: int

implement m(c: C, _: Ev):
  guard Ready = c.ready
  effect Note = inc c.notes

implement m(_: Quiet, ev: Ev):
  guard Ready = ev.id > 0
  effect Note: discard

implement m(_: Dual, _: Ev):
  guard Ready = true
  effect Note: discard

implement m(fefsmEffect: Clash, _: Ev):
  guard Ready = true
  effect Note = inc fefsmEffect.notes

let c = C(ready: true)
var st = MState.A
discard m.step(c, st, Ev(trigger: MTrigger.Go, id: 1))
doAssert st == MState.B and c.notes == 1
let quiet = Quiet()
st = MState.A
discard m.step(quiet, st, Ev(trigger: MTrigger.Go, id: 0))
doAssert st == MState.A
let dual = Dual()
st = MState.A
discard m.step(dual, st, Ev(trigger: MTrigger.Go, id: 0))
doAssert st == MState.B
let clash = Clash()
st = MState.A
discard m.step(clash, st, Ev(trigger: MTrigger.Go, id: 0))
doAssert st == MState.B and clash.notes == 1
""",
    "",
  ),
  (
    "d_unnamed_context",
    0,
    "`_` in the head of drive stands for a context that no clause reads (L18B-02)",
    """machine m:
  initial A
  final B
  effects Ping
  A -- Go / {Ping} --> B
  triggers A, Go

type C = ref object

drive m(_: C):
  effect Ping: discard

let d = newM(C())
d.start(Go)
doAssert d.isFinal
""",
    "",
  ),
  (
    "i_const_text_is_no_pattern",
    0,
    "the text of a local constant reads the event only when `fmt` takes the constant (L19B-01)",
    """import std/[strformat, strutils]

machine m:
  initial A / {Boot}
  final B
  effects Boot, Show, Custom
  A -- Go / {Show, Custom} --> B
  triggers A, Go

type
  C = ref object
    log: seq[string]
  D = ref object
    log: seq[string]

implement m(c: C):
  effect Boot:
    const topic = "jobs/{event}"
    c.log.add(topic.replace("{event}", "boot"))
  effect Show:
    {.cast(gcsafe).}:
      const part = "got {ord(event)}"
    const line = part & "!"
    c.log.add(line.fmt)
  effect Custom:
    const angle = "got <ord(event)>"
    c.log.add(angle.fmt('<', '>'))

implement MMachine(d: D):
  effect Boot:
    const topic = "jobs/{event}"
    d.log.add(topic.replace("{event}", "boot"))
  effect Show: discard
  effect Custom: discard

let c = C()
var st = MState.A
m.start(c, st)
discard m.step(c, st, MTrigger.Go)
doAssert c.log == @["jobs/boot", "got 0!", "got 0"]
let d = D()
m.start(d, st)
doAssert d.log == @["jobs/boot"]
""",
    "",
  ),
  (
    "i_assigned_field_is_no_read",
    0,
    "a field that a `with` block assigns is no read of the event (L19B-02)",
    """import std/with

machine m:
  initial A / {Boot}
  final B
  effects Boot, Note
  A -- Go / {Note} --> B
  triggers A, Go

type
  Entry = object
    event: string
    rank: int
  C = ref object
    last: Entry

implement m(c: C):
  effect Boot:
    with c.last:
      event = "boot"
      rank = 1
  effect Note:
    with c.last:
      event = $event
      rank = 2

let c = C()
var st = MState.A
m.start(c, st)
doAssert c.last == Entry(event: "boot", rank: 1)
discard m.step(c, st, MTrigger.Go)
doAssert c.last == Entry(event: "Go", rank: 2)
""",
    "",
  ),
  (
    "i_lifecycle_local_in_right_operand",
    0,
    "a local of a left operand hides the implicit event in the right one (L26B-01)",
    """machine m:
  initial A / {Boot}
  final B
  effects Boot
  A -- Go --> B
  triggers A, Go

type C = ref object
  log: seq[int]

implement m(c: C):
  effect Boot:
    if (let event = c.log.len; event >= 0) and event < 9:
      c.log.add(event)

let c = C()
var st = MState.A
m.start(c, st)
doAssert c.log == @[0]
""",
    "",
  ),
  (
    "i_lifecycle_local_in_for_header",
    0,
    "a local of a `for` header hides the implicit event in the body (L26B-01)",
    """machine m:
  initial A / {Boot}
  final B
  effects Boot
  A -- Go --> B
  triggers A, Go

type C = ref object
  log: seq[int]

implement m(c: C):
  effect Boot:
    for item in (let event = @[7]; event):
      c.log.add(item + event.len)

let c = C()
var st = MState.A
m.start(c, st)
doAssert c.log == @[8]
""",
    "",
  ),
  (
    "i_lifecycle_local_of_statement",
    0,
    "a local of a `(;)` statement hides the implicit event in the next lines (L27B-01)",
    """machine m:
  initial A / {Boot}
  final B
  effects Boot
  A -- Go --> B
  triggers A, Go

type C = ref object
  log: seq[int]

implement m(c: C):
  effect Boot:
    let
      size = (let event = c.log.len; event + 1)
      after = event + 2
    c.log.add(size)
    c.log.add(after)
    c.log.add(event)

let c = C()
var st = MState.A
m.start(c, st)
doAssert c.log == @[1, 2, 0]
""",
    "",
  ),
  (
    "m_single_line_ambient_error",
    6,
    "single-line `if flag: ambient Extra` reports directive error cleanly without macro crash (L33B1-01)",
    """machine m(flag: bool):
  initial A
  states B
  triggers A, Go
  triggers B, Back
  if flag: ambient Extra
  A -- Go --> B
  B -- Back --> A
""",
    "machine-wide `ambient` must be declared at the top level",
  ),
  (
    "i_identuse_pass33_valid",
    0,
    "identuse handles const tuples, variant/inherit/generic types, method dedent.fmt, and const fmt delims (L33B2-02,04,05,09)",
    """import std/[strformat, strutils]

machine m:
  initial A / {Boot}
  final B
  effects Boot, Run
  A -- Go / {Run} --> B
  triggers A, Go

type
  Ev = object of RootObj
    trigger: MTrigger
    id: int
  C = ref object
    outStr: string
    total: int

implement m(c: C, ev: Ev):
  effect Boot:
    const
      (ev, b) = (1, 2)
      s = ev + b
    proc h1(ev: int, other: typeof(ev)): int = ev + other
    proc h2(ev: int, p = ev): int = ev + p
    type
      Rec = object
        next: ref Rec
      Box[ev] = object
        v: ev
    c.outStr =
      "  literal {ev}: <c.total>\n".dedent(2).fmt('<', '>') &
      "  literal {ev}: <c.total>\n".strip.fmt('<', '>')
    c.total = s + h1(1, 2) + h2(1) + sizeof(Rec) + sizeof(Box[int])
  effect Run:
    const msg = "  id={ev.id}\n".dedent(2)
    when true:
      const msg2 = "id={ev.id}"
    else:
      const msg2 = "ok"
    const (a, b) = (sizeof(ev), 1)
    const oc = '<'
    const cc = '>'
    type
      Sub = object of typeof(ev)
      Var = object
        case ok: bool
        of true:
          x: typeof(ev)
        of false:
          discard
      Cond = object
        when true:
          y: typeof(ev)
      Gen[T: typeof(ev)] = object
        z: T
    c.outStr = fmt(msg) & fmt(msg2) & fmt("<ev.id>", oc, cc)
    c.total = a + b + sizeof(Sub) + sizeof(Var) + sizeof(Cond) + sizeof(Gen[Ev])

let c = C()
var st = MState.A
m.start(c, st)
discard m.step(c, st, Ev(trigger: MTrigger.Go, id: 7))
doAssert st == MState.B and "id=7" in c.outStr
""",
    "",
  ),
  (
    "c_template_untyped_wrong_event",
    16,
    "template 3-arg hook with untyped 2nd param is refused on wrong event instead of falling back (L33B2-06)",
    """machine m:
  initial A
  final B
  effects Ping
  A -- Go / {Ping} --> B
  triggers A, Go

type
  Ev1 = object
    trigger: MTrigger
  Ev2 = object
    trigger: MTrigger
  C = object

proc runEffect(c: C, e: MEffect) = discard
template runEffect(c: C, e: untyped, ev: Ev2) = discard

let c = C()
var st = MState.A
discard m.step(c, st, Ev1(trigger: MTrigger.Go))
""",
    "expects event type `Ev2`, got `Ev1`",
  ),
  (
    "c_generic_var_unhandled_immutable_ctx",
    10,
    "generic 3-arg unhandled with var C fails on immutable ctx instead of silently skipping (L33B2-07)",
    """machine m:
  initial A
  final B
  A -- Go --> B
  triggers A, Go

type C = object
  n: int

proc unhandled[X, Ev](c: var X, s: MState, ev: Ev) =
  inc c.n

let c = C()
var st = MState.A
discard m.step(c, st, MTrigger.Go)
""",
    "does not compile for event type",
  ),
  (
    "c_unrelated_generic_box_does_not_mask_missing_lifecycle",
    13,
    "unrelated generic Box[T] 3-arg runEffect does not mask missing runEffect(MyCtx, effect) (L33B2-08)",
    """machine m:
  initial A / {Boot}
  final B
  effects Boot
  A -- Go --> B
  triggers A, Go

type
  Box[T] = object
    v: T
  MyCtx = object

proc runEffect[T, Ev](c: Box[T], e: MEffect, ev: Ev) = discard

var c = MyCtx()
var st = MState.A
m.start(c, st)
""",
    "missing `runEffect(ctx, effect)` hook",
  ),
  (
    "d_ctx_named_fefsmState",
    0,
    "drive context named `fefsmState` still sees live context box in 0-arg onPause (L33B2-10)",
    """import fefsm/fsm_driver

machine m:
  initial A
  final B
  effects Bump
  A -- Go / {Bump} --> Mid
  Mid -- Finish --> B
  triggers A, Go
  triggers Mid, Finish

type BoxCtx = object
  val: int

proc runEffect(c: var BoxCtx, e: MEffect) {.gcsafe, raises: [].} =
  inc c.val

var sawVal = 0
drive m(fefsmState: BoxCtx):
  hooks external
  onPause:
    sawVal = fefsmState.val

let d = newM(BoxCtx())
d.start(MTrigger.Go)
waitFor d.pause()
doAssert sawVal == 1
waitFor d.close()
""",
    "",
  ),
  (
    "i_lifecycle_type_named_event",
    0,
    "type section declaring `type event = object` shadows implicit `event` in lifecycle effect (L33B2-04)",
    """machine m:
  initial A / {Boot}
  final B
  effects Boot
  A -- Go --> B
  triggers A, Go

type C = ref object
  size: int

implement m(c: C):
  effect Boot:
    type
      event = object
        next: ref event
    c.size = sizeof(event)

let c = C()
var st = MState.A
m.start(c, st)
doAssert c.size > 0
""",
    "",
  ),
  (
    "c_template_untyped_ev_start",
    0,
    "start accepts 3-arg template runEffect with omitted untyped event parameter (L34B2-06)",
    """type
  S = enum A, B
  T = enum Go
  E = enum Log
  MyEv = object
    trigger: T
    msg: string
  C = ref object
    last: string

const m = build(FsmMachine[S, T, FsmNoGuard, E], initial = A):
  A -- Go / {Log} --> B

template runEffect(ctx: C, eff: E, ev) =
  ctx.last = ev.msg

var s: S
let ctx = C()
start(m, ctx, s)
doAssert s == A
""",
    "",
  ),
  (
    "c_template_untyped_ev_fallback",
    12,
    "broken 3-arg template runEffect with omitted untyped event param is refused instead of falling back to 2-arg (L34B2-06)",
    """type
  S = enum A, B
  T = enum Go
  E = enum Log
  C = ref object
    last: string

const m = build(FsmMachine[S, T, FsmNoGuard, E], initial = A):
  A -- Go / {Log} --> B

proc runEffect(ctx: C, eff: E) = discard
template runEffect(ctx: C, eff: E, ev) =
  ctx.last = ev.msg

var s = A
let ctx = C()
discard step(m, ctx, s, Go)
""",
    "takes this context and argument, but it does not compile for event type `T`",
  ),
  (
    "c_opt_4th_param_start",
    0,
    "start accepts 3-arg runEffect with defaulted 4th param when machine has no lifecycle effects (L36B2-01)",
    """type
  S = enum A, B
  T = enum Go
  E = enum Log
  C = object
    count: int
  Ev = object
    trigger: T
    msg: string

const m = build(FsmMachine[S, T, FsmNoGuard, E], initial = A):
  A -- Go / {Log} --> B

proc runEffect(ctx: var C, e: E, ev: Ev, tag = "info") {.raises: [].} =
  inc ctx.count

var ctx: C
var s: S
start(m, ctx, s)
discard step(m, ctx, s, Ev(trigger: Go, msg: "hi"))
doAssert s == B and ctx.count == 1
""",
    "",
  ),
  (
    "c_opt_4th_param_fallback",
    16,
    "3-arg runEffect with defaulted 4th param and wrong event refuses silent 2-arg fallback (L36B2-01)",
    """type
  S = enum A, B
  T = enum Go
  E = enum Log
  C = object
    count: int
  EvA = object
    trigger: T
  EvB = object
    trigger: T

const m = build(FsmMachine[S, T, FsmNoGuard, E], initial = A):
  A -- Go / {Log} --> B

proc runEffect(ctx: var C, e: E) {.raises: [].} = discard
proc runEffect(ctx: var C, e: E, ev: EvA, tag = "info") {.raises: [].} =
  inc ctx.count

var ctx: C
var s = A
discard step(m, ctx, s, EvB(trigger: Go))
""",
    "expects event type `EvA`, got `EvB`",
  ),
  (
    "d_same_module_var_vs_val_dup",
    18,
    "same-module implement(var Ctx) + drive(Ctx) refuses silent dead hook shadowing (L36B2-02)",
    """import fefsm/fsm_driver

machine m:
  initial A
  final B
  effects DoIt
  A -- Go / {DoIt} --> B
  triggers A, Go

type C = ref object
  x: int

implement m(ctx: var C):
  effect DoIt:
    ctx.x = 1

drive m(ctx: C):
  effect DoIt:
    ctx.x = 2
""",
    "has its hooks for the context",
  ),
]

when defined(fefsmNoChronos):
  var coreCases: seq[Case]
  for c in cases:
    if not c.file.startsWith("d_") and "fsm_driver" notin c.code and
        "newFsmDriver" notin c.code and "\ndrive " notin c.code and
        not c.code.startsWith("drive "):
      coreCases.add(c)
  checkMessages("machine_errors", "Compile-time diagnostics", prelude, coreCases)
else:
  checkMessages("machine_errors", "Compile-time diagnostics", prelude, cases)
