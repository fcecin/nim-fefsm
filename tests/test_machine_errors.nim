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
    8,
    "M.buildVerified rejects machine with verification defect at compile time",
    """type
  S = enum A, B
  T = enum Go
  G = enum Ok
notation(S, T, G, FsmNoEffect)
type M = FsmMachine[S, T, G, FsmNoEffect]

const bad = M.buildVerified(initial = A, final = {B}):
  A -- Go[Ok] --> B
discard bad
""",
    "unhandled: state A accepts Go",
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
