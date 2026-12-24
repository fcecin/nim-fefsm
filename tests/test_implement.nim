## Tests for `implement` (pure context hooks) and `drive` (chronos driver
## macro), including `ref object` events, machine-type bindings (parameterized
## machines), `hooks external`, and cross-module encapsulation of private fields
## and helpers.

import std/[strformat, sugar, unittest]
import fefsm
when not defined(fefsmNoChronos):
  import std/[os, osproc]
  import fefsm/fsm_driver

machine guardShapes:
  initial A
  final B
  guards GIfRet, GCaseRet, GForRet, GWhileRes, GTryRet, GBlock, GDoc
  A -- Go[GIfRet] --> B
  A -- Go[GCaseRet] --> B
  A -- Go[GForRet] --> B
  A -- Go[GWhileRes] --> B
  A -- Go[GTryRet] --> B
  A -- Go[GBlock] --> B
  A -- Go[GDoc] --> B
  A -- Go --> A
  triggers A, Go

type ShapeCtx = ref object
  n: int
  items: seq[int]

implement guardShapes(c: ShapeCtx):
  guard GIfRet:
    if c.n == 1:
      return true
    else:
      return false
  guard GCaseRet:
    case c.n
    of 2: return true
    else: return false
  guard GForRet:
    for x in c.items:
      if x == 3:
        return true
  guard GWhileRes:
    var i = 0
    while i < c.items.len:
      if c.items[i] == 4:
        result = true
        break
      inc i
  guard GTryRet:
    try:
      return c.n == 5
    finally:
      discard
  guard GBlock:
    block search:
      if c.n == 6:
        result = true
        break search
  guard GDoc:
    c.n == 7
    ## trailing doc comment in guard body

machine counter:
  initial Idle / {Init}
  final Done
  effects Init, Note, EnterRun, ExitRun

  Idle -- Go / {Note} --> Running
  Running -- Ping / {Note}
  Running -- Finish --> Done

  Running.entry / {EnterRun}
  Running.exit / {ExitRun}

  triggers Idle, Go
  triggers Running, {Ping, Finish}

type
  # ref object event — works cleanly because start/state effects don't pass default(Ev)!
  RefEvent = ref object
    trigger: CounterTrigger
    note: string

  CounterCtx = ref object
    state: CounterState
    log: seq[string]

proc helperNamedArg(c: CounterCtx, ev: string) =
  c.log.add("helper:" & ev)

implement counter(c: CounterCtx, ev: RefEvent):
  effect Init:
    # Named argument `ev = ...` and shadowed local `let ev` / `for ev` must NOT
    # be misdetected as reading the outer event parameter!
    c.helperNamedArg(ev = "boot")
    let ev = "shadow"
    c.log.add(ev)
  effect EnterRun:
    for ev in ["loop"]:
      c.log.add(ev)
    let fn = proc(ev: string): string = ev
    c.log.add(fn("enter"))
  effect ExitRun = c.log.add("exit")
  effect Note = c.log.add("note:" & ev.note)
  unhandled = c.log.add("unhandled:" & $state & ":" & ev.note)

# Parameterized machine bound by FsmMachine TYPE (with optional group)!
machine jobFlow(withRetry: bool):
  initial Idle
  final {Done, Failed}
  guards CanRetry
  effects Bump

  if withRetry:
    group active = {Working, Retry}

  Idle -- Go --> Working
  Working -- Ok --> Done
  if withRetry:
    Working -- Fail[CanRetry] / {Bump} --> Retry
    Working -- Timeout --> Failed
    Retry -- Tick --> Working
    Retry -- Timeout --> Failed
  Working -- Fail --> Failed

  triggers Idle, Go
  if withRetry:
    triggers Working, {Ok, Fail, Timeout}
    triggers Retry, {Tick, Timeout}
  else:
    triggers Working, {Ok, Fail}

when not defined(fefsmNoChronos):
  type JobCtx = ref object
    retries: int
    answers: seq[JobFlowTrigger]
    stepLog: seq[string]
    invalidLog: seq[string]
    invalidHit: Future[void].Raising([CancelledError])

  const retryStates = {JobFlowState.Retry}

  drive JobFlowMachine(j: JobCtx):
    guard CanRetry = j.retries < 1
    effect Bump = inc j.retries

    activity Working:
      await sleepAsync(ZeroDuration)
      let ans = j.answers[0]
      j.answers.delete(0)
      return ans

    # State-set alias timer on a parameterized FsmMachine type!
    after retryStates, ZeroDuration, Tick
    onStep ev, fired = j.stepLog.add($ev & "->" & $fired.target)
    onInvalidEvent st, ev:
      j.invalidLog.add($st & ":" & $ev)
      if not j.invalidHit.isNil and not j.invalidHit.finished():
        j.invalidHit.complete()

  # Separate `implement` + `drive` with `hooks external`
  machine mini:
    initial Off
    final Done
    effects Click
    Off -- Push / {Click} --> Done
    triggers Off, Push

  type MiniCtx = ref object
    clicks: int

  proc runEffect(m: MiniCtx, e: MiniEffect) {.gcsafe, raises: [].} =
    case e
    of Click: inc m.clicks

  drive mini(m: MiniCtx):
    hooks external
    activity Off:
      await sleepAsync(ZeroDuration)
      return Push

machine valGate:
  initial Locked / {Boot}
  final Done
  guards Ready
  effects Boot, Opened

  Locked -- Try[Ready] / {Opened} --> Done
  Locked -- Try[!Ready] --> Locked
  triggers Locked, Try

type
  ValGateCtx = object
    state: ValGateState
    ready: bool
    log: seq[string]
    unhandledCount: int

  GenericBox[T] = ref object
    state: ValGateState
    value: T
    log: seq[string]

implement valGate(v: var ValGateCtx):
  guard Ready = v.ready
  effect Boot = v.log.add("boot")
  effect Opened = v.log.add("opened")
  unhandled = inc v.unhandledCount

implement valGate(b: GenericBox[int]):
  guard Ready = b.value > 0
  effect Boot = b.log.add("boot:" & $b.value)
  effect Opened = b.log.add("open:" & $b.value)

type
  Guard {.pure.} = enum Ok
  Effect {.pure.} = enum
    BootLet, BootFor, BootBlock, BootExcept, BootWhen, BootSugar,
    ActTab, ActAmp, ActFmtCall, ActFmtDot, ActFmtColon
  State {.pure.} = enum Ready, Reset, Done
  Trigger {.pure.} = enum Go, Stop

  ReqEvent {.requiresInit.} = object
    trigger: Trigger
    id: int

  MyGenericMachine[S] = FsmMachine[S, Trigger, Guard, Effect]

notation(State, Trigger, Guard, Effect)

const reqMach: MyGenericMachine[State] = MyGenericMachine[State].build(
  initial = Ready / {BootLet, BootFor, BootBlock, BootExcept, BootWhen, BootSugar},
  final = {Done},
):
  Ready -- Go[Ok] / {ActTab, ActAmp, ActFmtCall, ActFmtDot, ActFmtColon} --> Done
  Ready -- Go[!Ok] --> Reset
  Reset -- Stop --> Done

type ReqCtx = ref object
  seen: int
  resets: int

proc reset(c: ReqCtx) {.gcsafe, raises: [].} =
  inc c.resets

proc noteDiscardable(c: ReqCtx): int {.discardable, gcsafe, raises: [].} =
  inc c.seen
  c.seen

proc sep(ev: ReqEvent, s: string): string {.gcsafe, raises: [].} =
  $ev.id & s

proc fmt(ev: ReqEvent, tag: string): string {.gcsafe, raises: [].} =
  tag & ":" & $ev.id

# Peer-stepping regression: a 2-arg lifecycle effect on one instance steps a peer
# instance of the SAME machine, requiring forward declarations for 3-arg runEffect & unhandled!
machine peerRelay:
  initial Idle
  final Done
  effects OnEnter, Record
  Idle -- Go / {Record} --> Active
  Active -- Finish --> Done
  Active.entry / {OnEnter}
  triggers Idle, Go
  triggers Active, Finish

type
  PeerEv = object
    trigger: PeerRelayTrigger
    tag: string
  PeerCtx = ref object
    state: PeerRelayState
    peer: PeerCtx
    log: seq[string]

implement peerRelay(c: PeerCtx, ev: PeerEv):
  effect OnEnter:
    if not c.peer.isNil and c.peer.state == PeerRelayState.Idle:
      # Steps peer into Active (3-arg runEffect) AND triggers unhandled on peer!
      discard peerRelay.step(c.peer, c.peer.state, PeerEv(trigger: PeerRelayTrigger.Go, tag: "from-peer"))
      discard peerRelay.step(c.peer, c.peer.state, PeerEv(trigger: PeerRelayTrigger.Go, tag: "bad-on-peer"))
  effect Record = c.log.add("rec:" & ev.tag)
  unhandled = c.log.add("unh:" & $state & ":" & ev.tag)

# One effect body for two overloads: `Setup` is a transition effect of `Go` and
# the entry effect of `Busy`. With a payload event, `implement` emits a 3-argument
# `runEffect` for the first use and a 2-argument one for the second.
machine sharedBody:
  initial Idle
  final Done
  effects Setup, Tag
  Idle -- Go / {Setup, Tag} --> Busy
  Busy -- Finish --> Done
  Busy.entry / {Setup}
  triggers Idle, Go
  triggers Busy, Finish

type
  SharedEv = object
    trigger: SharedBodyTrigger
    tag: string
  SharedCtx = ref object
    state: SharedBodyState
    runs, setups, calls: int
    tags: seq[string]

implement sharedBody(c: SharedCtx, ev: SharedEv):
  effect Setup:
    inc c.runs
    once:
      inc c.setups
    var total {.global.} = 0
    inc total
    c.calls = total
  effect Tag = c.tags.add(ev.tag)

when not defined(fefsmNoChronos):
  # Var machine with string group timer + holder.mach field access + context-reading timer event!
  type MachHolder = object
    heldFlow: JobFlowMachine

  var holder = MachHolder(heldFlow: jobFlow(withRetry = true))

  type HeldCtx = ref object
    hits: int

  drive holder.heldFlow(c: HeldCtx):
    guard CanRetry = false
    effect Bump = inc c.hits
    afterGroup "active", 100.milliseconds, Timeout

  machine ctxTimerMach:
    initial Asking
    final Done
    effects Save
    Asking -- Timeout / {Save} --> Done
    triggers Asking, Timeout

  type
    CtxTimerEv = object
      trigger: CtxTimerMachTrigger
      tag: string
    CtxTimerCtx = ref object
      tag: string
      saved: string

  drive ctxTimerMach(c: CtxTimerCtx, ev: CtxTimerEv):
    effect Save:
      c.saved = ev.tag
    after Asking, 5.milliseconds, CtxTimerEv(trigger: CtxTimerMachTrigger.Timeout, tag: c.tag)

  # Plain value `object` context with `hooks external` `var` hooks: drive callbacks
  # and activities must observe the live `driver.ctx`, not a stale construction copy!
  type
    ValDriveSink = ref object
      seenInStep: seq[int]
      seenInAct: seq[int]
    ValDriveCtx = object
      count: int
      sink: ValDriveSink

  machine valDriveMach:
    initial Idle
    final Done
    effects Bump
    Idle -- Go / {Bump} --> Work
    Work -- Finish / {Bump} --> Done
    triggers Idle, Go
    triggers Work, Finish

  proc runEffect(c: var ValDriveCtx, e: ValDriveMachEffect) {.gcsafe, raises: [].} =
    case e
    of Bump: inc c.count

  drive valDriveMach(c: ValDriveCtx):
    hooks external
    activity Work:
      c.sink.seenInAct.add(c.count)
      await sleepAsync(2.milliseconds)
      return ValDriveMachTrigger.Finish
    onStep ev:
      c.sink.seenInStep.add(c.count)

  # A `ref` context that a `var` hook replaces: callbacks and activities must see
  # the new object (`A04-03`).
  type
    RefDriveSink = ref object
      seenInStep: seq[int]
      seenInAct: seq[int]
    RefDriveCtx = ref object
      turn: int
      sink: RefDriveSink

  machine refDriveMach:
    initial Idle
    final Done
    effects Renew
    Idle -- Go / {Renew} --> Work
    Work -- Finish / {Renew} --> Done
    triggers Idle, Go
    triggers Work, Finish

  proc runEffect(c: var RefDriveCtx, e: RefDriveMachEffect) {.gcsafe, raises: [].} =
    case e
    of Renew: c = RefDriveCtx(turn: c.turn + 1, sink: c.sink)

  drive refDriveMach(c: RefDriveCtx):
    hooks external
    activity Work:
      c.sink.seenInAct.add(c.turn)
      await sleepAsync(2.milliseconds)
      return RefDriveMachTrigger.Finish
    onStep ev:
      c.sink.seenInStep.add(c.turn)

  # Machine type with context parameter named `machine` + 1-arg `onStep ev:`!
  type NamedMachCtx = ref object
    steps: int

  # Regression for drive timer scoping and evaluation count:
  # 1. Timer targets referencing ctx (like `c.targetStates`) previously failed to
  #    compile when the static check was emitted at module top level outside initProc.
  # 2. Side-effecting delay/event expressions previously ran at import time and/or
  #    once per state in a multi-state `after` loop instead of once at construction.
  # 3. A ctx field sharing a group name (`c.waiting` vs `group waiting`) must bind
  #    a state-set timer on `c.waiting`, NOT hijack into a group timer for `"waiting"`.
  machine singleEvalTimerMach:
    initial Idle
    final Done
    group waiting = {S1, S2}
    Idle -- Go --> S1
    S1 -- Hop --> S2
    {S1, S2} -- Timeout --> Done
    triggers Idle, Go
    triggers S1, {Hop, Timeout}
    triggers S2, Timeout

  type
    SingleEvalEv = object
      trigger: SingleEvalTimerMachTrigger
      seqNo: int
    SingleEvalCfg = object
      waiting: set[SingleEvalTimerMachState]
    SingleEvalCtx = ref object
      delayCalls: int
      evCalls: int
      waiting: set[SingleEvalTimerMachState]
      cfg: SingleEvalCfg

  proc mkSingleDelay(c: SingleEvalCtx): Duration {.gcsafe, raises: [].} =
    inc c.delayCalls
    ZeroDuration

  proc mkSingleEv(c: SingleEvalCtx): SingleEvalEv {.gcsafe, raises: [].} =
    inc c.evCalls
    SingleEvalEv(trigger: SingleEvalTimerMachTrigger.Timeout, seqNo: c.evCalls)

  drive singleEvalTimerMach(c: SingleEvalCtx, ev: SingleEvalEv):
    after c.waiting, c.mkSingleDelay(), c.mkSingleEv()
    # Regression: nested field `c.cfg.waiting` (where `targetNode[0]` is nnkDotExpr,
    # not nnkIdent) previously inverted the group-dot guard and hijacked into
    # `group waiting` instead of reading `c.cfg.waiting`.
    after c.cfg.waiting, ZeroDuration, SingleEvalEv(trigger: SingleEvalTimerMachTrigger.Timeout, seqNo: 99)

  type
    SharedTimerCfg = object
      waiting: set[SingleEvalTimerMachState]
    CfgTimerCtx = ref object
  const sharedTimerCfg = SharedTimerCfg(waiting: {SingleEvalTimerMachState.S2})

  drive singleEvalTimerMach(c: CfgTimerCtx):
    after sharedTimerCfg.waiting, 1.hours, Timeout

  drive JobFlowMachine(machine: NamedMachCtx):
    guard CanRetry = false
    effect Bump: discard
    onStep ev:
      inc machine.steps

  # Hand-written named alias with FsmNoGuard, typeof alias,
  # plus `onAbort`/`onDrop` clauses and qualified group timer.
  type
    ManS = enum ManIdle, ManWork, ManDone
    ManT = enum ManGo, ManEnd
    ManE = enum ManPing
    ManualNoGuardMach = FsmMachine[ManS, ManT, FsmNoGuard, ManE]
    ManCtx = ref object
      pings: int
      aborts: seq[ManS]
      drops: seq[ManT]
      workStarted: Future[void].Raising([CancelledError])

  notation(ManS, ManT, FsmNoGuard, ManE)

  drive ManualNoGuardMach(c: ManCtx):
    effect ManPing = inc c.pings
    activity ManWork:
      if not c.workStarted.isNil and not c.workStarted.finished():
        c.workStarted.complete()
      await Future[void].Raising([CancelledError]).init("manwork")
      return ManEnd
    onAbort st = c.aborts.add(st)
    onDrop ev = c.drops.add(ev)

  type MiniAliasType = typeof(mini)
  type MiniAliasCtx = ref object
    hits: int

  drive MiniAliasType(c: MiniAliasCtx):
    effect Click = inc c.hits

  machine qualRegMach:
    initial Idle
    final Done
    group waitZone = {WaitA, WaitB}
    Idle -- Go --> WaitA
    WaitA -- Hop --> WaitB
    WaitB -- Hop --> WaitA
    {WaitA, WaitB} -- Timeout --> Done
    triggers Idle, Go
    triggers WaitA, {Hop, Timeout}
    triggers WaitB, {Hop, Timeout}

  type QualRegCtx = ref object
  drive qualRegMach(c: QualRegCtx):
    afterGroup waitZone, ZeroDuration, Timeout

implement reqMach(c: ReqCtx, ev: ReqEvent):
  guard Ok = ev.id > 0
  # Each shadow form is tested in its own independent lifecycle effect (no short-circuit masking).
  effect BootLet:
    let
      ev = 1
      copy = ev
    discard copy
  effect BootFor:
    for (ev, v) in [(1, 2)]:
      discard ev + v
  effect BootBlock:
    block ev:
      break ev
  effect BootExcept:
    try:
      discard
    except CatchableError as ev:
      discard ev
  effect BootWhen:
    when true:
      let ev = 1
    else:
      let ev = 2
    discard ev
  effect BootSugar:
    let fn = (ev: int) => ev + 1
    let fnRet = (ev: int) -> int => ev + 2
    var cb: proc(ev: int) {.gcsafe, raises: [].}
    if (let ev = 1; ev > 0):
      discard ev
    if (let ev = 1; ev) > 0:
      discard ev
    template ev(): int = 7
    discard fn(1) + fnRet(1) + ev()
    doAssert cb.isNil
  # Each strformat / table form is tested in its own independent transition effect.
  effect ActTab:
    let tab = {ev.id: 1}
    c.seen += tab[0][0]
  effect ActAmp:
    let s = &"/{ev.id + 1'i32}"
    doAssert s.len > 0
  effect ActFmtCall:
    let s = fmt("id={ev.id}")
    let s2 = ev.fmt("short")
    let s3 = fmt("<ev.id>", '<', '>')
    let s4 = "<ev.id>".fmt('<', '>')
    let s5 = fmt("id=" & "{ev.id}")
    doAssert s.len > 0 and s2.len > 0 and s3.len > 0 and s4.len > 0 and s5.len > 0
  effect ActFmtDot:
    let s = "id={ev.id}".fmt
    doAssert s.len > 0
  effect ActFmtColon:
    let s = fmt"""{ev.sep(":"):<10}"""
    let s2 = fmt"""{ev.sep(":"):'<10}"""
    doAssert s.len > 0 and s2.len > 0
  unhandled:
    # UFCS `c.reset` where `Reset` is a state name AND non-void `if/else` returning `{.discardable.}` int!
    c.reset
    if c.seen >= 0:
      c.noteDiscardable()
    else:
      c.noteDiscardable()

when not defined(fefsmNoChronos):
  type GenDrvCtx = ref object
    hits: int

  drive MyGenericMachine[State](c: GenDrvCtx, ev: ReqEvent):
    guard Ok = ev.id > 0
    effect BootLet = inc c.hits
    effect BootFor: discard
    effect BootBlock: discard
    effect BootExcept: discard
    effect BootWhen: discard
    effect BootSugar: discard
    effect ActTab = inc c.hits
    effect ActAmp: discard
    effect ActFmtCall: discard
    effect ActFmtDot: discard
    effect ActFmtColon: discard
    after State.Ready, 50.milliseconds, ReqEvent(trigger: Trigger.Go, id: 1)

  var dynFlow: JobFlowMachine

  type VarFlowCtx = ref object
    steps: int

  # Same-named foreign symbol (`active`) must NOT clash with bare group timer `afterGroup active`!
  const active = 42

  drive dynFlow(c: VarFlowCtx):
    guard CanRetry = false
    effect Bump = inc c.steps
    afterGroup active, 100.milliseconds, Timeout

  let letFlow = jobFlow(withRetry = false)

  type LetCtx = ref object
    steps: int

  drive letFlow(c: LetCtx):
    guard CanRetry = false
    effect Bump = inc c.steps
    activity Working:
      await sleepAsync(1.milliseconds)
      return JobFlowTrigger.Ok

  type MachineParamCtx = ref object
    hits: int

  drive JobFlowMachine(m: MachineParamCtx):
    guard CanRetry = false
    effect Bump = inc m.hits
    afterGroup active, 100.milliseconds, Timeout

machine identEdge:
  initial A
  final Done
  effects EWhen, EDefer, EStatic, EMulti, EAssert, EObjDef, EObjSingle, EAmpQual, EAmpCall, EAmpDot
  A -- Go / {EWhen, EDefer, EStatic, EMulti, EAssert, EObjDef, EObjSingle, EAmpQual, EAmpCall, EAmpDot} --> Done
  triggers A, Go

type
  IdentEdgeEv = object
    trigger: IdentEdgeTrigger
    id: int

  IdentEdgeCtx = ref object
    hits: int
    tags: seq[string]

template withEdgeFallback(body, fallback: untyped) =
  try:
    body
  except CatchableError:
    fallback

implement identEdge(c: IdentEdgeCtx, ev: IdentEdgeEv):
  effect EWhen:
    let x =
      when defined(fefsmNeverDefinedForTest):
        let ev = 1
        ev
      else:
        0
    c.hits += x + ev.id
  effect EDefer:
    defer:
      let ev = 99
      discard ev
    c.hits += ev.id
  effect EStatic:
    static:
      const ev = 88
      discard ev
    c.hits += ev.id
  effect EMulti:
    withEdgeFallback:
      let ev = 1
      discard ev
    do:
      c.hits += ev.id
  effect EAssert:
    assert (let ev = 1; ev > 0)
    if compiles((let ev = 2; ev)):
      c.hits += ev.id
  effect EObjDef:
    type Box = object
      size: int = sizeof(ev)
    c.hits += Box().size
  effect EObjSingle:
    type Variant = object
      case ok: bool
      of true: data: typeof(ev)
      of false: discard
    c.hits += sizeof(Variant)
  effect EAmpQual:
    c.tags.add(strformat.`&`("{ev.id}"))
  effect EAmpCall:
    c.tags.add(`&`("{ev.id}"))
  effect EAmpDot:
    c.tags.add("{ev.id}".`&`)

machine identLex:
  initial A / {EInitEnum, EInitLexConst, EInitParamRet}
  final Done
  effects EInitEnum, EInitLexConst, EInitParamRet, ETransLexConst, ETransLexDelim
  A -- Go / {ETransLexConst, ETransLexDelim} --> Done
  triggers A, Go

type
  IdentLexCtx = ref object
    val: int
    msgs: seq[string]

implement identLex(c: IdentLexCtx):
  effect EInitEnum:
    type LogKind {.pure.} = enum
      event
      timer
    c.val += ord(LogKind.event)
  effect EInitLexConst:
    const
      a = "safe"
      b = a
    if c.val >= 0:
      const a = "{event}"
      discard a
      c.msgs.add(fmt(b))
  effect EInitParamRet:
    proc id(event: int): typeof(event) =
      event
    let f = (event: int) -> typeof(event) => event
    let g = (event: int, other: typeof(event)) => other
    c.val += id(1) + f(2) + g(3, 4)
  effect ETransLexConst:
    const
      a = "{event}"
      b = a
    if c.val >= 0:
      let a = "local"
      discard a
      c.msgs.add(fmt(b))
  effect ETransLexDelim:
    const
      d1 = '<'
      d2 = d1
    if c.val >= 0:
      const d1 = '{'
      discard d1
      c.msgs.add(fmt("<event>", d2, '>'))

machine identAdv:
  initial A
  final Done
  effects ENestedTuple, ENamedTuple, EWhenDelim, EWhenConcat, EBracketKey, EExprConst
  A -- Go / {ENestedTuple, ENamedTuple, EWhenDelim, EWhenConcat, EBracketKey, EExprConst} --> Done
  triggers A, Go

type
  IdentAdvEv = object
    trigger: IdentAdvTrigger
    id: int
  IdentAdvCtx = ref object
    n: int
    msgs: seq[string]

implement identAdv(c: IdentAdvCtx, ev: IdentAdvEv):
  effect ENestedTuple:
    const (a, (b, d)) = ("ok", ("{ev.id}", "x"))
    discard (a, d)
    c.msgs.add(fmt(b))
  effect ENamedTuple:
    const (op, cl) = (open: '<', close: '>')
    c.msgs.add(fmt("<ev.id>", op, cl))
  effect EWhenDelim:
    when defined(windows):
      const openCh = '['
      const closeCh = ']'
      const pat = "[ev.id]"
    else:
      const openCh = '<'
      const closeCh = '>'
      const pat = "<ev.id>"
    c.msgs.add(fmt(pat, openCh, closeCh))
  effect EWhenConcat:
    when defined(release):
      const openBrace = "{"
    else:
      const openBrace = "{"
    c.msgs.add(fmt(openBrace & "ev.id}"))
  effect EBracketKey:
    let a = [sizeof(ev): 1]
    c.n += a.len
  effect EExprConst:
    let x = (const p = "{ev.id}"; 1)
    discard x
    c.msgs.add(fmt(p))

when not defined(fefsmNoChronos):
  machine tupleEvMach:
    initial Idle
    states Waiting
    final Done
    Idle -- Start --> Waiting
    Waiting -- Timeout --> Done
    triggers Idle, Start
    triggers Waiting, Timeout

  type
    TupleEv = tuple[trigger: TupleEvMachTrigger, code: int]
    TupleEvCtx = ref object
      done: bool

  drive tupleEvMach(c: TupleEvCtx, ev: TupleEv):
    after Waiting, ZeroDuration, Timeout

suite "implement and drive":
  test "implement supports ref object events and separates 2-arg lifecycle from 3-arg transition effects":
    let c = CounterCtx()
    counter.start(c, c.state)
    check:
      c.state == Idle
      c.log == @["helper:boot", "shadow"]

    discard counter.step(c, c.state, RefEvent(trigger: Go, note: "start-work"))
    check:
      c.state == Running
      c.log == @["helper:boot", "shadow", "note:start-work", "loop", "enter"]

    discard counter.step(c, c.state, RefEvent(trigger: Go, note: "ignored"))
    check c.log[^1] == "unhandled:Running:ignored"

    discard counter.step(c, c.state, RefEvent(trigger: Ping, note: "still-here"))
    check c.log[^1] == "note:still-here"

    discard counter.step(c, c.state, RefEvent(trigger: Finish, note: "bye"))
    check:
      c.state == Done
      c.log[^1] == "exit"

  when not defined(fefsmNoChronos):
    test "drive binds parameterized machine type and validates per configuration":
      let mRetry = jobFlow(withRetry = true)
      let j1 = JobCtx(answers: @[JobFlowTrigger.Fail, JobFlowTrigger.Ok])
      let d1 = newJobFlowMachine(mRetry, j1)
      # Only this configuration has the group, so its timer is added by hand.
      d1.afterGroup("active", 2.seconds, Timeout)
      d1.start(Go)
      waitFor d1.waitFinal().wait(2.seconds)
      check:
        d1.state == Done
        j1.retries == 1
        j1.stepLog == @["Go->Working", "Fail->Retry", "Tick->Working", "Ok->Done"]

      # FsmSharedMachine overload works too (state `Retry` absent -> its timer is skipped cleanly!)
      let shared = newFsmSharedMachine(jobFlow(withRetry = false))
      let j2 = JobCtx(answers: @[Fail])
      let d2 = newJobFlowMachine(shared, j2)
      d2.start(Go)
      waitFor d2.waitFinal().wait(2.seconds)
      check:
        d2.state == JobFlowState.Failed
        j2.retries == 0
        j2.stepLog == @["Go->Working", "Fail->Failed"]

      # Two-arg `onInvalidEvent st, ev = ...` fires when activity returns a non-local trigger
      let invalidHit = Future[void].Raising([CancelledError]).init("job.invalid")
      let j3 = JobCtx(answers: @[JobFlowTrigger.Go], invalidHit: invalidHit)
      let d3 = newJobFlowMachine(shared, j3)
      d3.start(Go)
      waitFor invalidHit.wait(2.seconds)
      check:
        d3.invalidEvents == 1
        j3.invalidLog == @["Working:Go"]
      waitFor d3.pause()

    test "drive with hooks external reuses hand-written or implement hooks":
      let m = MiniCtx()
      let d = newMini(m)
      d.start()
      waitFor d.waitFinal().wait(2.seconds)
      check:
        d.state == Done
        m.clicks == 1

    test "drive generates a real proc preserving cross-module encapsulation of private fields and helpers":
      let root = currentSourcePath().parentDir().parentDir()
      let dir = root / "build" / "cross_mod_encap"
      createDir(dir)
      # Module A defines private fields on Ctx and private helper procs, and exports ONLY newWorker + Ctx constructor!
      writeFile(
        dir / "worker_mod.nim",
        """
import fefsm, fefsm/fsm_driver

machine worker:
  initial Idle
  final Done
  effects Record

  Idle -- Go / {Record} --> Working
  Working -- Finish / {Record} --> Done
  triggers Idle, Go
  triggers Working, Finish

type WorkerCtx* = ref object
  secretCount: int   # private field!
  secretLog: seq[string]

proc privateHelper(w: WorkerCtx, tag: string) =
  inc w.secretCount
  w.secretLog.add(tag)

proc privateAsync(w: WorkerCtx): Future[WorkerTrigger] {.async: (raises: [CancelledError]).} =
  await sleepAsync(2.milliseconds)
  w.privateHelper("async")
  return Finish

proc newWorkerCtx*(): WorkerCtx = WorkerCtx()
proc count*(w: WorkerCtx): int = w.secretCount
proc logs*(w: WorkerCtx): seq[string] = w.secretLog

drive worker(w: WorkerCtx):
  effect Record = w.privateHelper("fx")
  activity Working = w.privateAsync()
  onStep fired = w.privateHelper($fired.target)
  onPause = w.privateHelper("paused")
  unhandled = w.privateHelper("unh:" & $state)
""",
      )
      # Module B selectively imports ONLY newWorker/newWorkerCtx/WorkerTrigger (NO hooks imported!)
      writeFile(
        dir / "caller_mod.nim",
        """
import fefsm/fsm_driver
from ./worker_mod import WorkerCtx, WorkerTrigger, newWorkerCtx, newWorker, count, logs

proc main() {.async.} =
  let ctx = newWorkerCtx()
  let d = newWorker(ctx)
  d.start()
  d.post(WorkerTrigger.Finish) # unhandled in Idle -> MUST still fire worker_mod's unhandled!
  d.post(WorkerTrigger.Go)
  await d.waitFinal().wait(2.seconds)
  doAssert ctx.count == 7
  doAssert "unh:Idle" in ctx.logs

waitFor main()
""",
      )
      let (output, code) = execCmdEx(
        "nim c -r --hints:off --outdir:" & quoteShell(dir / "bin") &
          " --nimcache:" & quoteShell(dir / "cache") & " " &
          quoteShell(dir / "caller_mod.nim"),
        workingDir = root,
      )
      checkpoint(output)
      check code == 0

    test "another module starts a driver whose event type is private (L22B-02)":
      let root = currentSourcePath().parentDir().parentDir()
      let dir = root / "build" / "cross_mod_event"
      createDir(dir)
      # No code of this module starts a driver, and no `*` is on the event type or its field.
      writeFile(
        dir / "poller_mod.nim",
        """
import fefsm, fefsm/fsm_driver

machine poller:
  initial Asking
  final {Found, Lost}
  guards Wanted
  Asking -- Got[Wanted] --> Found
  Asking -- Got --> Lost
  Asking -- TooLate --> Lost
  triggers Asking, {Got, TooLate}

type
  Search* = ref object
    want: string

  Reply = object
    trigger: PollerTrigger
    text: string

proc newSearch*(want: string): Search = Search(want: want)

drive poller(s: Search, r: Reply):
  guard Wanted = r.text == s.want
  activity Asking:
    await sleepAsync(1.milliseconds)
    return Reply(trigger: Got, text: "gold")
  after Asking, 5.seconds, TooLate
""",
      )
      writeFile(
        dir / "poller_main.nim",
        """
import fefsm/fsm_driver
import ./poller_mod

let d = newPoller(newSearch("gold"))
d.start()
waitFor d.waitFinal().wait(2.seconds)
doAssert d.state == PollerState.Found
waitFor d.close()
""",
      )
      let (output, code) = execCmdEx(
        "nim c -r --hints:off --outdir:" & quoteShell(dir / "bin") &
          " --nimcache:" & quoteShell(dir / "cache") & " " &
          quoteShell(dir / "poller_main.nim"),
        workingDir = root,
      )
      checkpoint(output)
      check code == 0

  test "implement supports stack-allocated var value contexts and concrete generic contexts":
    var v = ValGateCtx(ready: false)
    valGate.start(v, v.state)
    check:
      v.state == ValGateState.Locked
      v.log == @["boot"]
    discard valGate.step(v, v.state, ValGateTrigger.Try)
    check v.state == ValGateState.Locked
    v.ready = true
    discard valGate.step(v, v.state, ValGateTrigger.Try)
    check:
      v.state == ValGateState.Done
      v.log == @["boot", "opened"]
    # Unhandled trigger in final state still notifies var context observer.
    let unh = valGate.step(v, v.state, ValGateTrigger.Try)
    check:
      not unh.handled
      v.unhandledCount == 1

    let b = GenericBox[int](value: 7)
    valGate.start(b, b.state)
    discard valGate.step(b, b.state, ValGateTrigger.Try)
    check:
      b.state == ValGateState.Done
      b.log == @["boot:7", "open:7"]

  when not defined(fefsmNoChronos):
    test "FsmSharedMachine and drive execute concurrently across threads under --threads:on":
      let root = currentSourcePath().parentDir().parentDir()
      let dir = root / "build" / "threads_shared"
      createDir(dir)
      writeFile(
        dir / "threads_main.nim",
        """
import std/atomics
import fefsm, fefsm/fsm_driver

machine job(fast: bool):
  initial Idle
  final Done
  effects Step
  Idle -- Go / {Step} --> Work
  Work -- Finish / {Step} --> Done
  triggers Idle, Go
  triggers Work, Finish

type JobCtx = ref object
  steps: int

drive JobMachine(j: JobCtx):
  effect Step = inc j.steps
  activity Work:
    await sleepAsync(2.milliseconds)
    return Finish

var completed: Atomic[int]

type SharedJob = FsmSharedMachine[JobState, JobTrigger, FsmNoGuard, JobEffect]

proc workerThread(shared: ptr SharedJob) {.thread.} =
  # Hammer concurrent atomic refcount copy/dup/destroy across threads!
  for _ in 0 ..< 500:
    let copy1 = shared[]
    let copy2 = copy1
    doAssert copy2.machineOf.initial == JobState.Idle
  let ctx = JobCtx()
  let d = newJobMachine(shared[], ctx)
  d.start(JobTrigger.Go)
  waitFor d.waitFinal().wait(2.seconds)
  doAssert d.state == JobState.Done
  doAssert d.isFinal and not d.isRunning
  doAssert ctx.steps == 2
  discard completed.fetchAdd(1)

var shared = newFsmSharedMachine(job(fast = true))
var threads: array[4, Thread[ptr SharedJob]]
for i in 0 ..< threads.len:
  createThread(threads[i], workerThread, addr shared)
for i in 0 ..< threads.len:
  joinThread(threads[i])
doAssert completed.load() == 4
""",
      )
      let (output, code) = execCmdEx(
        "nim c -r --threads:on --hints:off --outdir:" & quoteShell(dir / "bin") &
          " --nimcache:" & quoteShell(dir / "cache") & " " &
          quoteShell(dir / "threads_main.nim"),
        workingDir = root,
      )
      checkpoint(output)
      check code == 0

  test "implement supports generic machine aliases, requiresInit events, Guard/Effect names, discardable/UFCS unhandled, and usesIdent edge cases":
    let c = ReqCtx()
    var st = State.Ready
    reqMach.start(c, st)
    discard reqMach.step(c, st, ReqEvent(trigger: Trigger.Go, id: 5))
    check:
      st == State.Done
      c.seen == 5
    discard reqMach.step(c, st, ReqEvent(trigger: Trigger.Stop, id: 1))
    check:
      c.resets == 1
      c.seen == 6

  when not defined(fefsmNoChronos):
    test "drive allows context named `m` and unquoted group timers on machine types":
      let ctx = MachineParamCtx()
      let d = newJobFlowMachine(jobFlow(withRetry = true), ctx)
      d.start(JobFlowTrigger.Go)
      check d.state == JobFlowState.Working and d.snapshot.armedGroupTimers == 1
      waitFor d.pause()

      # A machine of the same type without the group is refused.
      expect AssertionDefect:
        discard newJobFlowMachine(jobFlow(withRetry = false), MachineParamCtx())

    test "drive on module-level let machine is gcsafe inside async procs":
      proc runAsync(): Future[void] {.async.} =
        let c = LetCtx()
        let d = newLetFlow(c)
        d.start(JobFlowTrigger.Go)
        await d.waitFinal().wait(2.seconds)
        doAssert d.state == JobFlowState.Done
        doAssert c.steps == 0
      waitFor runAsync()

    test "drive supports generic machine type, qualified timers, var machines, and non-clashing foreign group symbols":
      # Generic machine type + qualified timer target `State.Ready`
      let gCtx = GenDrvCtx()
      let gd = newMyGenericMachine(reqMach, gCtx)
      gd.start()
      waitFor gd.waitFinal().wait(2.seconds)
      check:
        gd.state == State.Done
        gCtx.hits == 2

      # Mutable var machine assigned AFTER `drive` + foreign `const active = 42`
      dynFlow = jobFlow(withRetry = true)
      let vCtx = VarFlowCtx()
      let vd = newDynFlow(vCtx)
      vd.start(JobFlowTrigger.Go)
      check vd.state == JobFlowState.Working
      waitFor vd.pause()

      # Reassigning `var` machine without group `active` is re-checked at construction time!
      dynFlow = jobFlow(withRetry = false)
      expect AssertionDefect:
        discard newDynFlow(VarFlowCtx())

  test "implement emits the body of an effect once for both runEffect overloads":
    # Regression: the body was in the 2-argument and in the 3-argument
    # `runEffect`, so its `once` block ran twice, and each copy had its own
    # `{.global.}` variable.
    let c = SharedCtx(state: SharedBodyState.Idle)
    discard sharedBody.step(
      c, c.state, SharedEv(trigger: SharedBodyTrigger.Go, tag: "first")
    )
    check:
      c.state == SharedBodyState.Busy
      # The transition effect and the entry effect both ran the body.
      c.runs == 2
      c.tags == @["first"]
      # One `once` block and one global for the two overloads.
      c.setups == 1
      c.calls == 2

  test "implement lifecycle effect stepping peer instance sees 3-arg runEffect and unhandled":
    let peer = PeerCtx(state: PeerRelayState.Idle)
    let main = PeerCtx(state: PeerRelayState.Idle, peer: peer)
    discard peerRelay.step(main, main.state, PeerEv(trigger: PeerRelayTrigger.Go, tag: "root"))
    check:
      main.state == PeerRelayState.Active
      peer.state == PeerRelayState.Active
      main.log == @["rec:root"]
      peer.log == @["rec:from-peer", "unh:Active:bad-on-peer"]

  when not defined(fefsmNoChronos):
    test "drive handles mutable field machine with string group timer and context-reading timer event":
      holder.heldFlow = jobFlow(withRetry = true)
      let hc = HeldCtx()
      let hd = newHeldFlow(hc)
      hd.start(JobFlowTrigger.Go)
      check hd.state == JobFlowState.Working
      waitFor hd.pause()

      # Mutating holder.heldFlow to drop group "active" must be caught at next construction!
      holder.heldFlow = jobFlow(withRetry = false)
      expect AssertionDefect:
        discard newHeldFlow(HeldCtx())

      # Timer event expression reading context (`c.tag`) evaluates cleanly inside the driver constructor.
      let tc = CtxTimerCtx(tag: "hello-ctx")
      let td = newCtxTimerMach(tc)
      td.start()
      waitFor td.waitFinal().wait(2.seconds)
      check:
        td.state == CtxTimerMachState.Done
        tc.saved == "hello-ctx"

    test "drive reads live driver.ctx for plain object contexts and allows context named `machine` and 1-arg `onStep ev`":
      let sink = ValDriveSink()
      let vd = newValDriveMach(ValDriveCtx(count: 0, sink: sink))
      vd.start(ValDriveMachTrigger.Go)
      waitFor vd.waitFinal().wait(2.seconds)
      check:
        vd.state == ValDriveMachState.Done
        vd.ctx.count == 2
        sink.seenInStep == @[1, 2]
        sink.seenInAct == @[1]

      let refSink = RefDriveSink()
      let rd = newRefDriveMach(RefDriveCtx(turn: 0, sink: refSink))
      rd.start(RefDriveMachTrigger.Go)
      waitFor rd.waitFinal().wait(2.seconds)
      check:
        rd.state == RefDriveMachState.Done
        rd.ctx.turn == 2
        refSink.seenInStep == @[1, 2]
        refSink.seenInAct == @[1]

      let nmc = NamedMachCtx()
      let nd = newJobFlowMachine(jobFlow(withRetry = false), nmc)
      nd.start(JobFlowTrigger.Go)
      nd.post(JobFlowTrigger.Ok)
      check:
        nd.state == JobFlowState.Done
        nmc.steps == 2

    test "drive handles hand-written FsmNoGuard alias, typeof alias, onAbort/onDrop clauses, and bare group timers":
      let manM = ManualNoGuardMach.build(initial = ManIdle, final = {ManDone}):
        ManIdle -- ManGo / {ManPing} --> ManWork
        ManWork -- ManEnd --> ManDone
        triggers ManIdle, ManGo
        triggers ManWork, ManEnd
      let workStarted = Future[void].Raising([CancelledError]).init("man.work")
      let mc = ManCtx(workStarted: workStarted)
      let md = newManualNoGuardMach(manM, mc)
      md.post(ManGo) # dropped before start -> exercises `onDrop` clause!
      md.start(ManGo)
      waitFor workStarted.wait(2.seconds)
      md.post(ManEnd)
      waitFor md.waitFinal().wait(2.seconds)
      check:
        md.state == ManDone
        mc.pings == 1
        mc.drops == @[ManGo]

      # typeof(mini) alias
      let ac = MiniAliasCtx()
      let ad = newMiniAliasType(mini, ac)
      ad.start(MiniTrigger.Push)
      check:
        ad.state == MiniState.Done
        ac.hits == 1

      # Group timer `waitZone` survives WaitA -> WaitB intra-group hop!
      let qd = newQualRegMach(QualRegCtx())
      qd.start(QualRegMachTrigger.Go)
      qd.post(QualRegMachTrigger.Hop) # WaitA -> WaitB (stays inside waitZone!)
      check qd.state == QualRegMachState.WaitB
      waitFor qd.waitFinal().wait(2.seconds)
      check qd.state == QualRegMachState.Done

  test "implement supports multi-statement return/result/try/block/doc guard bodies":
    for n in [1, 2, 5, 6, 7]:
      let c = ShapeCtx(n: n)
      var st = GuardShapesState.A
      discard guardShapes.step(c, st, GuardShapesTrigger.Go)
      check st == GuardShapesState.B
    for target in [3, 4]:
      let c = ShapeCtx(n: 0, items: @[0, target])
      var st = GuardShapesState.A
      discard guardShapes.step(c, st, GuardShapesTrigger.Go)
      check st == GuardShapesState.B
    let noneMatch = ShapeCtx(n: 99, items: @[1, 2])
    var st = GuardShapesState.A
    discard guardShapes.step(noneMatch, st, GuardShapesTrigger.Go)
    check st == GuardShapesState.A

  when not defined(fefsmNoChronos):
    test "copied value-context drive hook remains memory-safe after driver destruction":
      let sink = ValDriveSink()
      var savedStep: proc(
        ev: ValDriveMachTrigger,
        fired: FsmFiredTransition[ValDriveMachState, ValDriveMachTrigger, FsmNoGuard, ValDriveMachEffect],
      ) {.gcsafe, raises: [].}
      block:
        let vd = newValDriveMach(ValDriveCtx(count: 0, sink: sink))
        vd.start(ValDriveMachTrigger.Go)
        waitFor vd.waitFinal().wait(2.seconds)
        savedStep = vd.onStep
      # Calling the copied hook after `vd` has gone out of scope reads the shared FsmLiveBox safely!
      savedStep(
        ValDriveMachTrigger.Go,
        FsmFiredTransition[ValDriveMachState, ValDriveMachTrigger, FsmNoGuard, ValDriveMachEffect](),
      )
      check sink.seenInStep == @[1, 2, 2]

    test "drive evaluates ctx-targeted multi-state timer delay and event exactly once at construction":
      # Regression: drive timers previously emitted static checks at module top level
      # (failing when target referenced ctx and evaluating side-effecting event exprs
      # at import time), looped over multi-state `after` targets (re-evaluating delay/event),
      # and matched `c.waiting` against `group waiting` instead of the ctx field.
      # Verify a multi-state (2-element) set still evaluates delay & event exactly once
      # (guards against reverting to a per-state `for st in statesSet: d.after(...)` loop).
      let scMulti = SingleEvalCtx(
        waiting: {SingleEvalTimerMachState.S1, SingleEvalTimerMachState.S2},
        cfg: SingleEvalCfg(waiting: {SingleEvalTimerMachState.S1, SingleEvalTimerMachState.S2}),
      )
      discard newSingleEvalTimerMach(scMulti)
      check:
        scMulti.delayCalls == 1
        scMulti.evCalls == 1

      # Here both `c.waiting` and `c.cfg.waiting` are `{S2}` (NOT S1), so entering S1
      # must NOT fire either timer until S2!
      let sc = SingleEvalCtx(
        waiting: {SingleEvalTimerMachState.S2},
        cfg: SingleEvalCfg(waiting: {SingleEvalTimerMachState.S2}),
      )
      let sd: SingleEvalTimerMachDriver = newSingleEvalTimerMach(sc)
      check:
        sc.delayCalls == 1
        sc.evCalls == 1
      sd.start(SingleEvalEv(trigger: SingleEvalTimerMachTrigger.Go, seqNo: 0))
      waitFor sleepAsync(ZeroDuration)
      waitFor sleepAsync(ZeroDuration)
      # If `c.waiting` had been misrouted to `group waiting = {S1, S2}`, S1 would have timed out!
      check sd.state == SingleEvalTimerMachState.S1
      sd.post(SingleEvalEv(trigger: SingleEvalTimerMachTrigger.Hop, seqNo: 0))
      waitFor sd.waitFinal().wait(2.seconds)
      check sd.state == SingleEvalTimerMachState.Done

    test "after accepts a non-ctx object field sharing a group name (L4B-05)":
      let d = newSingleEvalTimerMach(CfgTimerCtx())
      d.start(SingleEvalTimerMachTrigger.Go)
      check d.state == SingleEvalTimerMachState.S1 and d.snapshot.armedTimers == 0
      d.post(SingleEvalTimerMachTrigger.Hop)
      check d.state == SingleEvalTimerMachState.S2 and d.snapshot.armedTimers == 1
      waitFor d.close()

  test "identuse detects event reads across expression when, defer/static, multi-block/assert, object defaults/branches, and strformat.& (L34B2-01..05)":
    let c = IdentEdgeCtx()
    var st = IdentEdgeState.A
    identEdge.start(c, st)
    discard identEdge.step(c, st, IdentEdgeEv(trigger: IdentEdgeTrigger.Go, id: 7))
    check:
      st == IdentEdgeState.Done
      c.hits > 0
      c.tags == @["7", "7", "7"]

  test "identuse handles local enums, lexical const chains, and param-shadowed return types (L35B2-01..03)":
    let c = IdentLexCtx()
    var st = IdentLexState.A
    identLex.start(c, st)
    check:
      c.val == 7
      c.msgs == @["safe"]
    discard identLex.step(c, st, IdentLexTrigger.Go)
    check:
      st == IdentLexState.Done
      c.msgs == @["safe", "Go", "Go"]

  test "identuse handles nested/named const tuples, when-branched delims/concat, indexed bracket keys, and stmtListExpr consts (L36B2-03..06)":
    let c = IdentAdvCtx()
    var st = IdentAdvState.A
    identAdv.start(c, st)
    discard identAdv.step(c, st, IdentAdvEv(trigger: IdentAdvTrigger.Go, id: 9))
    check:
      st == IdentAdvState.Done
      c.n == 1
      c.msgs == @["9", "9", "9", "9", "9"]

  when not defined(fefsmNoChronos):
    test "drive timer accepts bare trigger on tuple payload event type (L35B2-04)":
      let d = newTupleEvMach(TupleEvCtx())
      d.start((trigger: TupleEvMachTrigger.Start, code: 1))
      waitFor d.waitFinal().wait(2.seconds)
      check d.state == TupleEvMachState.Done
      waitFor d.close()
