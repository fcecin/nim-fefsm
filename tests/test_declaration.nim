## Tests for fixed and parameterized `machine` blocks.

import std/unittest
import fefsm
import ./private_machines

machine private:
  initial Off
  Off -- Flip --> On
  On -- Flip --> Off
  triggers Off, Flip
  triggers On, Flip

machine door:
  initial Closed / {Init}
  final Broken
  guards HasKey, Strong
  effects Init, Beep, LightOn, LightOff

  group secured = {Closed, Locked}
  secured.entry / {LightOn}
  secured.exit / {LightOff}

  Closed -- Open --> Opened
  Opened -- Close --> Closed
  Closed -- Lock[HasKey] / {Beep} --> Locked
  Closed -- Lock[!HasKey] --> Closed
  Locked -- Unlock[HasKey] / {Beep} --> Closed
  Locked -- Unlock[!HasKey] --> Locked
  {Closed, Opened, Locked} -- Kick[Strong] --> Broken
  {Closed, Opened} -- Kick[!Strong] --> Closed
  Locked -- Kick[!Strong] --> Locked

  triggers Closed, {Open, Lock, Kick}
  triggers Opened, {Close, Kick}
  triggers Locked, {Unlock, Kick}

machine plain:
  initial A
  final B
  A -- Go --> B
  triggers A, Go

machine tiered:
  initial Idle
  final Done
  guards Small, Medium, Large, VIP
  oneOf {Small, Medium, Large}
  implies VIP, Large

  Idle -- Order[Small] --> Done
  Idle -- Order[Medium] --> Done
  Idle -- Order[VIP] --> Done
  Idle -- Order[Large] --> Done
  triggers Idle, Order

machine configurable(cache, retry: bool):
  initial Idle
  final {Done, Failed}
  ambient Start
  guards CanRetry
  effects Store, CountRetry

  let first = if cache: Cache else: Fetch
  var running = {Idle, Fetch}
  if cache: running.incl(Cache)
  if retry: running.incl(Backoff)

  running -- Start --> first
  if cache:
    Cache -- Hit --> Done
    Cache -- Miss --> Fetch
  Fetch -- Got / {Store} --> Done
  if retry:
    Fetch -- Timeout[CanRetry] / {CountRetry} --> Backoff
    Backoff -- Tick --> Fetch
  Fetch -- Timeout --> Failed

  triggers Idle, {Start}
  if cache:
    triggers Cache, {Hit, Miss}
  triggers Fetch, {Got, Timeout}
  if retry:
    triggers Backoff, {Tick}

machine looped(extra: bool):
  initial Idle
  final Done
  states Wait

  Idle -- Go --> Wait
  if extra:
    Wait -- Go --> Done
  else:
    Wait -- Cancel --> Done
  for st in [Idle]:
    st -- Cancel --> Done

  triggers Idle, {Go, Cancel}
  if extra:
    triggers Wait, {Go}
  else:
    triggers Wait, {Cancel}

func flagHelper(Idle: bool): bool = Idle

machine fancy(machine: bool):
  initial Idle / Boot
  final ends
  states Wait, Run, Done
  effects Boot, Log

  const ends = {Done}
  const activeBoth = {Wait, Run}

  if machine:
    group zone = {Wait}
    zone.entry / {Log}
  else:
    group zone = {Run}
    zone.entry / {Log}

  let picked = if flagHelper(Idle = machine): Wait else: Run
  block Done:
    if false:
      break Done
  for s in [Idle]:
    {s} -- Go / {} --> picked
    triggers s, {Go, Cancel}
  for (s, t) in [(Idle, Cancel)]:
    s -- t --> Done
  for s in activeBoth:
    if s == picked:
      s -- Finish --> Done
      triggers s, {Finish}

machine noFxEmpty:
  initial A
  final B
  A -- Go / {} --> B
  triggers A, Go

machine localVarsAndGroups(flag: bool):
  initial Idle
  final Done
  guards G1, G2
  effects Mark

  # Forward group entry before top-level group declaration!
  topZone.entry / {Mark}

  if flag:
    group outer = laterAlias
    group inner = outer - {Run}
    inner.entry / {Mark}
  else:
    group single = Wait
    single.entry / {Mark}

  const laterAlias = {Wait, Run}
  group topZone = {Idle, Wait, Run}

  const goSet = {Go}
  let extra = {Ok}
  for g in [G1, G2]:
    Idle -- Go[g] --> Wait
  Idle -- Go --> Run
  Wait -- Ok --> Done
  Run -- Ok --> Done

  triggers Idle, goSet
  triggers Wait, extra
  triggers Run, Ok

machine bareAndWhen(flag: bool):
  initial Idle
  final endState
  effects Mark

  states Wait, Run
  const endState = Done
  when true:
    let nextState = Wait
  else:
    let nextState = Run

  Idle -- Go / Mark --> nextState
  nextState -- Ok --> Done
  Done.entry / Mark
  triggers Idle, Go
  triggers nextState, Ok

# Set expressions ({alias, State}, alias + State), array literals ([Idle: Busy]),
# lowercase `oneof`, and typed local `const` inside control flow.
machine setExprAndOneof(flag: bool):
  initial Idle
  states Wait, Run, Done, Failed
  guards G1, G2
  effects Mark, Open
  const
    ## Doc comment inside const section must be skipped cleanly!
    ends = {Done}
    busy = {Wait}
    onlyWait = (busy + Run) * {Wait}
    okTrigs = {Ok}
  let nextOf = [Idle: Wait, Wait: Done, Run: Done, Done: Done, Failed: Failed]
  final {ends, Failed}
  group active = onlyWait + Run
  active.entry / {Open}
  {busy, Run}.entry / {Mark}
  (busy + Run).exit / {Mark}
  oneof {G1, G2}
  if flag:
    const branchTag: string = "on"
    doAssert branchTag == "on"
    let sCheck = Wait
    case sCheck
    of busy: discard
    else: discard
    # Local shadowing `group active` attaches state entry and works as transition target!
    block:
      let active = Wait
      active.entry / {Open}
      Idle -- Go[G1] --> active
    Idle -- Go[G2] --> Run
  else:
    let dst = nextOf[Idle]
    Idle -- Go[G1] --> dst
    Idle -- Go[G2] --> Run
  Wait -- {okTrigs, Cancel} --> Done
  Run -- okTrigs --> Done
  {busy, Run} -- Abort --> Failed
  triggers Idle, Go
  triggers Wait, {okTrigs, Cancel, Abort}
  triggers Run, okTrigs + Abort

func pickNamedFx[E: enum](Mark: E): set[E] =
  {Mark}

machine chainedSlash(flag: bool):
  initial Idle / Mark / Open
  final Done
  effects Mark, Open
  group work = {Busy}
  work.entry / Mark / Open
  work.exit / Open / Mark
  Busy.entry / Mark / Open
  Busy.exit / Open / Mark
  Idle -- Go / (if flag: {Mark} else: {Open}) --> Busy
  Busy -- Finish / pickNamedFx(Mark = Open) --> Done
  triggers Idle, Go
  triggers Busy, Finish

machine perStateAmbientFixed:
  initial Idle
  final Done
  ambient Cancel, Reset
  group working = {Busy, Hold}
  Idle -- Go --> Busy
  Busy -- Pause --> Hold
  Hold -- Resume --> Busy
  Busy -- Finish --> Done
  Idle -- {Cancel, Reset} --> Done
  Busy -- Cancel --> Done
  triggers Idle, Go
  triggers Busy, {Pause, Finish}
  triggers Hold, Resume
  ambient Busy, {Cancel}
  ambient Hold, {}

machine perStateAmbientParam(lockHold: bool):
  initial Idle
  final Done
  ambient Cancel
  group working = {Busy, Hold}
  if true:
    let
      Idle = 10
      nextVal = Idle + 1
    doAssert nextVal == 11
    var
      Busy = 30
      busyPlus = Busy + 3
    doAssert busyPlus == 33
    const
      Go = 20
      goPlus = Go + 2
    doAssert goPlus == 22
  Idle -- Go --> Busy
  Busy -- Pause --> Hold
  Hold -- Resume --> Busy
  Busy -- Finish --> Done
  Idle -- Cancel --> Done
  Busy -- Cancel --> Done
  if lockHold:
    ambient Hold, {}
  else:
    Hold -- Cancel --> Done
  # Regression: inner per-state `ambient` structurally identical to top-level
  # machine-wide `ambient` (`ambient Cancel, Reset`) must NOT be dropped by `n == c.ambientLine`.
  if lockHold:
    let Hold2 = Hold
    ambient Hold2, {}
  triggers Idle, Go
  triggers Busy, {Pause, Finish}
  triggers Hold, Resume

machine shadowAmbientLine(overrideIdle: bool):
  initial Idle
  final Done
  ambient A, B
  Idle -- Go --> Busy
  Busy -- Finish --> Done
  Busy -- {A, B} --> Done
  if overrideIdle:
    let A = Idle
    ambient A, B
    Idle -- B --> Done
  else:
    Idle -- {A, B} --> Done
  triggers Idle, Go
  triggers Busy, Finish

# The letter case of a directive head does not matter. Each `Group` below
# must put its name in scope, also inside control flow and inside `when`.
machine groupHeadFixed:
  initial A / {Boot}
  final Done
  effects Boot, In, Out
  Group outer = {A, B}
  outer.entry / {In}
  outer.exit / {Out}
  A -- Go --> B
  B -- Go --> Done
  triggers A, Go
  triggers B, Go

machine groupHeadParam(wide: bool):
  initial A / {Boot}
  final Done
  effects Boot, In, Out, Note
  ambient Reset
  Group outer = {A, B, C}
  outer.entry / {In}
  A -- Go --> B
  B -- Go --> C
  C -- Go --> Done
  A -- Reset --> A
  triggers A, Go
  triggers B, Go
  triggers C, Go
  if wide:
    Group inner = {B, C}
    inner.entry / {Note}
    inner.exit / {Out}
    ambient inner, {}
  else:
    B -- Reset --> A
  when true:
    GROUP last = {C}
    last.exit / {Note}
    ambient last, {}

suite "FsmMachine declaration macro":
  test "fixed machine generates pure 4-param types without Unreported":
    check:
      DoorMachine is FsmMachine[DoorState, DoorTrigger, DoorGuard, DoorEffect]
      PlainMachine is FsmMachine[PlainState, PlainTrigger, FsmNoGuard, FsmNoEffect]
      DoorTrigger.low == DoorTrigger.Open # No synthetic Unreported!
      door.startEffects == {DoorEffect.Init}
      door.groups.len == 1
      door.groups[0].name == "secured"
      door.groups[0].states == secured
      door.groups[0].entries == {DoorEffect.LightOn}
      door.groups[0].exits == {DoorEffect.LightOff}

  test "fixed machine with guard constraints verifies without dead fallback":
    check:
      tiered.verify().len == 0
      tiered.exclusives.len == 1
      tiered.exhaustives.len == 1
      tiered.implications.len == 1

  test "parameterized machine builds and verifies across all configurations":
    check ConfigurableMachine is
      FsmMachine[ConfigurableState, ConfigurableTrigger, ConfigurableGuard, ConfigurableEffect]
    for cache in [false, true]:
      for retry in [false, true]:
        let m = configurable(cache, retry)
        check m.verify().len == 0
        check (ConfigurableState.Cache in m.reachable()) == cache
        check (ConfigurableState.Backoff in m.reachable()) == retry

  test "parameterized machine supports for-loop variables in arrows":
    for extra in [false, true]:
      let m = looped(extra)
      check:
        m.verify().len == 0
        m.transitions(LoopedState.Idle).len == 2

  test "parameterized machine supports hoisted const aliases, conditional groups, single start effect, empty effect set, tuple loops, and hygiene":
    for flag in [false, true]:
      let m = fancy(flag)
      check:
        m.verify().len == 0
        m.startEffects == {FancyEffect.Boot}
        m.final == {FancyState.Done}
        m.groups.len == 1
        m.groups[0].name == "zone"
        m.groups[0].states == (if flag: {FancyState.Wait} else: {FancyState.Run})
        # Loop variables `s`/`t` must NOT pollute FancyState or FancyTrigger!
        ord(FancyState.high) == 3
        ord(FancyTrigger.high) == 2

  test "empty effect set without effects line and local trigger/guard/group hygiene":
    check:
      noFxEmpty is FsmMachine[NoFxEmptyState, NoFxEmptyTrigger, FsmNoGuard, FsmNoEffect]
      noFxEmpty.verify().len == 0

    for flag in [false, true]:
      let m = localVarsAndGroups(flag)
      check:
        m.verify().len == 0
        # Local `ts` and `g` must not pollute trigger/guard enums!
        ord(LocalVarsAndGroupsTrigger.high) == 1
        ord(LocalVarsAndGroupsGuard.high) == 1
        m.groups.len >= 2

  test "bare single effect after /, single-name const alias, and when-scoped locals in machine":
    let m = bareAndWhen(true)
    check:
      m.verify().len == 0
      m.final == {BareAndWhenState.Done}
      m.entryEffects(BareAndWhenState.Done) == {BareAndWhenEffect.Mark}
      m.transitions(BareAndWhenState.Idle)[0].effects == {BareAndWhenEffect.Mark}

  test "parameterized machine supports set expressions with aliases, array literals, lowercase oneof, real const, and shadowed groups":
    for flag in [false, true]:
      let m = setExprAndOneof(flag)
      check:
        m.verify().len == 0
        m.final == {SetExprAndOneofState.Done, SetExprAndOneofState.Failed}
        m.groups.len == 1
        m.groups[0].states == {SetExprAndOneofState.Wait, SetExprAndOneofState.Run}
        m.groups[0].entries == {SetExprAndOneofEffect.Open}
        m.entryEffects(SetExprAndOneofState.Run) == {SetExprAndOneofEffect.Mark}
        m.exitEffects(SetExprAndOneofState.Wait) == {SetExprAndOneofEffect.Mark}
        m.entryEffects(SetExprAndOneofState.Wait) ==
          (if flag: {SetExprAndOneofEffect.Mark, SetExprAndOneofEffect.Open}
           else: {SetExprAndOneofEffect.Mark})
        m.exclusives.len == 1
        m.exhaustives.len == 1

  test "chained `/` works on initial, state/group entry & exit, and parameterized dynamic effect expressions":
    let mTrue = chainedSlash(true)
    let mFalse = chainedSlash(false)
    check:
      mTrue.verify().len == 0
      mFalse.verify().len == 0
      mTrue.startEffects == {ChainedSlashEffect.Mark, ChainedSlashEffect.Open}
      mTrue.groups[0].entries == {ChainedSlashEffect.Mark, ChainedSlashEffect.Open}
      mTrue.groups[0].exits == {ChainedSlashEffect.Mark, ChainedSlashEffect.Open}
      mTrue.entryEffects(ChainedSlashState.Busy) == {ChainedSlashEffect.Mark, ChainedSlashEffect.Open}
      mTrue.exitEffects(ChainedSlashState.Busy) == {ChainedSlashEffect.Mark, ChainedSlashEffect.Open}
      mTrue.transitions(ChainedSlashState.Idle)[0].effects == {ChainedSlashEffect.Mark}
      mFalse.transitions(ChainedSlashState.Idle)[0].effects == {ChainedSlashEffect.Open}
      mTrue.transitions(ChainedSlashState.Busy)[0].effects == {ChainedSlashEffect.Open}

  test "machine supports per-state ambient overrides and sequential let/const shadowing":
    # Regression 1: `machine` previously accepted only machine-wide `ambient` despite
    # README and `build`/`addText` documenting per-state ambient overrides (`ambient S, {}`).
    # Regression 2: in parameterized `machine`, multi-def `let`/`var`/`const` blocks
    # previously qualified every definition against the outer scope instead of shadowing
    # sequentially, mis-qualifying `nextVal = Idle + 1` as `State.Idle + 1`.
    check:
      perStateAmbientFixed.verify().len == 0
      perStateAmbientFixed.ambientOf(PerStateAmbientFixedState.Idle) ==
        {PerStateAmbientFixedTrigger.Cancel, PerStateAmbientFixedTrigger.Reset}
      perStateAmbientFixed.ambientOf(PerStateAmbientFixedState.Busy) ==
        {PerStateAmbientFixedTrigger.Cancel}
      perStateAmbientFixed.ambientOf(PerStateAmbientFixedState.Hold) == {}
      perStateAmbientFixed.isAmbientDeclared(PerStateAmbientFixedState.Hold)

    let locked = perStateAmbientParam(true)
    let open = perStateAmbientParam(false)
    let over = shadowAmbientLine(true)
    let plain = shadowAmbientLine(false)
    check:
      locked.verify().len == 0
      open.verify().len == 0
      locked.ambientOf(PerStateAmbientParamState.Hold) == {}
      open.ambientOf(PerStateAmbientParamState.Hold) == {PerStateAmbientParamTrigger.Cancel}
      over.verify().len == 0
      plain.verify().len == 0
      over.ambientOf(ShadowAmbientLineState.Idle) == {ShadowAmbientLineTrigger.B}
      plain.ambientOf(ShadowAmbientLineState.Idle) ==
        {ShadowAmbientLineTrigger.A, ShadowAmbientLineTrigger.B}

  test "a directive head in another letter case puts its group in scope":
    # Regression: the parser read `Group r = {...}` as a group, and the scope
    # trackers did not, so a later `r.entry / {...}` or `ambient r, {...}` took
    # `r` for a state and the state enum got a phantom state `r`.
    check:
      GroupHeadFixedState.high == GroupHeadFixedState.Done
      GroupHeadFixedState.high.ord == 2
      groupHeadFixed.groups.len == 1
      groupHeadFixed.groups[0].name == "outer"
      groupHeadFixed.groups[0].entries == {GroupHeadFixedEffect.In}
      groupHeadFixed.groups[0].exits == {GroupHeadFixedEffect.Out}
      groupHeadFixed.verify().len == 0

    type
      St = GroupHeadParamState
      Tr = GroupHeadParamTrigger
      Fx = GroupHeadParamEffect
    # A, B, C and Done: no state `inner`, `last` or `outer`.
    check St.high == St.Done
    check St.high.ord == 3

    let narrow = groupHeadParam(wide = false)
    check:
      narrow.groups.len == 2
      narrow.groups[0].name == "outer"
      narrow.groups[0].states == {St.A, St.B, St.C}
      narrow.groups[1].name == "last"
      narrow.groups[1].states == {St.C}
      narrow.groups[1].exits == {Fx.Note}
      narrow.ambientOf(St.B) == {Tr.Reset}
      narrow.ambientOf(St.C) == {}
      narrow.isAmbientDeclared(St.C)
      not narrow.isAmbientDeclared(St.B)

    let wide = groupHeadParam(wide = true)
    check:
      wide.groups.len == 3
      wide.groups[0].name == "outer"
      wide.groups[1].name == "inner"
      wide.groups[1].states == {St.B, St.C}
      wide.groups[1].entries == {Fx.Note}
      wide.groups[1].exits == {Fx.Out}
      wide.groups[2].name == "last"
      wide.ambientOf(St.A) == {Tr.Reset}
      wide.ambientOf(St.B) == {}
      wide.ambientOf(St.C) == {}

  test "private machines work in their module and export nothing":
    check:
      runHidden() == 1
      hiddenFindings(up = true, down = true) == 0
      hiddenArrow() == "Idle -- Go[!Ready] / {Log} --> Done"
      # The types, the constant, the group, the alias and the builder.
      not declared(HiddenState)
      not declared(HiddenTrigger)
      not declared(HiddenGuard)
      not declared(HiddenEffect)
      not declared(HiddenMachine)
      not declared(hidden)
      not declared(busy)
      not declared(stoppers)
      not declared(HiddenBuilderState)
      not declared(HiddenBuilderTrigger)
      not declared(HiddenBuilderMachine)
      not declared(hiddenBuilder)
      not declared(private_machines.hidden)
      not declared(private_machines.`--`)
      declared(private_machines.runHidden)
    # The builder is `unchecked`, so it gives the machine with the finding.
    check hiddenFindings(up = true, down = false) == 1

  test "a private machine can stand in a local scope":
    machine private inner:
      initial Idle
      final Done
      effects Log
      group busy = {Run}
      busy.entry / {Log}
      Idle -- Go[Ready] --> Run
      Idle -- Go[!Ready] --> Done
      Run -- Stop --> Done
      triggers Idle, Go
      triggers Run, Stop
    machine private chosen(fast: bool):
      initial Off
      final On
      if fast:
        Off -- Push --> On
        triggers Off, Push
      else:
        Off -- {Push, Hold} --> On
        triggers Off, {Push, Hold}
    check:
      inner.verify().len == 0
      inner.groups[0].states == busy
      chosen(true).transitions(ChosenState.Off)[0].triggers == {Push}
      chosen(false).transitions(ChosenState.Off)[0].triggers == {Push, Hold}

  test "`private` and `unchecked` are still names for a machine":
    machine private unchecked:
      initial Off
      final On
      Off -- Push --> On
      triggers Off, Push
    check unchecked.verify().len == 0
    check:
      PrivateMachine is FsmMachine[PrivateState, PrivateTrigger, FsmNoGuard, FsmNoEffect]
      private.initial == PrivateState.Off
