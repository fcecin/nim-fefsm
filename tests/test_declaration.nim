## Tests for fixed and parameterized `machine` blocks.

import std/unittest
import fefsm

machine door:
  initial Closed / {Init}
  final Broken
  guards HasKey, Strong
  effects Init, Beep, LightOn, LightOff

  region secured = {Closed, Locked}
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
    region zone = {Wait}
    zone.entry / {Log}
  else:
    region zone = {Run}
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

machine localVarsAndRegions(flag: bool):
  initial Idle
  final Done
  guards G1, G2
  effects Mark

  # Forward region entry before top-level region declaration!
  topZone.entry / {Mark}

  if flag:
    region outer = laterAlias
    region inner = outer - {Run}
    inner.entry / {Mark}
  else:
    region single = Wait
    single.entry / {Mark}

  const laterAlias = {Wait, Run}
  region topZone = {Idle, Wait, Run}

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
  region active = onlyWait + Run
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
    # Local shadowing `region active` attaches state entry and works as transition target!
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
  region work = {Busy}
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
  region working = {Busy, Hold}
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
  region working = {Busy, Hold}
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

suite "FsmMachine declaration macro":
  test "fixed machine generates pure 4-param types without Unreported":
    check:
      DoorMachine is FsmMachine[DoorState, DoorTrigger, DoorGuard, DoorEffect]
      PlainMachine is FsmMachine[PlainState, PlainTrigger, FsmNoGuard, FsmNoEffect]
      DoorTrigger.low == DoorTrigger.Open # No synthetic Unreported!
      door.startEffects == {DoorEffect.Init}
      door.regions.len == 1
      door.regions[0].name == "secured"
      door.regions[0].states == secured
      door.regions[0].entries == {DoorEffect.LightOn}
      door.regions[0].exits == {DoorEffect.LightOff}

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

  test "parameterized machine supports hoisted const aliases, conditional regions, single start effect, empty effect set, tuple loops, and hygiene":
    for flag in [false, true]:
      let m = fancy(flag)
      check:
        m.verify().len == 0
        m.startEffects == {FancyEffect.Boot}
        m.final == {FancyState.Done}
        m.regions.len == 1
        m.regions[0].name == "zone"
        m.regions[0].states == (if flag: {FancyState.Wait} else: {FancyState.Run})
        # Loop variables `s`/`t` must NOT pollute FancyState or FancyTrigger!
        ord(FancyState.high) == 3
        ord(FancyTrigger.high) == 2

  test "empty effect set without effects line and local trigger/guard/region hygiene":
    check:
      noFxEmpty is FsmMachine[NoFxEmptyState, NoFxEmptyTrigger, FsmNoGuard, FsmNoEffect]
      noFxEmpty.verify().len == 0

    for flag in [false, true]:
      let m = localVarsAndRegions(flag)
      check:
        m.verify().len == 0
        # Local `ts` and `g` must not pollute trigger/guard enums!
        ord(LocalVarsAndRegionsTrigger.high) == 1
        ord(LocalVarsAndRegionsGuard.high) == 1
        m.regions.len >= 2

  test "bare single effect after /, single-name const alias, and when-scoped locals in machine":
    let m = bareAndWhen(true)
    check:
      m.verify().len == 0
      m.final == {BareAndWhenState.Done}
      m.entryEffects(BareAndWhenState.Done) == {BareAndWhenEffect.Mark}
      m.transitions(BareAndWhenState.Idle)[0].effects == {BareAndWhenEffect.Mark}

  test "parameterized machine supports set expressions with aliases, array literals, lowercase oneof, real const, and shadowed regions":
    for flag in [false, true]:
      let m = setExprAndOneof(flag)
      check:
        m.verify().len == 0
        m.final == {SetExprAndOneofState.Done, SetExprAndOneofState.Failed}
        m.regions.len == 1
        m.regions[0].states == {SetExprAndOneofState.Wait, SetExprAndOneofState.Run}
        m.regions[0].entries == {SetExprAndOneofEffect.Open}
        m.entryEffects(SetExprAndOneofState.Run) == {SetExprAndOneofEffect.Mark}
        m.exitEffects(SetExprAndOneofState.Wait) == {SetExprAndOneofEffect.Mark}
        m.entryEffects(SetExprAndOneofState.Wait) ==
          (if flag: {SetExprAndOneofEffect.Mark, SetExprAndOneofEffect.Open}
           else: {SetExprAndOneofEffect.Mark})
        m.exclusives.len == 1
        m.exhaustives.len == 1

  test "chained `/` works on initial, state/region entry & exit, and parameterized dynamic effect expressions":
    let mTrue = chainedSlash(true)
    let mFalse = chainedSlash(false)
    check:
      mTrue.verify().len == 0
      mFalse.verify().len == 0
      mTrue.startEffects == {ChainedSlashEffect.Mark, ChainedSlashEffect.Open}
      mTrue.regions[0].entries == {ChainedSlashEffect.Mark, ChainedSlashEffect.Open}
      mTrue.regions[0].exits == {ChainedSlashEffect.Mark, ChainedSlashEffect.Open}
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
