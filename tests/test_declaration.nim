## Tests for fixed and parameterized `machine` blocks.

import std/[sequtils, strformat, sugar, unittest]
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

machine dynamicEffects(flag: bool):
  initial Idle / {Mark, Open}
  final Done
  effects Mark, Open
  group work = {Busy}
  work.entry / {Mark, Open}
  work.exit / {Open, Mark}
  Busy.entry / {Mark, Open}
  Busy.exit / {Open, Mark}
  Idle -- Go / (if flag: {Mark} else: {Open}) --> Busy
  Busy -- Finish / pickNamedFx(Mark = Open) --> Done
  triggers Idle, Go
  triggers Busy, Finish

machine signaller(loud: bool):
  initial Idle
  final Done
  effects Beep, Blink
  let signal = if loud: Beep else: Blink
  Idle -- Go / (if loud: Beep else: Blink) --> Busy
  Busy -- Ping / signal
  Busy -- Finish / {Blink, signal} --> Done
  triggers Idle, Go
  triggers Busy, {Ping, Finish}

type Vault {.used.} = object

machine computedNames(loud: bool):
  initial Idle
  final Done
  states Vault, Hall
  effects Mark, Open
  let flip = proc(Idle: bool): bool {.noSideEffect.} = not Idle
  Idle -- Go --> Vault
  Vault -- Pass --> Hall
  for st in [Vault, Hall]:
    st -- Finish / (if st == Vault: {Mark} else: {Open}) --> Done
  if flip(loud):
    Idle -- Skip --> Done
  else:
    Idle -- Skip --> Hall
  triggers Idle, {Go, Skip}
  triggers Vault, {Pass, Finish}
  triggers Hall, Finish

machine nestedRoutine(tries: int):
  initial Idle
  final Done
  effects Mark
  func mayRetry(n: int): bool =
    const most = 3
    n < most
  func flip(Idle: bool): bool = not Idle
  func atLeastZero(n: int): int =
    if n < 0:
      return # Ends only this nested routine (L8B-01).
    n
  let doubled = proc(n: int): int {.noSideEffect.} =
    let Mark = n + 1
    Mark * 2
  for i in 0 .. 1:
    if i == 0:
      break # Breaks only this loop (L8B-01).
  Idle -- Go / Mark --> Done
  if mayRetry(atLeastZero(tries)) and flip(false) and doubled(1) == 4:
    Idle -- Skip --> Done
    triggers Idle, {Go, Skip}
  else:
    triggers Idle, Go

# Locals shadowing top-level aliases and groups (L13B-01).
machine hiddenAliases(wide: bool):
  initial Idle
  final Done
  states Wait, Run
  effects Mark
  group active = {Wait, Run}
  const stops = {Halt}

  Idle -- Go --> Wait
  Wait -- Go --> Run
  Run -- Go --> Done
  if wide:
    for active in [Wait]: # One state shadowing group `active`.
      {active, Run} -- stops --> Done
    for stops in [Idle]: # One state shadowing trigger alias `stops`.
      stops -- Skip --> Done
    block:
      const active = {Wait} # Set shadowing group `active`.
      {active, Run}.entry / {Mark}
    block:
      let active = {Go, Halt} # Trigger set shadowing group `active`.
      triggers Wait, active
  else:
    active -- stops --> Idle
    Idle -- Skip --> Wait
    triggers Wait, {Go, Halt}

  triggers Idle, {Go, Skip}
  triggers Run, {Go, Halt}

# Condition-bound locals and pragma-block locals stay locals, not phantom states (L14B-01).
machine conditionLocals(fast: bool):
  initial Idle
  final Done
  states Quick, Slow
  if (let first = (if fast: Quick else: Slow); first != Idle):
    {.cast(noSideEffect).}:
      let via = first
    Idle -- Go --> via
    via -- Stop --> Done
    triggers via, Stop
  triggers Idle, Go

type Depot = object
  slots: int

# An object constructor keeps its type even when a state has the same name (L14B-02).
machine stocked(count: int):
  initial Idle
  final Done
  let depot = Depot(slots: count)
  Idle -- Go --> Depot
  Depot -- Leave --> Done
  if depot.slots > 1:
    Depot -- Again --> Depot
    triggers Depot, {Leave, Again}
  else:
    triggers Depot, Leave
  triggers Idle, Go

# A local bound in a condition below `.` stays a local, not a state (L15B-01).
machine dottedCondition(tries: int):
  initial Idle
  final Done
  states Quick, Slow
  if (let first = (if tries > 1: Slow else: Quick); first).ord > 0:
    Idle -- Go --> first
    first -- Stop --> Done
    triggers first, Stop
  triggers Idle, Go

# A local bound in the header of a `for` or left operand of `and` stays a local (L26B-01).
machine loopHeader(fast: bool):
  initial Idle
  final Done
  states Quick, Slow
  if (let Quick = 1; Quick > 0) and Quick < 2:
    discard
  for source in (let next = (if fast: Quick else: Slow); [Idle]):
    source -- Go --> next
    next -- Stop --> Done
    triggers next, Stop
  triggers Idle, Go

# A template with no parameter and a local of a `(;)` expression are names of the
# block for the lines after them, and no states of the machine (L27B-01).
machine statementLocals(fast: bool):
  initial Idle
  final Done
  states Quick, Slow
  let
    label = (let first = (if fast: Quick else: Slow); $first)
    sameFirst = first
  doAssert label.len > 0 and sameFirst == first
  template second: untyped = (if fast: Slow else: Quick)
  Idle -- Go --> first
  first -- Next --> second
  second -- Stop --> Done
  triggers Idle, Go
  triggers first, Next
  triggers second, Stop

# A top-level pragma block is not control flow; its group, aliases, and ambient hoist (L15B-02).
machine pragmaLevel(direct: bool):
  initial Idle
  effects Mark
  {.cast(noSideEffect).}:
    let skips = direct
    ambient Reset
    const
      both = {Idle, Busy}
      ends = {Done}
    group work = {Busy}
  final ends
  work.entry / {Mark}
  Idle -- Go --> Busy
  if skips:
    Idle -- Skip --> Done
    triggers Idle, {Go, Skip}
  else:
    triggers Idle, Go
  Busy -- Finish --> Done
  both -- Reset --> Done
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

# The type parameters of a nested routine, `=>` lambda parameters, local types,
# and `except ... as` bindings hide machine names (L18B-03).
machine genericHelper(wide: bool):
  initial Idle
  final Done
  states Wide
  func pick[Wide](yes: bool, first, second: Wide): Wide =
    if yes: first else: second
  let rest = [Wide, Done].filter(Wide => Wide != Done)
  doAssert rest.len == 1
  if true:
    type Wide = tuple[a: int]
    doAssert default(Wide).a == 0
  try:
    discard
  except ValueError as Wide:
    doAssert Wide.msg.len == 0
  let target = pick(wide, Wide, Done)
  Idle -- Go --> target
  triggers Idle, Go
  if wide:
    Wide -- Go --> Done
    triggers Wide, Go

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

  test "dynamic effect expressions and computed single effects work in parameterized machines (A03-01)":
    let mTrue = dynamicEffects(true)
    let mFalse = dynamicEffects(false)
    check:
      mTrue.verify().len == 0
      mFalse.verify().len == 0
      mTrue.startEffects == {DynamicEffectsEffect.Mark, DynamicEffectsEffect.Open}
      mTrue.groups[0].entries == {DynamicEffectsEffect.Mark, DynamicEffectsEffect.Open}
      mTrue.groups[0].exits == {DynamicEffectsEffect.Mark, DynamicEffectsEffect.Open}
      mTrue.entryEffects(DynamicEffectsState.Busy) == {DynamicEffectsEffect.Mark, DynamicEffectsEffect.Open}
      mTrue.exitEffects(DynamicEffectsState.Busy) == {DynamicEffectsEffect.Mark, DynamicEffectsEffect.Open}
      mTrue.transitions(DynamicEffectsState.Idle)[0].effects == {DynamicEffectsEffect.Mark}
      mFalse.transitions(DynamicEffectsState.Idle)[0].effects == {DynamicEffectsEffect.Open}
      mTrue.transitions(DynamicEffectsState.Busy)[0].effects == {DynamicEffectsEffect.Open}
    for loud in [false, true]:
      let m = signaller(loud)
      let signal = if loud: SignallerEffect.Beep else: SignallerEffect.Blink
      check:
        m.verify().len == 0
        m.transitions(SignallerState.Idle)[0].effects == {signal}
        m.transitions(SignallerState.Busy)[0].effects == {signal}
        m.transitions(SignallerState.Busy)[1].effects == {signal, SignallerEffect.Blink}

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

  test "computed effect qualifies states and lambda parameters shadow machine names (L6B-02)":
    for loud in [false, true]:
      let m = computedNames(loud)
      check:
        m.verify().len == 0
        m.transitions(ComputedNamesState.Vault)[1].effects == {ComputedNamesEffect.Mark}
        m.transitions(ComputedNamesState.Hall)[0].effects == {ComputedNamesEffect.Open}
        m.transitions(ComputedNamesState.Idle)[1].target ==
          (if loud: ComputedNamesState.Hall else: ComputedNamesState.Done)

  test "nested routines inside parameterized machines keep their own local scope (L7B-02)":
    for (tries, rows) in [(1, 2), (5, 1)]:
      let m = nestedRoutine(tries)
      check:
        m.verify().len == 0
        m.transitions(NestedRoutineState.Idle).len == rows
        m.transitions(NestedRoutineState.Idle)[0].effects == {NestedRoutineEffect.Mark}

  test "a local hiding a top-level alias works in set literals, arrows, and triggers (L13B-01)":
    type St = HiddenAliasesState
    for wide in [false, true]:
      let m = hiddenAliases(wide)
      check:
        m.verify().len == 0
        m.transitions(St.Idle)[1].target == (if wide: St.Done else: St.Wait)
        m.transitions(St.Wait)[1].target == (if wide: St.Done else: St.Idle)
        m.transitions(St.Run)[1].target == (if wide: St.Done else: St.Idle)
        (HiddenAliasesEffect.Mark in m.entryEffects(St.Run)) == wide

  test "a local bound in an `if` condition or pragma block is no state of the machine (L14B-01)":
    type St = ConditionLocalsState
    check St.high.ord == 3 # Idle, Quick, Slow, Done.
    for fast in [false, true]:
      let m = conditionLocals(fast)
      check:
        m.verify().len == 0
        m.transitions(St.Idle)[0].target == (if fast: St.Quick else: St.Slow)

  test "an object constructor keeps its type when a state has the same name (L14B-02)":
    for count in [1, 2]:
      let m = stocked(count)
      check:
        m.verify().len == 0
        m.transitions(StockedState.Idle)[0].target == StockedState.Depot
        m.transitions(StockedState.Depot).len == count

  test "a local bound in a condition below `.` is no state of the machine (L15B-01)":
    type St = DottedConditionState
    check St.high.ord == 3 # Idle, Quick, Slow, Done.
    for tries in [1, 2]:
      let m = dottedCondition(tries)
      check:
        m.verify().len == 0
        m.transitions(St.Idle)[0].target == (if tries > 1: St.Slow else: St.Quick)

  test "a pragma block at top level keeps its group, aliases, and ambient line (L15B-02)":
    type St = PragmaLevelState
    for direct in [false, true]:
      let m = pragmaLevel(direct)
      check:
        m.verify().len == 0
        m.final == {St.Done}
        m.ambient == {PragmaLevelTrigger.Reset}
        m.groups.len == 1 and m.groups[0].name == "work"
        m.groups[0].states == {St.Busy}
        m.groups[0].entries == {PragmaLevelEffect.Mark}
        m.transitions(St.Idle).len == (if direct: 3 else: 2)

  test "generic type params, `=>` lambdas, local types, and `except as` hide machine names (L18B-03)":
    type St = GenericHelperState
    for wide in [false, true]:
      let m = genericHelper(wide)
      check:
        m.verify().len == 0
        m.transitions(St.Idle)[0].target == (if wide: St.Wide else: St.Done)

  test "a local bound in a `for` header or left `and` operand is no state of the machine (L26B-01)":
    type St = LoopHeaderState
    check St.high.ord == 3 # Idle, Quick, Slow, Done.
    for fast in [false, true]:
      let m = loopHeader(fast)
      check:
        m.verify().len == 0
        m.transitions(St.Idle)[0].target == (if fast: St.Quick else: St.Slow)

  test "a nested template and a local of a `(;)` statement are no states of the machine (L27B-01)":
    type St = StatementLocalsState
    check St.high.ord == 3 # Idle, Quick, Slow, Done.
    for fast in [false, true]:
      let m = statementLocals(fast)
      check:
        m.verify().len == 0
        m.transitions(St.Idle)[0].target == (if fast: St.Quick else: St.Slow)
        m.transitions(St.Quick)[0].target == (if fast: St.Slow else: St.Done)

  test "single-line control-flow directives, local ambient target, OneOf, and advanced expressions (L33B1)":
    func pick[X](s: enum, v: X): X = v
    func getHandler[S](s: S): proc(x: int): int {.noSideEffect.} =
      proc(x: int): int {.noSideEffect.} = ord(s) + x
    func pair(a, b: int): int = a + b
    func f1(x: int): int = x + 1
    func f2(x: int): int = x + 2

    machine private adv(flag: bool):
      initial A
      states B
      final Done
      guards G1, G2
      effects Ping
      OneOf G1, G2
      {.cast(noSideEffect).}:
        const allActive = {A, B}
      {.cast(noSideEffect).}: triggers A, Go
      triggers B, Back
      if flag: triggers B, Back, Extra
      let s = B
      ambient A, Cancel
      ambient s, Cancel
      let e = Ping
      if (let a = (let Go = 1; Go); a > 0):
        let y = Go + 1
        discard y
      if (
        when true:
          let Go = 1
        Go > 0
      ):
        let z = Go + 1
        discard z
      func helper(): int =
        const (Go, Back) = (1, 2)
        const (sa, sb) = (A, B)
        Go + Back + ord(sa) + ord(sb)
      let _ = helper()
      let _ = A.pick[:int](1) + getHandler(A)(1) + (if flag: f1 else: f2)(1)
      let handlers = [A: f1, B: f2, Done: f1]
      let _ = handlers[A](1)
      block:
        let _ = ((let Go = 1; Go) == Go)
        let _ = pair((let Back = 2; Back), Back)
      A -- Go[G1] / (e) --> B
      A -- Go[G2] / (block: (let e2 = Ping; {e2})) --> B
      B -- Back / (e) --> Done
      if flag:
        B -- Extra --> Done
      {allActive} -- Cancel --> Done

    for flag in [false, true]:
      let m = adv(flag)
      check:
        m.verify().len == 0
        m.exclusives.len == 1 and m.exhaustives.len == 1
        (AdvTrigger.Extra in m.triggers(AdvState.B)) == flag
        AdvTrigger.Cancel in m.ambientOf(AdvState.B)

  test "parameterized expression hygiene, alias expansion, dynamic startEffects, empty sets, and non-value positions (L34B1-01..09)":
    proc useInt(x: int) =
      discard
    proc final(x: int): int =
      x
    func `--`(a, b: int): int =
      a - b
    type CustomErr = object of CatchableError

    machine private lex(extra: bool, s: bool):
      states B
      final Done
      effects Ping, Pong
      const myTrigs = {Go, Stop}
      let Go = true
      discard Go
      triggers A, myTrigs
      triggers B, Stop
      let extra = not extra
      let hasBonus = extra
      initial A / (if hasBonus: {Ping} else: {})
      useInt(
        block:
          const k = 2
          k
      )
      discard final 1
      let arr = [10, 20]
      let _ = 5 -- arr[0]
      let s = B
      ambient s, Cancel
      func pick(b: bool): LexEffect =
        if b: Ping else: Pong
      func isCustom(e: ref Exception): bool =
        e of CustomErr
      func helper(): int =
        result = 42
      let _ = isCustom(nil)
      let _ = helper()
      when defined(release):
        discard
      if true:
        const (src, dst) = (A, B)
        const srcUsed {.used.} = A
        src -- (myTrigs - {Stop}) / {Ping, pick(hasBonus)} --> dst
      A -- Stop / ({}) --> B
      {}.entry / {Ping}
      ({}).exit / {Pong}
      B -- Stop --> Done
      B -- Cancel --> Done

    let mTrue = lex(extra = true, s = false)
    let mFalse = lex(extra = false, s = true)
    check:
      mTrue.verify().len == 0
      mFalse.verify().len == 0
      mTrue.startEffects == {} # shadowed `let extra = not extra` evaluated `false`
      mFalse.startEffects == {LexEffect.Ping}
      LexTrigger.Go in mTrue.triggers(LexState.A)
      LexTrigger.Cancel in mTrue.ambientOf(LexState.B)

    # Empty trigger sets with guards/effects in `machine unchecked`.
    machine private unchecked emptyTrig(flag: bool):
      initial A
      states B
      effects Ping
      guards Ready
      triggers A, Go
      triggers B, Go
      A -- {} / {Ping} --> B
      A -- {}[Ready] --> B
      A -- Go --> B
      B -- Go --> A

    let em = emptyTrig(true)
    check em.transitions(EmptyTrigState.A).len == 3

    # Nested value-returning proc with state literally named `result` and `defined(release)`.
    machine private resMach(flag: bool):
      initial Idle
      states result
      triggers Idle, release
      triggers result, Done
      func calc(): int =
        result = 7
      func calcAuto(): auto =
        result = 9
      var chk = calc() + calcAuto()
      when defined(release):
        inc chk
      discard chk
      Idle -- release --> result
      result -- Done --> Idle

    check resMach(true).verify().len == 0

  test "backticked idents, pragmas, callStrLit, ambient collisions, intersections, when-groups, paren locals, sugar result, and objConstr scoping (L35B1-01..07, 10, 12)":
    type
      BoxCounter = object
        val: int
      TwoFields = object
        a, b: int
    proc `done=`(c: var BoxCounter, v: int) =
      c.val = v
    proc merge(a, b: int): int =
      a + b

    # L35B1-01, 02, 03, 10, 12
    machine private syntaxEdge(flag: bool):
      initial off
      states on, done, merge, fmt, result
      triggers off, go
      triggers on, go
      triggers done, go
      triggers merge, go
      triggers fmt, go
      triggers result, go

      {.push warnings: off.}
      let unusedFlag = flag
      {.pop.}
      var bc = BoxCounter()
      `done=`(bc, 1)
      let n = `merge`(1, 2)
      block:
        let `done` = 1
        let y = `done` + done
        discard y
      let label = fmt"flag={flag}"
      let fn = (x: int) -> int => (result = x + 1)
      let fnAuto = (x: int) -> auto => (result = x + 2)
      block:
        let p = TwoFields(a: (let off = 1; off), b: off)
        var arr = [0, 0]
        arr[(let on = 0; on)] = on
        discard (p, arr)
      discard (bc, n, label, fn(1), fnAuto(1))
      off -- go --> on
      on -- go --> done
      done -- go --> merge
      merge -- go --> fmt
      fmt -- go --> result
      result -- go --> off

    check syntaxEdge(true).verify().len == 0

    # L35B1-04: per-state `ambient Stop, Reset` matching machine-wide `ambient Stop, Reset`
    machine private ambDup(flag: bool):
      initial Idle
      states Busy
      triggers Idle, Go
      triggers Busy, Go
      ambient Stop, Reset
      Idle -- Go --> Busy
      Idle -- Stop --> Idle
      Idle -- Reset --> Idle
      Busy -- Go --> Idle
      Busy -- Reset --> Busy
      let Stop = Busy
      ambient Stop, Reset

    let am = ambDup(true)
    check:
      am.verify().len == 0
      am.ambientOf(AmbDupState.Busy) == {AmbDupTrigger.Reset}

    # L35B1-05: intersection alias in `ambient common, Stop`
    machine private ambInter:
      initial Idle
      states A, B
      triggers Idle, Go
      triggers A, Go
      triggers B, Go
      const s1 = {Idle, A}
      const s2 = {A, B}
      const common = s1 * s2
      ambient common, Stop
      Idle -- Go --> A
      A -- Go --> B
      A -- Stop --> Idle
      B -- Go --> Idle

    check:
      ambInter.verify().len == 0
      ambInter.ambientOf(AmbInterState.A) == {AmbInterTrigger.Stop}

    # L35B1-06 & L35B1-07: when-declared group in top-level `ambient g, Stop` + paren locals in sets
    machine private whenAmbParen(flag: bool):
      states A, B
      triggers Idle, Go
      triggers B, Go
      effects Ping
      when true:
        group g = {A}
      ambient g, Stop
      let s = A
      let e = Ping
      let t = Go
      triggers A, {(t)}
      initial Idle / {(e)}
      {(s), B} -- Go / {(e)} --> Idle
      A -- Stop --> B
      Idle -- Go --> A

    let wm = whenAmbParen(true)
    check:
      wm.verify().len == 0
      wm.startEffects == {WhenAmbParenEffect.Ping}
      WhenAmbParenTrigger.Stop in wm.ambientOf(WhenAmbParenState.A)

  test "parameterized local set/single lifting, top-level var triggers, FsmNoEffect start guard, and state-typed ambient param (L36B1-01..04)":
    # L36B1-01 & L36B1-02
    machine private setLift(flag: bool):
      initial A
      states B, C
      effects Ping
      const all = {A, B, C}
      let subset = {A, B}
      let tSingle = Go
      let sSingle = A
      if flag:
        group gSingle = sSingle
        group gMix = {subset, C}
      var cur = A
      triggers cur, {tSingle, Hop}
      cur = B
      triggers cur, {Go, Hop}
      triggers C, {tSingle, Hop}
      {subset, C} -- Go / {Ping} --> B
      let skip = B
      (all - skip) -- Hop --> C
      B -- Hop --> A
    let sl = setLift(true)
    check:
      sl.verify().len == 0
      sl.groups.len == 2

    # L36B1-03: parameterized initial startEffects enforces FsmNoEffect guard
    machine private unchecked badNoFx(flag: bool):
      initial Idle / (if flag: {FsmNoEffect.noEffect} else: {})
      final Done
      Idle -- Go --> Done
      triggers Idle, Go
    check badNoFx(false).verify().len == 0
    expect AssertionDefect:
      discard badNoFx(true)

    # L36B1-04: state-typed parameter in top-level per-state `ambient`
    machine private ambParam(target: AmbParamState, extra: set[AmbParamTrigger]):
      initial Idle
      states Active
      ambient target, extra
      Idle -- Go --> Active
      Active -- Go --> Idle
      Active -- Stop --> Idle
      triggers Idle, Go
      triggers Active, {Go, Stop}
    let ap = ambParam(AmbParamState.Active, {AmbParamTrigger.Stop})
    check:
      ap.verify().len == 0
      ap.ambientOf(AmbParamState.Active) == {AmbParamTrigger.Stop}

    machine private ambParamLit(target: AmbParamLitState):
      initial Idle
      states Active
      ambient target, Stop
      Idle -- Go --> Active
      Active -- Go --> Idle
      Active -- Stop --> Idle
      triggers Idle, Go
      triggers Active, Go
    let apl = ambParamLit(AmbParamLitState.Active)
    check:
      apl.verify().len == 0
      apl.ambientOf(AmbParamLitState.Active) == {AmbParamLitTrigger.Stop}
