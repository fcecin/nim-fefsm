## Decomposes the logos-delivery PR 4791
## (https://github.com/logos-messaging/logos-delivery/pull/4791) send machine
## into 4 independent machines (`round`, `retry`, `store`, `outcome`) connected
## by 9 wires, and proves via `compose` + `equivalent` that their composed
## product matches the monolithic reference machine across all 26
## configurations with zero findings.

import std/[options, sequtils, setutils, strutils, unittest]
import fefsm
import ./circuits
import ./delivery/delivery_machine as reference

type
  Event = enum
    Started
    Admitted
    OverBudget
    EphemeralDropped
    ProofNotReady
    ProofTransient
    ProofPermanent
    ProofBudgetExhausted
    ProofSizeUnknown
    Published
    ZeroPeers
    NoRelayPeers
    NoLightpushPeer
    ServiceNoRelayPeers
    ServiceBusy
    ServiceUnavailable
    ServiceError
    ProofRejected
    Rejected
    AttemptTimedOut
    StepRaised
    TooLargeForMix
    MixNotMounted
    MixUnavailable
    MixSelfHop
    MixNoExit
    MixWindowElapsed
    RetryTick
    WindowElapsed
    ParkedTooLong
    StoreReported
    StoreMissed
    StoreWindowElapsed
    Begin
    Expired
    Wait
    CheckStore

  Fact = enum
    NeedsAdmission
    Reliable
    CanResend
    InMixGrace
    CanRefreshProof

  RoundState = enum
    Initial
    Admission
    Relay
    Lightpush
    Mix
    RoundOver

  RoundOut = enum
    ReportQueued
    ReportPropagated
    ReportPropagatedOverMix
    ReportMixFallback
    RefreshProof
    ToRetry
    ToStore
    ToPropagated
    ToMixDelivered
    ToFailed

  RetryState = enum
    RetryIdle
    NextRoundRetry

  StoreState = enum
    StoreIdle
    AwaitingStore
    StoreResend

  StoreEffect = enum
    EndStored
    EndNotStored
    StartStoreWait

  Ending = enum
    EndStoredTrig
    EndMixDeliveredTrig
    EndPropagatedTrig
    EndNotStoredTrig
    EndNotPropagatedTrig

  OutcomeState = enum
    Pending
    Stored
    MixDelivered
    Propagated
    NotStored
    NotPropagated

  OutcomeEffect = enum
    ReportStoreTimeout
    ReportSent
    ReportSentOverMix
    ReportNotStored
    ReportFailed
    Finish

  RoundMachine = FsmMachine[RoundState, Event, Fact, RoundOut]
  RetryMachine = FsmMachine[RetryState, Event, FsmNoGuard, Event]
  StoreMachine = FsmMachine[StoreState, Event, Fact, StoreEffect]
  OutcomeMachine = FsmMachine[OutcomeState, Ending, FsmNoGuard, OutcomeEffect]

notation(RoundState, Event, Fact, RoundOut)
notation(RetryState, Event, FsmNoGuard, Event)
notation(StoreState, Event, Fact, StoreEffect)
notation(OutcomeState, Ending, FsmNoGuard, OutcomeEffect)

static:
  doAssert OutcomeEffect.high == OutcomeEffect.Finish

const
  RetryableServiceTriggers =
    {ZeroPeers, ServiceNoRelayPeers, ServiceBusy, ServiceUnavailable, ServiceError}
  MixUnusableTriggers = {MixNotMounted, MixUnavailable, MixSelfHop, MixNoExit}
  LightpushTriggers =
    RetryableServiceTriggers + {Published, ProofRejected, Rejected, StepRaised}
  StoreResendTriggers = LightpushTriggers + {NoLightpushPeer, AttemptTimedOut}
  AdmissionFailures = {EphemeralDropped, ProofPermanent, ProofBudgetExhausted}
  SizeCheckFailures = {ProofSizeUnknown, TooLargeForMix}
  AdmissionTriggers =
    AdmissionFailures + {
      Admitted, OverBudget, ProofNotReady, ProofTransient, StepRaised
    }
  RelayTriggers = {
    Published, ZeroPeers, NoRelayPeers, ProofRejected, Rejected, StepRaised,
    WindowElapsed,
  }
  MixTriggers =
    LightpushTriggers + MixUnusableTriggers + {TooLargeForMix, WindowElapsed}

func referenceOf(transports: set[RoundState]): set[reference.DeliveryState] =
  for transport in transports:
    result.incl(parseEnum[reference.DeliveryState]($transport))

func chainOf(
    level: AnonymityLevel, transports: set[RoundState]
): Option[seq[RoundState]] =
  let found = reference.deliveryChain(level, referenceOf(transports))
  if found.isNone():
    return none(seq[RoundState])
  some(found.get().mapIt(parseEnum[RoundState]($it)))

func localTriggers(level: AnonymityLevel, state: RoundState): set[Event] =
  case state
  of Initial: {Started}
  of Admission:
    if level == AnonymityLevel.Required:
      AdmissionTriggers + SizeCheckFailures + {Started}
    else:
      AdmissionTriggers + {Started}
  of Relay: RelayTriggers + {Started}
  of Lightpush: LightpushTriggers + {NoLightpushPeer, WindowElapsed, Started}
  of Mix:
    if level == AnonymityLevel.Preferred:
      MixTriggers + {MixWindowElapsed, Started}
    else:
      MixTriggers + {Started}
  of RoundOver: {}

func roundMachine(
    level: AnonymityLevel, transports: set[RoundState]
): Option[RoundMachine] =
  let found = chainOf(level, transports)
  if found.isNone():
    return none(RoundMachine)
  let chain = found.get()
  let used = chain.toSet()
  let plain = used - {Mix}
  let starts = {Initial, Admission} + used
  var round = RoundMachine.init(initial = Initial)

  round.add starts -- Started[NeedsAdmission] --> Admission
  round.add starts -- Started --> chain[0]
  round.add RoundOver -- Begin[NeedsAdmission] --> Admission
  round.add RoundOver -- Begin --> chain[0]
  round.add RoundOver -- Expired / {ToFailed} --> RoundOver
  round.add Admission -- Admitted --> chain[0]
  round.add Admission -- OverBudget / {ReportQueued, ToRetry} --> RoundOver
  round.add Admission -- {ProofNotReady, ProofTransient, StepRaised} / {ToRetry} -->
    RoundOver
  if level == AnonymityLevel.Required:
    round.add Admission -- (AdmissionFailures + SizeCheckFailures) / {ToFailed} -->
      RoundOver
  else:
    round.add Admission -- AdmissionFailures / {ToFailed} --> RoundOver

  round.add plain -- Published[Reliable] / {ReportPropagated, ToStore} --> RoundOver
  round.add plain -- Published / {ReportPropagated, ToPropagated} --> RoundOver
  round.add used -- ProofRejected[CanRefreshProof] / {RefreshProof, ToRetry} -->
    RoundOver
  round.add used -- ProofRejected / {ToFailed} --> RoundOver
  round.add used -- {Rejected, WindowElapsed} / {ToFailed} --> RoundOver
  round.add used -- StepRaised / {ToRetry} --> RoundOver
  if Relay in used:
    if Lightpush in used:
      round.add Relay -- {ZeroPeers, NoRelayPeers} --> Lightpush
    else:
      round.add Relay -- {ZeroPeers, NoRelayPeers} / {ToFailed} --> RoundOver
  if Lightpush in used:
    round.add Lightpush -- (RetryableServiceTriggers + {NoLightpushPeer}) / {ToRetry} -->
      RoundOver
  if Mix in used:
    round.add Mix -- Published[Reliable] / {ReportPropagatedOverMix, ToMixDelivered} -->
      RoundOver
    round.add Mix -- Published / {ReportPropagatedOverMix, ToPropagated} --> RoundOver
    round.add Mix -- RetryableServiceTriggers / {ToRetry} --> RoundOver
    if level == AnonymityLevel.Preferred:
      round.add Mix --
        (MixUnusableTriggers + {TooLargeForMix, MixWindowElapsed}) / {ReportMixFallback} -->
        chain[1]
    else:
      round.add Mix -- {TooLargeForMix, MixNotMounted} / {ToFailed} --> RoundOver
      round.add Mix -- (MixUnusableTriggers - {MixNotMounted})[InMixGrace] / {ToRetry} -->
        RoundOver
      round.add Mix -- (MixUnusableTriggers - {MixNotMounted}) / {ToFailed} --> RoundOver

  for state in {Initial, Admission} + used:
    round.setTriggers(state, localTriggers(level, state))
  some(round)

const retry = RetryMachine.build(initial = RetryIdle):
  RetryIdle -- Wait --> NextRoundRetry
  NextRoundRetry -- {Started, RetryTick} / {Begin} --> RetryIdle
  NextRoundRetry -- {WindowElapsed, ParkedTooLong} / {Expired} --> RetryIdle

func storeMachine(resend: bool): StoreMachine =
  let waits = if resend: {AwaitingStore, StoreResend} else: {AwaitingStore}
  result = StoreMachine.build(initial = StoreIdle):
    StoreIdle -- CheckStore --> AwaitingStore
    waits -- Started --> AwaitingStore
    waits -- StoreReported / {EndStored} --> StoreIdle
    waits -- StoreWindowElapsed / {EndNotStored} --> StoreIdle
    if resend:
      AwaitingStore -- StoreMissed[CanResend] --> StoreResend
      StoreResend -- StoreResendTriggers --> AwaitingStore
    AwaitingStore -- StoreMissed --> AwaitingStore
  result.addGroup("waiting", waits, entries = {StartStoreWait})
  result.setTriggers(
    AwaitingStore, {Started, StoreReported, StoreMissed, StoreWindowElapsed}
  )
  if resend:
    result.setTriggers(
      StoreResend, StoreResendTriggers + {Started, StoreReported, StoreWindowElapsed}
    )

const outcome = OutcomeMachine.build(
  initial = Pending,
  final = {Stored, MixDelivered, Propagated, NotStored, NotPropagated},
):
  Pending -- EndStoredTrig --> Stored
  Pending -- EndMixDeliveredTrig --> MixDelivered
  Pending -- EndPropagatedTrig --> Propagated
  Pending -- EndNotStoredTrig / {ReportStoreTimeout} --> NotStored
  Pending -- EndNotPropagatedTrig --> NotPropagated
  Stored.entry / {ReportSent, Finish}
  MixDelivered.entry / {ReportSentOverMix, Finish}
  Propagated.entry / {Finish}
  NotStored.entry / {ReportNotStored, Finish}
  NotPropagated.entry / {ReportFailed, Finish}

func sendTask(round: RoundMachine, store: StoreMachine): FsmCircuit =
  result = circuitOf(
    ["round", "retry", "store", "outcome"],
    [toModel(round), toModel(retry), toModel(store), toModel(outcome)],
  )
  result.wire(0, round, ToRetry, 1, retry, Wait)
  result.wire(0, round, ToStore, 2, store, CheckStore)
  result.wire(0, round, ToPropagated, 3, outcome, EndPropagatedTrig)
  result.wire(0, round, ToMixDelivered, 3, outcome, EndMixDeliveredTrig)
  result.wire(0, round, ToFailed, 3, outcome, EndNotPropagatedTrig)
  result.wire(1, retry, Begin, 0, round, Begin)
  result.wire(1, retry, Expired, 0, round, Expired)
  result.wire(2, store, EndStored, 3, outcome, EndStoredTrig)
  result.wire(2, store, EndNotStored, 3, outcome, EndNotStoredTrig)

func sendCircuit(
    level: AnonymityLevel, transports: set[RoundState], resend: bool
): Option[FsmCircuit] =
  let found = roundMachine(level, transports)
  if found.isNone():
    return none(FsmCircuit)
  some(sendTask(found.get(), storeMachine(resend)))

const referenceEffects = block:
  var names: seq[string]
  for effect in reference.Effect:
    names.add($effect)
  names

func referenceView(): FsmNameView =
  let parts = withoutParts()
  FsmNameView(
    trigger: parts.trigger,
    guard: parts.guard,
    effect: proc(name: string): string {.noSideEffect, gcsafe, raises: [].} =
      let effect = parts.effect(name)
      if effect in referenceEffects: effect else: "",
  )

func differenceFromReference(
    level: AnonymityLevel, transports: set[RoundState], resend: bool
): string =
  ## What tells the circuit from the reference machine, or `""`.
  let circuit = sendCircuit(level, transports, resend)
  let flat = deliveryMachine(level, referenceOf(transports), resend)
  if circuit.isNone() != flat.isNone():
    return "only one accepts this configuration"
  if circuit.isNone():
    return ""
  compare(toModel(compose(circuit.get())), toModel(flat.get()), referenceView()).message

const transportSets = [
  {Relay},
  {Lightpush},
  {Mix},
  {Relay, Lightpush},
  {Relay, Mix},
  {Lightpush, Mix},
  {Relay, Lightpush, Mix},
  {},
]

suite "Delivery send as a 4-machine composition":
  test "composed product matches reference PR 4791 across all 26 configurations":
    var taken = 0
    for level in AnonymityLevel:
      for transports in transportSets:
        for resend in [false, true]:
          checkpoint($level & " " & $transports & " resend=" & $resend)
          check differenceFromReference(level, transports, resend) == ""
          if sendCircuit(level, transports, resend).isSome():
            inc taken
    check taken == 26

  test "all 26 circuits have zero composition findings, zero traps, and verified parts":
    for level in AnonymityLevel:
      for transports in transportSets:
        for resend in [false, true]:
          let circuit = sendCircuit(level, transports, resend)
          if circuit.isNone():
            continue
          checkpoint($level & " " & $transports & " resend=" & $resend)
          let product = compose(circuit.get())
          check:
            product.findings.len == 0
            product.traps().len == 0
            roundMachine(level, transports).get().verify().len == 0
            retry.verify().len == 0
            storeMachine(resend).verify().len == 0
            outcome.verify().len == 0

  test "dropping a trigger in a part is caught by equivalence against reference":
    var round = roundMachine(AnonymityLevel.None, {Lightpush}).get()
    round.setTriggers(Lightpush, round.triggers(Lightpush) - {Started})
    let circuit = sendTask(round, storeMachine(true))
    let flat =
      deliveryMachine(AnonymityLevel.None, {DeliveryState.Lightpush}, true).get()
    let found = compare(toModel(compose(circuit)), toModel(flat), referenceView())
    check:
      not found.equal
      "accepted triggers differ" in found.message
