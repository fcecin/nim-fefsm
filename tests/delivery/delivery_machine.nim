## Reference port of the logos-delivery PR 4791
## (https://github.com/logos-messaging/logos-delivery/pull/4791) send state
## machine across all 26 configurations, using `fefsm`'s 4-parameter
## `FsmMachine` and `group` for the Store wait window.

{.push raises: [].}

import std/[options, sequtils, setutils]
import fefsm

type AnonymityLevel* {.pure.} = enum
  None
  Preferred
  Required

type
  DeliveryState* {.pure.} = enum
    Initial
    Admission
    Relay
    Lightpush
    Mix
    StoreResend
    NextRoundRetry
    AwaitingStore
    Stored
    MixDelivered
    Propagated
    NotStored
    NotPropagated

  Trigger* {.pure.} = enum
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

  Guard* {.pure.} = enum
    NeedsAdmission
    Reliable
    CanResend
    InMixGrace
    CanRefreshProof

  Effect* {.pure.} = enum
    ReportPropagated
    ReportPropagatedOverMix
    ReportQueued
    ReportMixFallback
    ReportStoreTimeout
    RefreshProof
    StartStoreWait
    ReportSent
    ReportSentOverMix
    ReportNotStored
    ReportFailed
    Finish ## Keep last so every other final-state effect runs before it.

  DeliveryEvent* = object
    trigger*: Trigger

  DeliveryMachine* = FsmMachine[DeliveryState, Trigger, Guard, Effect]

static:
  doAssert Effect.high == Effect.Finish

const
  StoreWaitStates* = {AwaitingStore, StoreResend}
  FinalStates = {Stored, MixDelivered, Propagated, NotStored, NotPropagated}
  PlainTransports* = {Relay, Lightpush}
  TransportSets* = [
    {Relay},
    {Lightpush},
    PlainTransports,
    {Mix},
    {Mix, Relay},
    {Mix, Lightpush},
    {Mix, Relay, Lightpush},
  ]

  RetryableServiceTriggers =
    {ZeroPeers, ServiceNoRelayPeers, ServiceBusy, ServiceUnavailable, ServiceError}
  MixUnusableTriggers* = {MixNotMounted, MixUnavailable, MixSelfHop, MixNoExit}
  LightpushTriggers* =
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

notation(DeliveryState, Trigger, Guard, Effect)

func init*(T: type DeliveryEvent, trigger: Trigger): T =
  T(trigger: trigger)

iterator configurations*(): (AnonymityLevel, set[DeliveryState], bool) =
  for level in AnonymityLevel:
    for transports in TransportSets:
      for resend in [false, true]:
        yield (level, transports, resend)

func finalEffects*(state: DeliveryState): set[Effect] =
  case state
  of Stored: {ReportSent, Finish}
  of MixDelivered: {ReportSentOverMix, Finish}
  of Propagated: {Finish}
  of NotStored: {ReportNotStored, Finish}
  of NotPropagated: {ReportFailed, Finish}
  of Initial, Admission, Relay, Lightpush, Mix, NextRoundRetry, AwaitingStore, StoreResend: {}

func deliveryChain*(
    level: AnonymityLevel, transports: set[DeliveryState]
): Option[seq[DeliveryState]] =
  var chain: seq[DeliveryState]
  if level != AnonymityLevel.None:
    if Mix notin transports:
      return none(seq[DeliveryState])
    chain.add(Mix)
  if level != AnonymityLevel.Required:
    chain.add([Relay, Lightpush].filterIt(it in transports))
  if level == AnonymityLevel.Preferred and chain.len == 1:
    return none(seq[DeliveryState])
  if chain.len == 0:
    return none(seq[DeliveryState])
  some(chain)

func localTriggers(level: AnonymityLevel, state: DeliveryState): set[Trigger] =
  case state
  of Initial:
    {Started}
  of Admission:
    if level == AnonymityLevel.Required:
      AdmissionTriggers + SizeCheckFailures
    else:
      AdmissionTriggers
  of Relay:
    RelayTriggers
  of Lightpush:
    LightpushTriggers + {NoLightpushPeer, WindowElapsed}
  of Mix:
    if level == AnonymityLevel.Preferred:
      MixTriggers + {MixWindowElapsed}
    else:
      MixTriggers
  of StoreResend:
    StoreResendTriggers + {StoreReported, StoreWindowElapsed}
  of NextRoundRetry:
    {RetryTick, WindowElapsed, ParkedTooLong}
  of AwaitingStore:
    {StoreReported, StoreMissed, StoreWindowElapsed}
  of FinalStates:
    {}

func deliveryMachine*(
    level: AnonymityLevel, transports: set[DeliveryState], resend: bool
): Option[DeliveryMachine] =
  let found = deliveryChain(level, transports)
  if found.isNone():
    return none(DeliveryMachine)
  let chain = found.get()
  let used = chain.toSet()
  let plain = used - {Mix}
  let starts = {Initial, Admission, NextRoundRetry} + used
  var final = {Propagated, NotPropagated}
  if Mix in used:
    final.incl(MixDelivered)
  if plain != {}:
    final = final + {Stored, NotStored}
  var m = DeliveryMachine.init(initial = Initial, final = final, ambient = {Started})

  m.add starts -- Started[NeedsAdmission] --> Admission
  m.add starts -- Started --> chain[0]
  m.add Admission -- Admitted --> chain[0]
  m.add Admission -- OverBudget / {ReportQueued} --> NextRoundRetry
  m.add Admission -- {ProofNotReady, ProofTransient, StepRaised} --> NextRoundRetry
  if level == AnonymityLevel.Required:
    m.add Admission -- (AdmissionFailures + SizeCheckFailures) --> NotPropagated
  else:
    m.add Admission -- AdmissionFailures --> NotPropagated

  m.add plain -- Published[Reliable] / {ReportPropagated} --> AwaitingStore
  m.add plain -- Published / {ReportPropagated} --> Propagated
  m.add used -- ProofRejected[CanRefreshProof] / {RefreshProof} --> NextRoundRetry
  m.add used -- ProofRejected --> NotPropagated
  m.add used -- {Rejected, WindowElapsed} --> NotPropagated
  m.add used -- StepRaised --> NextRoundRetry
  if Relay in used:
    m.add Relay -- {ZeroPeers, NoRelayPeers} -->
      (if Lightpush in used: Lightpush else: NotPropagated)
  if Lightpush in used:
    m.add Lightpush -- (RetryableServiceTriggers + {NoLightpushPeer}) --> NextRoundRetry
  if Mix in used:
    m.add Mix -- Published[Reliable] / {ReportPropagatedOverMix} --> MixDelivered
    m.add Mix -- Published / {ReportPropagatedOverMix} --> Propagated
    m.add Mix -- RetryableServiceTriggers --> NextRoundRetry
    if level == AnonymityLevel.Preferred:
      m.add Mix --
        (MixUnusableTriggers + {TooLargeForMix, MixWindowElapsed}) / {ReportMixFallback} -->
        chain[1]
    else:
      m.add Mix -- {TooLargeForMix, MixNotMounted} --> NotPropagated
      m.add Mix -- (MixUnusableTriggers - {MixNotMounted})[InMixGrace] --> NextRoundRetry
      m.add Mix -- (MixUnusableTriggers - {MixNotMounted}) --> NotPropagated

  m.add NextRoundRetry -- RetryTick[NeedsAdmission] --> Admission
  m.add NextRoundRetry -- RetryTick --> chain[0]
  m.add NextRoundRetry -- {WindowElapsed, ParkedTooLong} --> NotPropagated

  if plain != {}:
    let waits = if resend: StoreWaitStates else: {AwaitingStore}
    m.addGroup("waiting", waits, entries = {StartStoreWait})
    m.add waits -- Started --> AwaitingStore
    m.add waits -- StoreReported --> Stored
    m.add waits -- StoreWindowElapsed / {ReportStoreTimeout} --> NotStored
    if resend:
      m.add AwaitingStore -- StoreMissed[CanResend] --> StoreResend
      m.add StoreResend -- StoreResendTriggers --> AwaitingStore
    m.add AwaitingStore -- StoreMissed --> AwaitingStore

  var named: set[DeliveryState]
  for arrow in m.transitions:
    named = named + {arrow.source, arrow.target}
  for state in named:
    if state notin FinalStates:
      m.setTriggers(state, localTriggers(level, state))
    let fx = finalEffects(state)
    if fx != {}:
      m.add state.entry / fx
  some(m)
