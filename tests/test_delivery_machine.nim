## Verification and policy tests for all 26 configurations of `delivery_machine`.

import std/[options, unittest]
import fefsm
import ./delivery/delivery_machine

proc machineOf(
    level: AnonymityLevel, transports: set[DeliveryState], resend = true
): DeliveryMachine =
  deliveryMachine(level, transports, resend).get()

const AllTransports = {DeliveryState.Mix, DeliveryState.Relay, DeliveryState.Lightpush}

type Shell = ref object
  facts: set[Guard]
  ran: seq[string]
  unhandled: seq[(DeliveryState, Trigger)]

proc holds(shell: Shell, guard: Guard, ev: DeliveryEvent): bool =
  guard in shell.facts

proc runEffect(shell: Shell, effect: Effect, ev: DeliveryEvent) =
  shell.ran.add($effect)

proc runEffect(shell: Shell, effect: Effect) =
  shell.ran.add($effect)

proc unhandled(shell: Shell, fromState: DeliveryState, ev: DeliveryEvent) =
  shell.unhandled.add((fromState, ev.trigger))

suite "Delivery machine (all 26 configurations)":
  test "all 26 valid configurations pass static verification with zero findings":
    var built = 0
    for (level, transports, resend) in configurations():
      let m = deliveryMachine(level, transports, resend)
      if m.isNone():
        continue
      inc built
      let findings = m.get().verify()
      checkpoint($level & " " & $transports & " resend=" & $resend & ": " & $findings)
      check findings.len == 0
    check built == 26

  test "invalid configurations are refused cleanly":
    for (level, transports, resend) in configurations():
      let refused =
        case level
        of AnonymityLevel.None:
          transports * PlainTransports == {}
        of AnonymityLevel.Preferred:
          DeliveryState.Mix notin transports or transports * PlainTransports == {}
        of AnonymityLevel.Required:
          DeliveryState.Mix notin transports
      check deliveryMachine(level, transports, resend).isNone() == refused

  test "reachability and trigger contracts match configuration settings":
    let required = machineOf(AnonymityLevel.Required, {DeliveryState.Mix})
    let preferred = machineOf(AnonymityLevel.Preferred, AllTransports)
    let sizeFailures = {Trigger.ProofSizeUnknown, Trigger.TooLargeForMix}
    check:
      Trigger.NoLightpushPeer notin preferred.triggers(DeliveryState.Mix)
      Trigger.NoLightpushPeer in preferred.triggers(DeliveryState.Lightpush)
      preferred.triggers(DeliveryState.Admission) * sizeFailures == {}
      sizeFailures <= required.triggers(DeliveryState.Admission)
      DeliveryState.AwaitingStore notin required.reachable()

  test "stepping through publish -> Store wait -> resend -> Stored runs StartStoreWait once via group":
    let m = machineOf(AnonymityLevel.None, PlainTransports, resend = true)
    let sh = Shell(facts: {Guard.Reliable, Guard.CanResend})
    var st = m.initial
    discard m.step(sh, st, DeliveryEvent.init(Trigger.Started))
    check st == DeliveryState.Relay
    discard m.step(sh, st, DeliveryEvent.init(Trigger.Published))
    check:
      st == DeliveryState.AwaitingStore
      sh.ran == @["ReportPropagated", "StartStoreWait"]

    # Resend stays inside `group waiting`: StartStoreWait must NOT fire again!
    sh.ran.setLen(0)
    discard m.step(sh, st, DeliveryEvent.init(Trigger.StoreMissed))
    check:
      st == DeliveryState.StoreResend
      sh.ran.len == 0

    discard m.step(sh, st, DeliveryEvent.init(Trigger.ProofRejected))
    check:
      st == DeliveryState.AwaitingStore
      sh.ran.len == 0

    discard m.step(sh, st, DeliveryEvent.init(Trigger.StoreReported))
    check:
      st == DeliveryState.Stored
      sh.ran == @["ReportSent", "Finish"]
