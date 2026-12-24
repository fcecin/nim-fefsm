## Equivalence proof between `examples/e05_delivery.nim` and the reference
## `delivery_machine.nim` configuration, plus round-trip printing and policy
## diff detection.

import std/[options, strutils, unittest]
import fefsm
import ../examples/e05_delivery as example
from ./delivery/delivery_machine import nil

let pr = delivery_machine
  .deliveryMachine(
    delivery_machine.AnonymityLevel.None,
    {delivery_machine.DeliveryState.Relay, delivery_machine.DeliveryState.Lightpush},
    resend = true,
  )
  .get()

const printed = $example.send

template withText(text: static string): SendMachine =
  ## The text holds the whole machine, so the initial state here is any state.
  var m = SendMachine.init(initial = SendState.high)
  m.addText(text)
  m

func viewHidingMarkAdmitted(): FsmNameView =
  ## `e05_delivery.nim` models `MarkAdmitted` explicitly on the `Admitted` arrow
  ## rather than hiding it in an observer callback.
  FsmNameView(
    effect: proc(name: string): string {.noSideEffect, gcsafe, raises: [].} =
      if name == "MarkAdmitted": "" else: name,
  )

suite "Example delivery send machine":
  test "matches reference PR 4791 machine under strict equivalence":
    check equivalent(example.send, pr, viewHidingMarkAdmitted(), strict = true)

  test "without the view, MarkAdmitted tells the example from the reference (L15C-01)":
    let found = compare(example.send, pr, strict = true)
    check:
      not found.equal
      not found.invalid
      "MarkAdmitted" in found.message

  test "passes runtime verification with zero findings":
    check verify(example.send).len == 0

  test "round-trips through print and addText":
    let same = withText(printed)
    check:
      $same == $example.send
      equivalent(same, example.send, strict = true)

  test "policy change is caught by equivalence even when structure stays valid":
    let failing = withText(
      printed.replace(
        "StoreResend -- {StepRaised, Published, ZeroPeers, ProofRejected, ",
        "StoreResend -- ProofRejected --> NotPropagated\n" &
          "StoreResend -- {StepRaised, Published, ZeroPeers, ",
      )
    )
    let found = compare(failing, pr, viewHidingMarkAdmitted())
    check:
      $failing != printed
      verify(failing).len == 0
      not found.equal
      "ProofRejected" in found.message
      "Finish" in found.message
