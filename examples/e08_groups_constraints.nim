## Demonstrates laminar nested groups, guard constraints (`oneOf`, `implies`),
## and a stack-allocated `var` value context with `implement`.

import fefsm

machine checkout:
  initial Cart
  final {Done, Cancelled}
  ambient Cancel
  guards Standard, Express, Vip
  effects OpenSession, CloseSession, StartAuth, EndAuth, ShipFast, ShipRegular

  oneOf {Standard, Express}
  implies Vip, Express

  group session = {Auth, Active, Reauth}
  group authFlow = {Auth, Reauth}
  session.entry / {OpenSession}
  session.exit / {CloseSession}
  authFlow.entry / {StartAuth}
  authFlow.exit / {EndAuth}

  {Cart, Auth, Active, Reauth} -- Cancel --> Cancelled
  Cart -- Begin --> Auth
  Auth -- Verified --> Active
  Active -- Refresh --> Reauth
  Reauth -- Verified --> Active
  Active -- Pay[Vip] / {ShipFast} --> Done
  Active -- Pay[Express] / {ShipFast} --> Done
  Active -- Pay[Standard] / {ShipRegular} --> Done

  triggers Cart, Begin
  triggers Auth, Verified
  triggers Active, {Refresh, Pay}
  triggers Reauth, Verified

type Checkout = object ## Value context on the stack (only `tier` and `log` use the heap).
  state: CheckoutState
  tier: string
  vip: bool
  log: seq[string]

implement checkout(c: var Checkout):
  guard Standard = c.tier == "standard"
  guard Express = c.tier == "express"
  guard Vip = c.vip
  effect OpenSession = c.log.add("open-session")
  effect CloseSession = c.log.add("close-session")
  effect StartAuth = c.log.add("start-auth")
  effect EndAuth = c.log.add("end-auth")
  effect ShipFast = c.log.add("ship-fast")
  effect ShipRegular = c.log.add("ship-regular")

when isMainModule:
  var order = Checkout(state: checkout.initial, tier: "express", vip: true)
  for ev in [Begin, Verified, Refresh, Verified, Pay]:
    let before = order.log.len
    let fired = checkout.step(order, order.state, ev)
    echo fired, " => ", order.log[before ..^ 1]
  echo "final state: ", order.state
  echo checkout.toMermaid(showAmbient = false)
