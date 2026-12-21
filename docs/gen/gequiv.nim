## Site data for the equivalence lab: 7 variants of the turnstile compared via
## `equivalent` and `compare`.

import ./[extract, dump]

declarationsOf("../../examples/e01_turnstile.nim")

machine gate:
  initial Shut
  effects Alarm, Thanks
  Shut -- Coin / {Thanks} --> Open
  Shut -- Push / {Alarm} --> Shut
  Open -- Coin / {Thanks} --> Open
  Open -- Push --> Shut
  triggers Shut, {Coin, Push}
  triggers Open, {Coin, Push}

machine merged:
  initial Locked
  effects Alarm, Thanks
  {Locked, Unlocked} -- Coin / {Thanks} --> Unlocked
  Locked -- Push / {Alarm} --> Locked
  Unlocked -- Push --> Locked
  triggers Locked, {Coin, Push}
  triggers Unlocked, {Coin, Push}

machine paid:
  initial Locked
  effects Alarm, Thanks
  Locked -- Coin / {Thanks} --> Unlocked
  Locked -- Push / {Alarm} --> Locked
  Unlocked -- Coin / {Thanks} --> Paid
  Paid -- Coin / {Thanks} --> Paid
  {Unlocked, Paid} -- Push --> Locked
  triggers Locked, {Coin, Push}
  triggers Unlocked, {Coin, Push}
  triggers Paid, {Coin, Push}

machine silent:
  initial Locked
  effects Alarm, Thanks
  Locked -- Coin / {Thanks} --> Unlocked
  Locked -- Push --> Locked
  Unlocked -- Coin / {Thanks} --> Unlocked
  Unlocked -- Push --> Locked
  triggers Locked, {Coin, Push}
  triggers Unlocked, {Coin, Push}

machine leaky:
  initial Locked
  effects Alarm, Thanks
  Locked -- Coin / {Thanks} --> Unlocked
  Locked -- Push / {Alarm} --> Unlocked
  Unlocked -- Coin / {Thanks} --> Unlocked
  Unlocked -- Push --> Locked
  triggers Locked, {Coin, Push}
  triggers Unlocked, {Coin, Push}

machine picky:
  initial Locked
  effects Alarm, Thanks
  Locked -- Coin / {Thanks} --> Unlocked
  Locked -- Push / {Alarm} --> Locked
  Unlocked -- Push --> Locked
  triggers Locked, {Coin, Push}
  triggers Unlocked, {Push}

machine eager:
  initial Locked / {Thanks}
  effects Alarm, Thanks
  Locked -- Coin / {Thanks} --> Unlocked
  Locked -- Push / {Alarm} --> Locked
  Unlocked -- Coin / {Thanks} --> Unlocked
  Unlocked -- Push --> Locked
  triggers Locked, {Coin, Push}
  triggers Unlocked, {Coin, Push}

proc add(d: Docs) =
  var answers = newJObject()
  template variant(name: string, m: untyped, same: bool) =
    d.addMachine(name, m)
    let answer = compare(turnstile, m)
    doAssert answer.equal == same and equivalent(turnstile, m) == same,
      "compare(turnstile, " & name & ") gave " & answer.message
    answers[name] = (if answer.equal: newJNull() else: %answer.message)

  variant("gate", gate, same = true)
  variant("merged", merged, same = true)
  variant("paid", paid, same = true)
  variant("silent", silent, same = false)
  variant("leaky", leaky, same = false)
  variant("picky", picky, same = false)
  variant("eager", eager, same = false)
  d.extra["equivalence"] = answers

when isMainModule:
  let d = newDocs()
  add(d)
  d.write("gequiv")
