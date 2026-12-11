## Site data for the equivalence lab: 7 variants of the turnstile compared via
## `equivalent`.

import std/options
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
  template compare(name: string, m: untyped, same: bool) =
    d.addMachine(name, m)
    let answer = equivalent(turnstile, m)
    doAssert answer.isNone == same,
      "equivalent(turnstile, " & name & ") gave " & $answer
    answers[name] = (if answer.isSome: %answer.get() else: newJNull())

  compare("gate", gate, same = true)
  compare("merged", merged, same = true)
  compare("paid", paid, same = true)
  compare("silent", silent, same = false)
  compare("leaky", leaky, same = false)
  compare("picky", picky, same = false)
  compare("eager", eager, same = false)
  d.extra["equivalence"] = answers

when isMainModule:
  let d = newDocs()
  add(d)
  d.write("gequiv")
