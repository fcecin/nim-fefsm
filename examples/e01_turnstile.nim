## A turnstile: coins unlock the gate, pushes lock it again, and pushing a
## locked gate sounds the alarm.

import fefsm

# Compilation fails automatically if the machine has any structural defect.
machine turnstile:
  initial Locked
  effects Alarm, Thanks

  Locked -- Coin / {Thanks} --> Unlocked
  Locked -- Push / {Alarm} --> Locked
  Unlocked -- Coin / {Thanks} --> Unlocked
  Unlocked -- Push --> Locked

  triggers Locked, {Coin, Push}
  triggers Unlocked, {Coin, Push}

type Booth = ref object ## Context holding the state and coin count of one turnstile.
  gate: TurnstileState
  coins: int

implement turnstile(booth: Booth):
  effect Alarm = echo "  alarm"
  effect Thanks = inc booth.coins

let booth = Booth(gate: turnstile.initial)
for event in [Push, Coin, Push, Coin, Coin, Push]:
  echo turnstile.step(booth, booth.gate, event)
echo booth.gate, " with ", booth.coins, " coins"
echo turnstile.toMermaid()
