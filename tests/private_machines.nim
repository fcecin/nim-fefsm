## A module with private machines, for the tests of what `machine private`
## leaves out of the exports.

import fefsm

machine private hidden:
  initial Idle
  final Done
  effects Log
  group busy = {Run}
  const stoppers = {Stop, Halt}
  busy.entry / {Log}
  Idle -- Go[Ready] --> Run
  Idle -- Go[!Ready] --> Done
  Run -- stoppers --> Done
  triggers Idle, Go
  triggers Run, stoppers

machine private unchecked hiddenBuilder(up, down: bool):
  initial Off
  final Gone
  if up:
    Off -- Up --> Gone
  if down:
    Off -- Down --> Gone
  triggers Off, {Up, Down}

implement hidden(log: ref int):
  guard Ready = true
  effect Log = inc log[]

proc runHidden*(): int =
  ## Steps the private machine to its end, and returns how often it logged.
  let log = new int
  var state = hidden.initial
  hidden.start(log, state)
  discard hidden.step(log, state, Go)
  doAssert state == Run and state in busy
  discard hidden.step(log, state, Halt)
  doAssert hidden.isFinal(state)
  log[]

proc hiddenFindings*(up, down: bool): int =
  hiddenBuilder(up, down).verify().len

proc hiddenArrow*(): string =
  ## Raw arrows outside `machine` / `build` opt in with `useNotation`.
  useNotation(hidden)
  let arrows = HiddenState.Idle -- HiddenTrigger.Go[!HiddenGuard.Ready] / Log --> Done
  $arrows[0]
