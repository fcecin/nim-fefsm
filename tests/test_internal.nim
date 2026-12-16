## Tests for internal transitions across `step`, `verify`, `render`, and `driver`.

import std/[strutils, unittest]
import fefsm
when not defined(fefsmNoChronos):
  import fefsm/fsm_driver

machine poller:
  initial Idle
  final Done
  effects EnterReg, ExitReg, EnterAsk, ExitAsk, Ping

  region active = {Asking}
  active.entry / {EnterReg}
  active.exit / {ExitReg}
  Asking.entry / {EnterAsk}
  Asking.exit / {ExitAsk}

  Idle -- Go --> Asking
  Asking -- Tick / {Ping}
  Asking -- Finish --> Done

  triggers Idle, Go
  triggers Asking, {Tick, Finish}

type Ctx = ref object
  state: PollerState
  log: seq[string]
  ticks: int

when defined(fefsmNoChronos):
  implement poller(c: Ctx):
    effect EnterReg = c.log.add("enterReg")
    effect ExitReg = c.log.add("exitReg")
    effect EnterAsk = c.log.add("enterAsk")
    effect ExitAsk = c.log.add("exitAsk")
    effect Ping = c.log.add("ping")
else:
  drive poller(c: Ctx):
    effect EnterReg = c.log.add("enterReg")
    effect ExitReg = c.log.add("exitReg")
    effect EnterAsk = c.log.add("enterAsk")
    effect ExitAsk = c.log.add("exitAsk")
    effect Ping = c.log.add("ping")

    activity Asking:
      inc c.ticks
      await sleepAsync(ZeroDuration)
      if c.ticks < 3:
        return Tick
      return Finish

suite "Internal transitions":
  test "internal transition runs only transition effects and skips state and region effects":
    let c = Ctx(state: poller.initial)
    discard poller.step(c, c.state, Go)
    check c.log == @["enterReg", "enterAsk"]
    c.log.setLen(0)
    let f = poller.step(c, c.state, Tick)
    check:
      f.handled
      f.transition.internal
      c.state == Asking
      c.log == @["ping"]
    c.log.setLen(0)
    discard poller.step(c, c.state, Finish)
    check c.log == @["exitAsk", "exitReg"]

  test "internal transition prints without head and appears inside Mermaid state box":
    check:
      "Asking -- Tick / {Ping}" in $poller
      "Asking -- Tick / {Ping} -->" notin $poller
      "Tick / Ping" in poller.toMermaid()

  when not defined(fefsmNoChronos):
    test "driver keeps visit open across internal transitions and restarts activity":
      let c = Ctx()
      let d = newPoller(c)
      d.start(Go)
      waitFor d.waitFinal().wait(2.seconds)
      check:
        d.state == Done
        c.ticks == 3
        c.log == @["enterReg", "enterAsk", "ping", "ping", "exitAsk", "exitReg"]
