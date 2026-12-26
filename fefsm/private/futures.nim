## Timers and teardown of `chronos` futures for `fefsm/fsm_driver`. Nothing here
## knows a driver or a machine: a driver gives a list of futures, a scheduler
## and a job.
##
## Invariants:
## * A list holds futures that are not finished, or that finished since the last
##   look. The owner removes the finished ones.
## * A timer posts its job when it completes and does nothing when it is
##   cancelled. The job decides if the event is still wanted.
## * No delay can overflow the clock of `chronos`. A delay or a deadline too far
##   away for it means "never".
## * No proc here raises. `waitEnding` waits as long as its caller says, and
##   `InfiniteDuration` is a wait with no end.

{.push raises: [].}

import chronos/[asyncloop, timer]
import ./scheduler

type
  FsmClockDomain* {.pure.} = enum
    ## Time domain for `FsmDriver` timers: `Monotonic` (default, pauses during
    ## OS suspend) or `Boottime` (advances across OS suspend / mobile Doze when
    ## supported by an injected `FsmClock`).
    Monotonic
    Boottime

  FsmClock* = ref object
    ## Optional injectable clock for `FsmDriver` and `FsmLiveCircuit`. When
    ## `nil` (or when either callback is `nil`), falls back to Chronos
    ## `Moment.now()` and `chronos.sleepAsync()`.
    now*: proc(domain: FsmClockDomain): Moment {.gcsafe, raises: [].}
    sleep*: proc(
      delay: Duration, domain: FsmClockDomain
    ): Future[void].Raising([CancelledError]) {.gcsafe, raises: [].}

proc clockNow*(
    clock: FsmClock, domain = FsmClockDomain.Monotonic
): Moment {.inline.} =
  if not system.isNil(clock) and not system.isNil(clock.now):
    clock.now(domain)
  else:
    Moment.now()

proc clockSleep*(
    clock: FsmClock, delay: Duration, domain = FsmClockDomain.Monotonic
): Future[void].Raising([CancelledError]) {.inline.} =
  if not system.isNil(clock) and not system.isNil(clock.sleep):
    clock.sleep(delay, domain)
  else:
    sleepAsync(delay)

proc cancelFuture*(list: var seq[FutureBase], future: FutureBase) =
  ## Cancels `future`, and adds it to `list` when its teardown needs more time.
  if not future.finished():
    future.cancelSoon()
    if not future.finished():
      list.add(future)

const clockMargin = seconds(1)
  ## The clock moves between a check and `sleepAsync`, so a check of the end of
  ## the clock keeps this distance from it.

proc isOverflowSafeDelay(
    delay: Duration,
    clock: FsmClock = nil,
    domain = FsmClockDomain.Monotonic,
): bool {.inline.} =
  ## False when `delay` is infinite or adding `delay` to `clockNow` could
  ## overflow `int64` inside `chronos.sleepAsync` or an injected clock.
  if delay == InfiniteDuration:
    return false
  let maxSafe = Moment.high - clockNow(clock, domain) - clockMargin
  delay < maxSafe

proc startTimer*(
    timers: var seq[FutureBase],
    delay: Duration,
    scheduler: FsmScheduler,
    job: FsmSchedulerJob,
    onDrop: FsmSchedulerJob = nil,
    clock: FsmClock = nil,
    domain = FsmClockDomain.Monotonic,
) =
  ## Posts `job` to `scheduler` after `delay`, unless something cancels the
  ## timer in `timers` before that. An infinite delay starts no timer, and a
  ## negative one counts as zero.
  if not isOverflowSafeDelay(delay, clock, domain):
    return
  let timer = FutureBase(clockSleep(clock, max(ZeroDuration, delay), domain))
  timers.add(timer)
  timer.addCallback(
    proc(udata: pointer) {.gcsafe, raises: [].} =
      if timer.completed():
        scheduler.postExternal(job, onDrop)
  )

proc delayUntil*(
    moment: Moment,
    clock: FsmClock = nil,
    domain = FsmClockDomain.Monotonic,
): Duration =
  ## The delay from now to a deadline. A moment in the past gives zero. A moment
  ## at the end of the clock (`Moment.high`) means "never" and gives an
  ## infinite delay.
  if moment >= Moment.high - clockMargin:
    InfiniteDuration
  else:
    max(ZeroDuration, moment - clockNow(clock, domain))

proc graceLeft*(
    grace: Duration, since: Moment, clock: FsmClock = nil
): Duration =
  ## What is left of a `grace` window that began at `since`.
  ## An infinite grace stays infinite.
  if grace == InfiniteDuration:
    return InfiniteDuration
  let waited = clockNow(clock, FsmClockDomain.Monotonic) - since
  if grace <= waited: ZeroDuration else: grace - waited

proc waitEnding*(
    pending: seq[FutureBase], grace: Duration, clock: FsmClock = nil
): Future[void] {.async: (raises: []).} =
  ## Waits until each future of `pending` is finished, or until `grace` ends. It
  ## takes its callbacks off again, so a future that outlives the wait holds
  ## nothing of it.
  var unfinished: seq[FutureBase]
  for f in pending:
    if not f.finished():
      unfinished.add(f)
  if unfinished.len == 0:
    return
  if grace != InfiniteDuration and grace <= ZeroDuration:
    return
  let done =
    Future[void].Raising([]).init("fefsm.waitEnding", {FutureFlag.OwnCancelSchedule})
  proc endWait() {.gcsafe, raises: [].} =
    # The cancel callback holds `done`, so `done` lets go of it. This stands
    # before `complete`: a finished future takes no new cancel callback.
    if not done.finished():
      done.cancelCallback = nil
      done.complete()

  var remaining = unfinished.len
  proc onPending(udata: pointer) {.gcsafe, raises: [].} =
    dec remaining
    if remaining == 0:
      endWait()

  # Chronos timeout wrappers cancel the innermost child, then wait for
  # completion. Treat that signal as expiry and keep the no-raises contract.
  # Pin closure env on stack across `done.cancelCallback = nil` under --mm:arc.
  done.cancelCallback = proc(udata: pointer) {.gcsafe, raises: [].} =
    var keep: CallbackFunc = onPending
    endWait()
    keep = nil
  for f in unfinished:
    f.addCallback(onPending)
  var timer: Future[void].Raising([CancelledError]) = nil
  if isOverflowSafeDelay(grace, clock, FsmClockDomain.Monotonic):
    timer = clockSleep(clock, grace, FsmClockDomain.Monotonic)
    let base = FutureBase(timer)
    if base.finished():
      endWait()
    else:
      base.addCallback(proc(udata: pointer) {.gcsafe, raises: [].} = endWait())
  await done
  for f in unfinished:
    if not f.finished():
      f.removeCallback(onPending)
  if not timer.isNil and not timer.finished():
    timer.cancelSoon()
