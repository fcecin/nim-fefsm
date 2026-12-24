## Benchmark suite for `fefsm/fsm_driver`:
##   1. `post` latency on an internal transition (0 timers)
##   2. `post` latency on an external transition with 0, 1, and 4 state timers
##   3. Wired cascade throughput across chains of 2, 16, and 256 drivers
##      (each driver takes one step and one settle job per cascade; does not
##      exercise multi-step per-driver settle deduplication)
##   4. RAM footprint of 10,000 drivers for a 64-state machine:
##      per-driver `FsmMachine` copies vs one `FsmSharedMachine`
##   5. Exact heap allocations per `post` when built with `-d:nimAllocStats`

import std/[monotimes, strutils]
from std/times import inNanoseconds
import chronos
import fefsm, fefsm/fsm_driver

machine ping:
  initial A
  effects Pulse
  A -- Tick / Pulse
  A -- Swap --> B
  B -- Swap --> A
  triggers A, {Tick, Swap}
  triggers B, {Swap}

type PingCtx = ref object
  pulses: int

drive ping(c: PingCtx):
  effect Pulse = inc c.pulses

machine relay:
  initial Ready
  effects Forward
  Ready -- Go / Forward --> Ready
  triggers Ready, Go

type RelayCtx = ref object
  hops: int

drive relay(c: RelayCtx):
  effect Forward = inc c.hops

type
  BigState = enum
    BS0, BS1, BS2, BS3, BS4, BS5, BS6, BS7, BS8, BS9,
    BS10, BS11, BS12, BS13, BS14, BS15, BS16, BS17, BS18, BS19,
    BS20, BS21, BS22, BS23, BS24, BS25, BS26, BS27, BS28, BS29,
    BS30, BS31, BS32, BS33, BS34, BS35, BS36, BS37, BS38, BS39,
    BS40, BS41, BS42, BS43, BS44, BS45, BS46, BS47, BS48, BS49,
    BS50, BS51, BS52, BS53, BS54, BS55, BS56, BS57, BS58, BS59,
    BS60, BS61, BS62, BS63
  BigTrigger = enum BT0
  BigMachine = FsmMachine[BigState, BigTrigger, FsmNoGuard, FsmNoEffect]
  BigCtx = ref object
    n: int

func makeBigMachine(): BigMachine =
  result = BigMachine.init(initial = BS0)
  for i in 0 ..< 64:
    let s = BigState(i)
    let next = BigState((i + 1) mod 64)
    result.addAt(
      [
        FsmTransition[BigState, BigTrigger, FsmNoGuard, FsmNoEffect](
          source: s, triggers: {BT0}, target: next
        )
      ],
      FsmCodeOrigin(file: "bench_driver.nim", line: i + 1),
    )
    result.setTriggers(s, {BT0})

proc fmtNs(ns: float): string =
  formatFloat(ns, ffDecimal, 1)

proc benchInternal() {.async.} =
  const N = 200_000
  let c = PingCtx()
  let d = newPing(c)
  d.start()
  # Warmup
  for _ in 0 ..< 1_000:
    d.post(Tick)
  var best = high(int64)
  for _ in 0 ..< 3:
    let start = getMonoTime()
    for _ in 0 ..< N:
      d.post(Tick)
    best = min(best, (getMonoTime() - start).inNanoseconds)
  when defined(nimAllocStats):
    let s0 = getAllocStats()
    for _ in 0 ..< 1_000:
      d.post(Tick)
    let s1 = getAllocStats()
    echo "post internal (1000 posts allocs): ", $(s1 - s0)
  echo "post internal (0 timers):       ", fmtNs(best.float / N.float), " ns/post"
  await d.close()

proc benchExternalTimers(timerCount: int) {.async.} =
  const N = 10_000
  let c = PingCtx()
  let d = newPing(c)
  for _ in 0 ..< timerCount:
    d.after({A, B}, 1.hours, Swap)
  d.start()
  for _ in 0 ..< 200:
    d.post(Swap)
  await sleepAsync(ZeroDuration)
  var best = high(int64)
  for _ in 0 ..< 3:
    let start = getMonoTime()
    for _ in 0 ..< N:
      d.post(Swap)
    best = min(best, (getMonoTime() - start).inNanoseconds)
    await sleepAsync(ZeroDuration)
  echo "post external (", timerCount, " timers):       ", fmtNs(best.float / N.float), " ns/post"
  await d.close()

proc benchCascade(chainLen: int) {.async.} =
  const Rounds = 5_000
  let sched = FsmScheduler.new(limit = max(512, chainLen + 8))
  let ctx = RelayCtx()
  var drivers: seq[RelayDriver]
  for _ in 0 ..< chainLen:
    drivers.add(newRelay(ctx, sched))
  for i in 0 ..< chainLen - 1:
    drivers[i].wire(Forward, drivers[i + 1], Go)
  sched.cascade do ():
    for d in drivers:
      d.start()
  for _ in 0 ..< 50:
    drivers[0].post(Go)
  var best = high(int64)
  for _ in 0 ..< 3:
    let start = getMonoTime()
    for _ in 0 ..< Rounds:
      drivers[0].post(Go)
    best = min(best, (getMonoTime() - start).inNanoseconds)
  let totalSteps = Rounds * chainLen
  echo "wired cascade (len=", align($chainLen, 3), "):       ",
    fmtNs(best.float / totalSteps.float), " ns/step (",
    fmtNs(best.float / Rounds.float), " ns/cascade)"
  for d in drivers:
    await d.close()

proc benchMemory10k() {.async.} =
  const Count = 10_000
  let big = makeBigMachine()
  let shared = newFsmSharedMachine(big)
  let sched = FsmScheduler.new()
  let ctx = BigCtx()

  # Measure 10,000 drivers sharing one FsmSharedMachine.
  GC_fullCollect()
  let memBeforeShared = getOccupiedMem()
  var sharedDrivers = newSeq[FsmDriver[BigState, BigTrigger, FsmNoGuard, FsmNoEffect, BigCtx, BigTrigger]](Count)
  for i in 0 ..< Count:
    sharedDrivers[i] = newFsmDriver(shared, ctx, BigTrigger, sched)
  let memShared = getOccupiedMem() - memBeforeShared
  for d in sharedDrivers:
    await d.close()
  sharedDrivers.setLen(0)

  # Measure 10,000 drivers each wrapping their own FsmMachine copy.
  GC_fullCollect()
  let memBeforeCopy = getOccupiedMem()
  var copyDrivers = newSeq[FsmDriver[BigState, BigTrigger, FsmNoGuard, FsmNoEffect, BigCtx, BigTrigger]](Count)
  for i in 0 ..< Count:
    copyDrivers[i] = newFsmDriver(big, ctx, BigTrigger, sched)
  let memCopy = getOccupiedMem() - memBeforeCopy
  for d in copyDrivers:
    await d.close()
  copyDrivers.setLen(0)

  echo "10k drivers (64 states, shared): ",
    formatFloat(memShared.float / (1024.0 * 1024.0), ffDecimal, 2), " MiB (",
    memShared div Count, " B/driver)"
  echo "10k drivers (64 states, copied): ",
    formatFloat(memCopy.float / (1024.0 * 1024.0), ffDecimal, 2), " MiB (",
    memCopy div Count, " B/driver)"

proc main() {.async.} =
  echo "=== bench_driver ==="
  await benchInternal()
  await benchExternalTimers(0)
  await benchExternalTimers(1)
  await benchExternalTimers(4)
  await benchCascade(2)
  await benchCascade(16)
  await benchCascade(256)
  await benchMemory10k()

waitFor main()
