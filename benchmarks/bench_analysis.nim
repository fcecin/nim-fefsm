## Benchmark suite for offline analysis (`verify`, `compare`, `compose`):
##   1. Typed `verify(FsmMachine)` vs erased `verify(toModel(m))` at runtime
##      AND compile time (Nim VM) for 4, 40, and 100 states (settling P01-08)
##   2. `compare` on coprime rings (255 vs 256 states) via Hopcroft-Karp union-find
##   3. `compose` + `verify` scaling across 4-part and 8-part circuits with
##      per-part `oneOf` guard constraints (`restrictedClauses`)
##   4. Product memory after `compose` with inline `FsmBits` (memory during
##      `verify` is not measured here)

import std/[monotimes, os, osproc, strutils, times]
import fefsm, fefsm/[fsm_composition, fsm_erasure]

# --- 1. Typed vs Erased verify (4, 40, 100 states) ------------------------------

type
  S4 = enum A0, A1, A2, A3
  S40 = enum
    B0, B1, B2, B3, B4, B5, B6, B7, B8, B9,
    B10, B11, B12, B13, B14, B15, B16, B17, B18, B19,
    B20, B21, B22, B23, B24, B25, B26, B27, B28, B29,
    B30, B31, B32, B33, B34, B35, B36, B37, B38, B39
  S100 = enum
    C0, C1, C2, C3, C4, C5, C6, C7, C8, C9,
    C10, C11, C12, C13, C14, C15, C16, C17, C18, C19,
    C20, C21, C22, C23, C24, C25, C26, C27, C28, C29,
    C30, C31, C32, C33, C34, C35, C36, C37, C38, C39,
    C40, C41, C42, C43, C44, C45, C46, C47, C48, C49,
    C50, C51, C52, C53, C54, C55, C56, C57, C58, C59,
    C60, C61, C62, C63, C64, C65, C66, C67, C68, C69,
    C70, C71, C72, C73, C74, C75, C76, C77, C78, C79,
    C80, C81, C82, C83, C84, C85, C86, C87, C88, C89,
    C90, C91, C92, C93, C94, C95, C96, C97, C98, C99
  ATrig = enum Next, Alt, Retry, Abort
  AGuard = enum G0, G1, G2, G3, G4, G5
  AEff = enum Fx0, Fx1

func makeSizedMachine[S: enum](): FsmMachine[S, ATrig, AGuard, AEff] =
  let last = S.high
  result = FsmMachine[S, ATrig, AGuard, AEff].init(initial = S.low, final = {last})
  result.addOneOf({G0, G1})
  result.addImplies(G2, G3)
  for s in S:
    if s == last:
      continue
    let next = S(ord(s) + 1)
    let back = if ord(s) > 0: S(ord(s) - 1) else: s
    result.addAt(
      [
        FsmTransition[S, ATrig, AGuard, AEff](
          source: s, triggers: {Next}, guards: {G0, G2}, effects: {Fx0}, target: next
        ),
        FsmTransition[S, ATrig, AGuard, AEff](
          source: s, triggers: {Next}, guards: {G0}, effects: {Fx1}, target: next
        ),
        FsmTransition[S, ATrig, AGuard, AEff](
          source: s, triggers: {Next}, guards: {G1}, target: next
        ),
        FsmTransition[S, ATrig, AGuard, AEff](
          source: s, triggers: {Alt}, guards: {G4, G5}, target: next
        ),
        FsmTransition[S, ATrig, AGuard, AEff](
          source: s, triggers: {Alt}, target: back
        ),
        FsmTransition[S, ATrig, AGuard, AEff](
          source: s, triggers: {Retry}, target: s
        ),
        FsmTransition[S, ATrig, AGuard, AEff](
          source: s, triggers: {Abort}, target: last
        ),
      ],
      FsmCodeOrigin(file: "bench_analysis.nim", line: ord(s) + 1),
    )
    result.setTriggers(s, {Next, Alt, Retry, Abort})

proc fmtMs(ns: float): string =
  formatFloat(ns / 1_000_000.0, ffDecimal, 3)

proc benchVerifySize[S: enum](label: string, iters: int) =
  let m = makeSizedMachine[S]()
  doAssert m.verify().len == 0
  doAssert verify(toModel(m)).len == 0

  var bestTyped = high(int64)
  for _ in 0 ..< 3:
    let t0 = getMonoTime()
    for _ in 0 ..< iters:
      doAssert m.verify().len == 0
    bestTyped = min(bestTyped, (getMonoTime() - t0).inNanoseconds)

  var bestErased = high(int64)
  for _ in 0 ..< 3:
    let t0 = getMonoTime()
    for _ in 0 ..< iters:
      doAssert verify(toModel(m)).len == 0
    bestErased = min(bestErased, (getMonoTime() - t0).inNanoseconds)

  let typedMs = bestTyped.float / iters.float
  let erasedMs = bestErased.float / iters.float
  echo "runtime verify ", alignLeft(label, 12), ": typed=", fmtMs(typedMs),
    " ms | toModel+erased=", fmtMs(erasedMs), " ms (ratio: ",
    formatFloat(erasedMs / max(1.0, typedMs), ffDecimal, 2), "x)"

proc benchVmVerify() =
  ## Measures Nim VM compile-time verification (`nim check`) on 4, 40, and 100 states
  ## for typed `verify(m)` vs erased `verify(toModel(m))`. Subtracts the 1-call compile
  ## time from the `reps`-call compile time so compiler startup, machine construction,
  ## and generic instantiation cancel out cleanly.
  let tmpDir = getTempDir() / "fefsm_bench_vm"
  createDir(tmpDir)
  let root = currentSourcePath().parentDir().parentDir()
  let header = """
import fefsm, fefsm/fsm_erasure
type
  S4 = enum A0, A1, A2, A3
  S40 = enum
    B0, B1, B2, B3, B4, B5, B6, B7, B8, B9,
    B10, B11, B12, B13, B14, B15, B16, B17, B18, B19,
    B20, B21, B22, B23, B24, B25, B26, B27, B28, B29,
    B30, B31, B32, B33, B34, B35, B36, B37, B38, B39
  S100 = enum
    C0, C1, C2, C3, C4, C5, C6, C7, C8, C9,
    C10, C11, C12, C13, C14, C15, C16, C17, C18, C19,
    C20, C21, C22, C23, C24, C25, C26, C27, C28, C29,
    C30, C31, C32, C33, C34, C35, C36, C37, C38, C39,
    C40, C41, C42, C43, C44, C45, C46, C47, C48, C49,
    C50, C51, C52, C53, C54, C55, C56, C57, C58, C59,
    C60, C61, C62, C63, C64, C65, C66, C67, C68, C69,
    C70, C71, C72, C73, C74, C75, C76, C77, C78, C79,
    C80, C81, C82, C83, C84, C85, C86, C87, C88, C89,
    C90, C91, C92, C93, C94, C95, C96, C97, C98, C99
  ATrig = enum Next, Alt, Retry, Abort
  AGuard = enum G0, G1, G2, G3, G4, G5
  AEff = enum Fx0, Fx1

func makeSized[S: enum](): FsmMachine[S, ATrig, AGuard, AEff] =
  let last = S.high
  result = FsmMachine[S, ATrig, AGuard, AEff].init(initial = S.low, final = {last})
  result.addOneOf({G0, G1})
  result.addImplies(G2, G3)
  for s in S:
    if s == last: continue
    let next = S(ord(s) + 1)
    let back = if ord(s) > 0: S(ord(s) - 1) else: s
    result.addAt([
      FsmTransition[S, ATrig, AGuard, AEff](source: s, triggers: {Next}, guards: {G0, G2}, effects: {Fx0}, target: next),
      FsmTransition[S, ATrig, AGuard, AEff](source: s, triggers: {Next}, guards: {G0}, effects: {Fx1}, target: next),
      FsmTransition[S, ATrig, AGuard, AEff](source: s, triggers: {Next}, guards: {G1}, target: next),
      FsmTransition[S, ATrig, AGuard, AEff](source: s, triggers: {Alt}, guards: {G4, G5}, target: next),
      FsmTransition[S, ATrig, AGuard, AEff](source: s, triggers: {Alt}, target: back),
      FsmTransition[S, ATrig, AGuard, AEff](source: s, triggers: {Retry}, target: s),
      FsmTransition[S, ATrig, AGuard, AEff](source: s, triggers: {Abort}, target: last),
    ], FsmCodeOrigin(file: "vm.nim", line: ord(s) + 1))
    result.setTriggers(s, {Next, Alt, Retry, Abort})
"""
  proc timeCheck(name, body: string): float =
    let file = tmpDir / (name & ".nim")
    writeFile(file, header & "\n" & body & "\n")
    var best = high(int64)
    for _ in 0 ..< 2:
      let t0 = getMonoTime()
      let (outp, code) = execCmdEx(
        "nim check --hints:off --path:" & quoteShell(root) & " " & quoteShell(file)
      )
      doAssert code == 0, outp
      best = min(best, (getMonoTime() - t0).inNanoseconds)
    best.float / 1_000_000.0

  func callsBody(ty, call: string, count: int): string =
    "static:\n  const m = makeSized[" & ty & "]()\n  for _ in 0 ..< " & $count &
      ": doAssert " & call & ".len == 0"

  proc perCall(name, ty, call: string, reps: int): float =
    let one = timeCheck(name & "_one_" & ty, callsBody(ty, call, 1))
    let all = timeCheck(name & "_all_" & ty, callsBody(ty, call, reps))
    max(0.01, (all - one) / float(reps - 1))

  for (label, ty, reps) in [("4 states", "S4", 200), ("40 states", "S40", 20), ("100 states", "S100", 8)]:
    let perTyped = perCall("typed", ty, "m.verify()", reps)
    let perErased = perCall("erased", ty, "verify(toModel(m))", reps)
    echo "VM compile     ", alignLeft(label, 12), ": typed=",
      formatFloat(perTyped, ffDecimal, 2), " ms/call | toModel+erased=",
      formatFloat(perErased, ffDecimal, 2), " ms/call (ratio ",
      formatFloat(perErased / perTyped, ffDecimal, 2), "x)"
  removeDir(tmpDir)

# --- 2. Compare coprime rings (255 vs 256 states) -------------------------------

func ringModel(n: int): FsmModel =
  result = FsmModel(
    states: newSeq[string](n),
    triggers: @["Tick"],
    effects: @["Beep"],
    initial: 0,
  )
  result.transitions.setLen(n)
  result.entries.setLen(n)
  result.exits.setLen(n)
  result.stateTriggers.setLen(n)
  result.ambient.setLen(n)
  for i in 0 ..< n:
    result.states[i] = "R" & $i
    result.stateTriggers[i] = toBits([0])
    result.declared.incl(i)
    result.transitions[i].add(
      FsmModelTransition(triggers: toBits([0]), target: (i + 1) mod n, effects: @[0])
    )

proc benchCompareRings() =
  let r255 = ringModel(255)
  let r256 = ringModel(256)
  var best = high(int64)
  for _ in 0 ..< 5:
    let t0 = getMonoTime()
    let r = compare(r255, r256)
    doAssert r.equal
    best = min(best, (getMonoTime() - t0).inNanoseconds)
  echo "compare rings (255 vs 256):    ", fmtMs(best.float), " ms"

# --- 3. Multi-part compose with per-part oneOf constraints + product memory -----

func oneOfPart(label: string): FsmModel =
  result = FsmModel(
    states: @["Idle", "Mid", "Done"],
    triggers: @["Go", "Finish"],
    guards: @[label & "A", label & "B"],
    effects: @["Next", "Alt"],
    initial: 0,
    final: toBits([2]),
    transitions: @[
      @[
        FsmModelTransition(triggers: toBits([0]), guards: @[0], effects: @[0], target: 1),
        FsmModelTransition(triggers: toBits([0]), guards: @[1], effects: @[0, 1], target: 2),
      ],
      @[
        FsmModelTransition(triggers: toBits([1]), target: 2),
      ],
      @[],
    ],
    entries: @[@[], @[], @[]],
    exits: @[@[], @[], @[]],
    stateTriggers: @[toBits([0]), toBits([1]), FsmBits()],
    ambient: @[FsmBits(), FsmBits(), FsmBits()],
    declared: toBits([0, 1]),
    exclusives: @[toBits([0, 1])],
    exhaustives: @[toBits([0, 1])],
  )

proc benchCompose(parts: int) =
  var net = initCircuit()
  for i in 0 ..< parts:
    net.addPart("p" & $i, oneOfPart("G" & $i))
  for i in 0 ..< parts - 1:
    net.wires.add(FsmWire(fromPart: i, effect: 0, toPart: i + 1, trigger: 0))
  var best = high(int64)
  var states = 0
  var productMem = 0
  for round in 0 ..< 3:
    GC_fullCollect()
    let mem0 = getOccupiedMem()
    let t0 = getMonoTime()
    let prod = compose(net)
    states = prod.stateNames.len
    let memMid = getOccupiedMem() - mem0
    let rep = verify(prod)
    doAssert rep.ok, $rep
    best = min(best, (getMonoTime() - t0).inNanoseconds)
    productMem = max(productMem, memMid)
  echo "compose+verify (", parts, " oneOf parts, ", states, " states): ",
    fmtMs(best.float), " ms (product mem ~", productMem div 1024, " KiB)"

proc main() =
  echo "=== bench_analysis ==="
  benchVerifySize[S4]("4 states", 2000)
  benchVerifySize[S40]("40 states", 200)
  benchVerifySize[S100]("100 states", 50)
  benchVmVerify()
  benchCompareRings()
  benchCompose(4)
  benchCompose(8)

main()
