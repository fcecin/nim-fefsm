# Changelog

All notable changes to `fefsm` are documented in this file.

## 3.1.0 — 2026-12-26

An additive release for `fefsm/fsm_driver` adding an optional injectable clock
seam for deterministic simulation and `CLOCK_BOOTTIME` timers, native visit
entry timestamps on `FsmDriverSnapshot`, and an `--mm:arc` teardown fix. Core
`fefsm` is unchanged.

### Added

- **Injectable clock & time domains (`fefsm/fsm_driver`)**:
  - Added `FsmClockDomain` (`Monotonic`, `Boottime`) and `FsmClock` (`now`,
    `sleep`) re-exported from `fefsm/fsm_driver`.
  - Added optional `clock: FsmClock = nil` parameter to both `newFsmDriver`
    overloads and `drive`-generated constructors (`clock` is now in `drive`'s
    reserved context-name list), plus read-only `clock` accessors on
    `FsmDriver` and `FsmLiveCircuit`. When `nil`, drivers use Chronos
    `Moment.now()` and `sleepAsync()` as before.
  - Added optional `domain = FsmClockDomain.Monotonic` parameter to `after`,
    `at`, `afterGroup`, and `atGroup` so state and group timers can target
    `FsmClockDomain.Boottime` when backed by an injected clock.
  - `bindCircuit` verifies that all bound part drivers share the same `clock`
    instance (including all `nil`).
- **Native state-visit entry timestamp (`fefsm/fsm_driver`)**:
  - Added `visitOpenedAt*: Moment` and `hasVisitOpenedAt*: bool` to
    `FsmDriverSnapshot`. Stamped via the driver's monotonic clock when a state
    visit opens and preserved while cancelled activities from that visit are
    still ending (`endingActivities > 0`), allowing external SRE monitors to
    compute open-visit and stalled-teardown ages without wrapping driver hooks.

### Fixed

- Pinned the `onPending` closure environment on the stack across
  `done.cancelCallback = nil` in `waitEnding` (`fefsm/private/futures.nim`) for
  `--mm:arc` safety when an external cancellation fires `cancelCallback`.

## 3.0.0 — 2026-12-24

An architectural convergence release that simplifies the public surface, makes
offline verification and composition total, hardens live circuits and Chronos
SRE observability, and closes asymptotic and memory-density bottlenecks while
separating core `fefsm` (SemVer-frozen at 3.x) from the optional, evolving
`fefsm/fsm_driver` runtime.

### Breaking changes

**Scheduler & Livelock (`fefsm/fsm_driver`)**

- `cascade` is now a proc taking a synchronous closure:
  `proc cascade*(s: FsmScheduler, batch: proc() {.gcsafe, raises: [].})`.
  Write `sched.cascade do ():` instead of `sched.cascade:`. Recoverable
  exceptions, `await`, `break`, `continue`, and `?` early returns inside a
  cascade batch are now rejected at compile time (removing 150+ lines of fragile
  AST exit-rewriting). A bare `return` still compiles, but it ends only the
  batch: the code after the `cascade` call still runs.
- A livelock no longer auto-recovers half-executed drivers or auto-reopens their
  visits/activities. Instead, the scheduler drops queued events (`onDrop`),
  cancels queued starts, pauses every running driver that stepped in the failed
  cascade (`onPause` runs after all stepped drivers transition to `Paused`), and
  reports the incident to `onLivelock` with a new `FsmLivelock.refused: string`
  field (`"State -- Trigger"` or `""` for `Jobs`). The owner decides whether to
  `resume` or `close` each driver (`restore` takes a fresh driver only).

**Verified Live Circuits (`fefsm/fsm_composition`, `fefsm/fsm_driver`)**

- `bindCircuit` now requires a `FsmVerifiedCircuit` token produced by
  `verified(net)` (compile-time) or `verifyCircuit(net)` (runtime, raising
  `AssertionDefect` with all findings if verification fails; call
  `verify(compose(net))` first to inspect findings as a `FsmProductReport`),
  preventing accidental binding of unverified or defective circuits.
- `bindCircuit` returns a `FsmLiveCircuit[D]` handle whose methods
  `live.start()`, `await live.pause(grace)`, `live.resume()`, and
  `await live.close(grace)` replace the free `startCircuit` and `closeCircuit`
  helpers. `live.start()` starts `Fresh` parts and resumes `Paused`/restored
  parts in exact circuit order inside one cascade.
- Closed circuits (`open = false`) now reject state and group timers whose
  triggers are wired internally by the circuit (both at `bindCircuit` time and
  on subsequent `after`/`at`/`afterGroup`/`atGroup` calls).

**Verification, Composition & Equivalence**

- `verify` (typed and erased), `compose`, and `compare` are now **total** over
  valid machines and circuits. A circuit is valid when `checkCircuit(net)` is
  empty; a part whose guard constraints alone exceed `FsmMaxSatNodes` is an
  error there, and `compose` still raises for it:
  - Added `FsmFindingKind.TooManyGuards` and `FsmFindingKind.SatLimitExceeded`.
    When either occurs, `Unreachable`, `Trap`, and `DeadEnd` findings are
    omitted rather than emitting false positives.
  - Added `FsmCompositionKind.TooManyBranches` (capping guard-branch expansion in
    `compose` at 65,536 outcomes per cascade and total product transitions at
    `circuit.maxTransitions`, default `FsmMaxProductTransitions = 4_194_304`, to
    prevent combinatorial OOM blowups) and `FsmCompositionKind.TooManyGuards`.
  - Witness paths across all findings of a single `verify` or `compose` report
    share a `FsmMaxReportHops` (`1_048_576`) hop budget (`pathOmitted = true` in
    `verify`), preventing `O(S^2)` memory blowups on long product chains.
  - Removed `guardLimitProblem`, `targets`, `fixedTarget`, `traps(product)`, and
    `deadEnds(product)` (use `verify(product)` / `verify(m)`).
- `withoutParts(hidden, rename)` replaces the `PartScope` guard-name-collision
  workarounds with strict injectivity over used guards, per-state accepted
  triggers, and same-step non-hidden effects. Pass explicit `rename` entries
  when two parts share a guard name both use (with a constraint or without one)
  or emit two distinct same-named effects in one step; otherwise `compare`
  returns `invalid = true` and `equivalent` is `false`.
- `FsmProductLayout` and its ID-packing helpers moved to `fefsm/private/layout`.
- Removed `partsStepped`, `triggerPart`, and `guardPart` from `FsmModel` /
  `FsmModelTransition` and `FsmProduct` / `FsmProductTransition`. The names of a
  composed product give the part of each trigger and guard (`compose` names them
  `part.Name`, and part names cannot contain `.`); `partsStepped` has no
  replacement.
- Removed `sameNames()` from `fefsm/fsm_equivalence` (omit `view` or pass
  `FsmNameView()`).

**Core, Notation & Coverage**

- `FsmSharedMachine` and `newFsmSharedMachine` moved out of `fefsm/fsm_core`
  into `fefsm/fsm_driver` (removing `std/atomics` from core `fefsm`).
- Removed `M.buildVerified(...)` (use `verified(M.build(...))`), `transition()`,
  the three `accepted: set[T]` overloads of `resolve`/`step`, and `std/options`
  from `fsm_core`.
- Removed chained `/` effect syntax (`A -- T / E1 / E2 --> B`); write `/ {E1, E2}`
  so unordered set semantics are unambiguous. Bare single-effect `/ E1` remains.
- `machine` no longer declares arrow operators (`--`, `!`, `[]`, `/`, `entry`,
  `exit`), including in its own module. Standalone raw arrows outside `machine`,
  `build`, and `addText` require `useNotation(NameMachine)`.
- `FsmDriver.dropped`, `aborted`, and `invalidEvents` are now read-only `func`
  accessors (not mutable fields).
- Replaced `FsmCoverage.init`, `hitCount`, and `missedCount` with
  `initCoverage(m)` and `cover.report(m): FsmCoverageReport` (`rows`,
  `rowsComplete`, `rowsTouched`, `missed`).
- `implement` and `drive` now refuse, at compile time, a block whose machine type
  and context type a block of another module binds already (as well as a hooked
  `implement` or `drive` after a `drive` that binds no hooks—including
  `hooks external`—for the same types). Nim keeps one instance of `step`,
  `start`, and `newFsmDriver` for each set of types, so the second block ran the
  hooks of the first one. Give one block a context type of its own (or a
  `distinct` type), move the hooked block first, or write `hooks external` in `drive`.

### Migrating from 2.x to 3.0.0

Items in bold compile or behave differently at runtime; review them first.

| 2.x | 3.0.0 |
| --- | --- |
| **a bare `return` in a `cascade` block** | ends only the batch, not the enclosing proc: queued work runs, then execution continues after `cascade` (re-check the condition after the call) |
| **drivers continuing automatically after a livelock** | stepped drivers are `Paused` (`onPause` runs); inspect `FsmLivelock.refused` and call `resume` or `close` (`restore` takes a fresh driver only) |
| **timers firing wired triggers on a closed circuit (`open = false`)** | rejected by `bindCircuit` and `after`/`at`/`afterGroup`/`atGroup`; set `open = true` or remove the timer |
| **exhaustive `case finding.kind:` on `FsmFindingKind` or `FsmCompositionKind`** | handle `TooManyGuards` + `SatLimitExceeded` (`FsmFindingKind`) and `TooManyBranches` + `TooManyGuards` (`FsmCompositionKind`) |
| **`verify` / `compose` / `compare` hitting guard, SAT, or branch limits** | returns structured findings (`TooManyGuards`, `SatLimitExceeded`, `TooManyBranches`) or `invalid = true` instead of raising `AssertionDefect`. `compose` still raises for a part whose guard constraints alone exceed `FsmMaxSatNodes`; `checkCircuit(net)` lists it first |
| **`withoutParts()` with colliding used guards or same-step effects** | `compare` returns `invalid = true` and `equivalent` is `false`; pass `withoutParts(rename = @[("a.G", "AG"), ("b.G", "BG")])` |
| `sched.cascade:` | `sched.cascade do ():` |
| `net.bindCircuit(drivers); startCircuit(drivers); await closeCircuit(drivers)` | `const vc = verified(net); let live = vc.bindCircuit(drivers); live.start(); await live.close()` |
| `M.buildVerified(...):` | `verified(M.build(...) do: ...)` (inside a call, the block needs `do:`) |
| `A -- T / E1 / E2 --> B` | `A -- T / {E1, E2} --> B` |
| raw arrows (`m.add(A -- T[!G] --> B)`) in the module of a `machine` block | call `useNotation(NameMachine)` first |
| `m.transition(s, t, facts)` | `let rank = m.select(s, t, facts)`; read `m.transitions(s)[rank]` if `rank >= 0` |
| `resolve` / `step` with `accepted = {...}` | check `trigger in accepted` before calling `resolve` / `step` |
| `FsmProductLayout` from `fsm_composition` | read `product.partStates` and name tables on `FsmProduct` |
| `partsStepped`, `triggerPart`, `guardPart` on `FsmModel` / `FsmProduct` | read the part from the name, as in `"client.Submit"` of `model.triggers` and `"worker.Cached"` of `model.guards` (`partsStepped` has no replacement) |
| `sameNames()` from `fsm_equivalence` | omit `view` or pass `FsmNameView()` |
| `import fefsm` for `FsmSharedMachine` | `import fefsm/fsm_driver` |
| `FsmCoverage.init(m)`, `cover.hitCount(m)`, `cover.missedCount(m)` | `initCoverage(m)`, `let r = cover.report(m)` (`r.rowsComplete`, `r.rowsTouched`, `r.missed`) |
| `guardLimitProblem(model)`, `traps(product)`, `deadEnds(product)` | `verify(model)` / `verify(product)` |
| `m.targets(s, t)` / `m.fixedTarget(s, t)` | inspect `m.outcomes(s, t)` (unlike total `verify`, `outcomes`/`reachable`/`path` raise `AssertionDefect` at the guard and SAT limits) |
| `d.dropped = 0` | counters are read-only (`d.dropped`, `d.aborted`, `d.invalidEvents`, `d.unhandledEvents`, `d.skippedActivities`) |
| two modules that bind one machine type to one context type (or a hooked `implement`/`drive` after a `drive` that binds no hooks, including `hooks external`, for the same types) | refused at compile time; give one block a context type of its own (or a `distinct` type), place the hooked block first, or write `hooks external` in `drive` |

### Added

- **Driver SRE observability (`fefsm/fsm_driver`):** Read-only `d.unhandledEvents`
  and `d.skippedActivities` counters (and matching fields on `FsmDriverSnapshot`
  and `$snapshot`), plus `FsmLivelock.refused`.
- **`build` and `addText` without `notation`:** `M.build(...)` and `m.addText(...)`
  now work without calling `notation(...)` first.
- **Expanded benchmark suite (`nimble bench`):** Added subtracted `empty body`
  baseline, randomized `door`, real-world `delivery` (`Preferred`), and 50-state
  200-row 64-effect `wide` workloads in `benchmarks/bench_step.nim`, plus new
  `benchmarks/bench_driver.nim` and `benchmarks/bench_analysis.nim`.

### Changed & Performance

- **`O(S + E)` reverse-BFS** for `Trap` and `DeadEnd` in `verify` (was `O(S * E)`).
- **Single-pass `(state, trigger)` verification** with connected-component
  constraint filtering (`restrictedClauses`) and **prefix-pruned Gray-code**
  enumeration, allowing two-state 16-guard `implies` chains to verify at compile
  time within Nim's default 10M VM loop budget.
- **Iterative heap-stack DPLL solver** (lazily allocating only when an
  `exhaustive` clause branches, keeping zero heap allocations on unit-propagation
  paths) instead of recursion.
- **Bit-twiddling `setMembers`** (`countTrailingZeroBits`) in `fsm_core` and
  `FsmBits` (`inline0: uint64` + overflow `extra`), giving `O(effects fired)`
  effect dispatch on <=64-value enums and zero heap allocations for small bitsets.
- **Hopcroft-Karp union-find** in `compare` / `equivalent` (255 vs 256 coprime
  rings now complete in `< 1 ms` instead of exploring 65,280 pairs).
- **Bounded 2-row bit-packed LCS** in `diff` (capped at `2^30` line pairs /
  128 MiB with equal-suffix trimming and remove/add fallback), eliminating
  unbounded `O(N * M)` integer matrix allocations.
- **`sink` move in `toModel(product)` and `verify(product)`**, avoiding full
  product table duplication on rvalue calls like `verify(compose(net))`.
- **Flat `delays`/`deadlines` sequences** on `FsmDriver` (680 B/driver for 10k
  64-state shared drivers) and **per-driver settle deduplication** across cascades.
- **`handoffGrace` measured from activity cancellation** across rapid visits
  (reporting each stuck activity at most once instead of resetting the timer on
  every state transition).

### Fixed

- Compile-time rejection of hand-written 3-arg `runEffect`/`holds` whose event
  type does not match the event passed to `step` (preventing silent fallback to
  2-arg hooks).
- Dynamic/local single-effect expressions in parameterized `machine` blocks.
- `pauseFor` `try/finally` preserving unserved `pauseAt` requests if `onPause`
  raises a `Defect`.
- `withLiveCtx` reading `FsmLiveBox.value` for `ref` contexts inside `drive`.
- `mermaidEscaped` escaping `&` and `<` and joining multi-line state boxes with
  `\n`.
- `verify(FsmModel)` checking `Undeclared` against accepted triggers even when a
  hand-built model omits `declared`.
- Unhandled `FsmFiredTransition.transition.internal` initialized to `false` and
  self-aliasing safety in `addAt`.
- `examples/e06_driver.nim` counting attempts inside `ask()` instead of a timeout
  effect (so a slow `Sequential` handoff never consumes retry budget on skipped
  visits) and `examples/e05_delivery.nim` bounding `Admission` with a timeout and
  asserting `SendEffect.high == SendEffect.Finish`.

## 2.0.0 — 2026-12-21

A major release that removes synonyms, implicit rules and overlapping flags while adding
verified live circuits, structured observability, non-fatal livelock recovery and a
decomposed internal architecture. Each thing has one name and one form now.

### Breaking changes

**Driver**

- One lifecycle: `start` starts a fresh driver, `pause` keeps the state, `resume` goes
  on, `close` ends it permanently. `start` no longer resumes, and a call that does not
  fit the phase changes nothing (its event is dropped and counted).
- Only `start` runs the start transition, and only `resume` calls `onResume`. A `pause`
  before the scheduler ran one of them takes the call back: the driver is `Fresh` or
  `Paused` again, as it was, and no hook runs.
- `isRunning` is true in the phase `Running` only (false while `Starting` in a `cascade`
  block or hook until the scheduler runs the start).
- One hook for each lifecycle event, with the state: `onPause(state)`, `onResume(state)`
  and the new `onClose(state)`. `close` calls `onClose` and not `onPause`.
- Removed: `stop`, `stop(graceMs)`, `stopAt`, `beginStop`, `pruneEnding`, `onStop`,
  `onStopState`, `onResumeState`.
- `pauseAt` is always cancelled on a final driver, also when `state` is that final state.
- Timers name what they mean: `after` and `at` take states, `afterGroup` and `atGroup`
  take the name of a group. `afterRegion`, `atRegion` and the implicit group timers of
  `after name` and `at name` are gone, and `drive` rejects the old spelling.
- A group name that the machine does not have is always an error. For a machine type it
  raises in the constructor, also when only this configuration lacks the group.

**Scheduler**

- A livelock no longer raises `AssertionDefect`. The scheduler drops the queued events
  (routing them through `onDrop`), counts it in `livelocks`, calls `onLivelock` if set,
  and recovers the drivers automatically. Only a second livelock in the hook or in the
  recovery raises `AssertionDefect`.
- An activity whose own event began a livelock halts for the visit when it would run
  again in the same state, and at the latest after the second livelock in a row, so a
  prompt activity cannot restart the same livelock on every poll.
- An exception that leaves a `cascade` block takes the batch back: no start and no event
  of the block runs, and each driver that it started is `Fresh` or `Paused` again. That
  holds for a re-raised exception in a handler too. A `return`, `break` or `continue`
  runs the batch, also in a handler. The outermost block owns the batch.
- No `onPause` and no `onClose` runs for a step that a defect ends. A `close` in that
  step still releases the driver.
- `limit` is now a validating property (`s.limit = n` raises if `n <= 0`; `inc s.limit`
  and `FsmScheduler(limit: n)` no longer compile — use `FsmScheduler.new(limit = n)`).
- The module `fefsm/fsm_scheduler` is gone. `fefsm/fsm_driver` exports the scheduler.

**Machines**

- `region` is now `group`, and `FsmRegion`, `regions`, `addRegion`, `regionIndex`,
  `regionEntry` and `regionExit` follow it. A group cannot have the name of a state.
- `!Guard` is the one negation of a guard. `not Guard` stops the compiler.
- `build` and `addText` have one form for the effects of a group:
  `name.entry / {Effect}` and `name.exit / {Effect}`.
- A parameterized builder verifies its result in a debug build, and raises
  `AssertionDefect` on a finding. `machine unchecked name(params):` opts out.
- The macro `M.verified(...)` is now `M.buildVerified(...)`. `verified(machine)` stays.

**Analysis and text**

- `equivalent` returns a `bool`. `compare` returns the structured message and
  counterexample trace.
- `$`, `lines` and `diff` give the full machine contract by default (including
  `initial`, `final`, `ambient`, groups and constraints). Pass `full = false` for the
  short transition-table form.
- The id that `toMermaid` generates for a group whose name collides with a Mermaid
  keyword or a state name begins with `g_` (was `r_`).
- An `FsmCoverage` must be initialized with `initCoverage(m)` or `FsmCoverage.init(m)`.
  A default-initialized value raises `AssertionDefect`.

**Names in scope**

- `import fefsm` exports only `FsmModel`, `FsmModelTransition`, `FsmModelGroup`,
  `toModel`, `validateModel`, `checkModel` and `guardLimitProblem` from the erasure
  layer, and nothing from `std/options`.
- No operator takes the enums of unrelated code. `!`, `[]`, `/`, `entry` and `exit`
  exist only for the types of a machine, in the module that declares it (or after
  `useNotation` / `notation`).
- `isValidFacts` for `FsmModel`, `diff` of two string sequences and `fefsmCheckBinding`
  are no longer public.

### Migrating from 1.x to 2.0.0

The compiler catches most of these. The ones in bold can compile and behave differently,
so check them first.

| 1.x | 2.0.0 |
| --- | --- |
| **`d.start()` after a stop or a `restore`** | `d.resume()`, and `d.resume(event)` |
| **`except AssertionDefect` around a livelock** | `s.onLivelock`, or read `s.livelocks` |
| **code that reads `$m`, `lines(m)` or `diff(a, b)`** | pass `full = false` for the short form |
| **`d.isRunning` right after `d.start()` in a `cascade` closure or a hook that a running cascade calls** | false until the scheduler runs the start; `d.phase` is `Starting` until then |
| **a builder `machine f(params):` whose result has findings** | raises `AssertionDefect` in a debug build; `machine unchecked f(params):` opts out |
| **an `FsmCoverage` that no machine initialized** | raises `AssertionDefect`; call `initCoverage(m)` first |
| **an exception in a `cascade` block after a `start`** | the start does not run; call it again |
| **a `return` that a template hides in a `cascade` block, such as `?` from `results`** | takes the batch back; write the `return` directly |
| **`onStop` for a step that stops the driver and then raises a `Defect`** | neither `onPause` nor `onClose` runs; check `d.phase` |
| **an activity whose event ends in a livelock** | it halts for the visit; see `d.snapshot.activityHalted` |
| **code that reads the id `r_name` of a group in Mermaid output** | `g_name` |
| `equivalent(a, b).isNone` | `equivalent(a, b)`; diagnostics are in `compare(a, b)` |
| `d.stop()`, `d.stop(grace)`, `d.stop(graceMs = 500)` | `d.pause()`, `d.pause(grace)`, `d.pause(500.milliseconds)` |
| `d.stop()` as final teardown | `d.close()` |
| `d.stopAt(state)` | `d.pauseAt(state)` |
| `d.beginStop()` | `discard d.pause()` |
| `d.pruneEnding()` | nothing; `pause` and `close` wait for teardown |
| `onStop:`, `onStop st:` in `drive` | `onPause:`, `onPause st:` |
| `d.onStop`, `d.onStopState` | `d.onPause = proc(state: S)` |
| `d.onResume = proc()`, `d.onResumeState` | `d.onResume = proc(state: S)` |
| cleanup in `onStop` before a `close` | `onClose` |
| `after waiting, t, T` and `at waiting, t, T` on a region | `afterGroup waiting, t, T` and `atGroup waiting, t, T` |
| `afterRegion`, `atRegion` | `afterGroup`, `atGroup` |
| `after name, ...` in `drive` for a region that some configurations lack | `d.afterGroup(name, ...)` after the constructor |
| `inc s.limit` | `s.limit = s.limit + 1` |
| `FsmScheduler(limit: n)` | `FsmScheduler.new(limit = n)` |
| `import fefsm/fsm_scheduler` | `import fefsm/fsm_driver` |
| `region name = {A, B}` | `group name = {A, B}` |
| `m.regions`, `m.addRegion`, `m.regionIndex` | `m.groups`, `m.addGroup`, `m.groupIndex` |
| `[not Guard]` | `[!Guard]` |
| `entry(name)`, `regionEntry[S]("name")`, `regionExit[S]("name")` in `build` | `name.entry`, `name.exit` |
| `M.verified(...)` | `M.buildVerified(...)` |
| arrows in a module that imports the enums | `useNotation(MachineType)`, `useNotation(machine)` or `useNotation(S, T, G, E)` first |
| `FsmBits`, `stepEffects`, `isSatisfiable` and the like with `import fefsm` | `import fefsm/fsm_erasure` too |
| `path`, `transition` or `fixedTarget` and their `Option` | `import std/options` too |
| `isValidFacts(model, ...)` | `isSatisfiable(model, mustTrue, mustFalse)` |

### Added

- **Verified live circuits:** Build circuits with `initCircuit`, `addPart`, `partIndex`,
  and typed `wire` / `addWire`, verify both composition and model findings together with
  `verify(product)`, and run the exact same edges on Chronos drivers with `bindCircuit`,
  `startCircuit(drivers)`, and `closeCircuit(drivers, grace)`. Direct driver wires also
  accept payloads and event factories. Render circuit topology directly with
  `toMermaid(circuit)` and `toDot(circuit)`.
- **Driver lifecycle & observability:** `FsmDriverPhase` (`Fresh`, `Starting`,
  `Running`, `Paused`, `Final`, `Closed`), `phase`, `isPaused`, `isClosed`,
  `resume(event)`, `onClose`, `close(grace)` (breaking hook/timer/wire reference cycles
  under `--mm:arc`), `d.inGroup(name)`, `driver.snapshot()` (`FsmDriverSnapshot`), and
  `handoffGrace` (30 s default) + `onHandoffStall` for sequential handoff stalls (no
  timer runs while the hook is nil).
- **Non-fatal livelock hooks:** `FsmScheduler.onLivelock` (`FsmLivelock`,
  `FsmLivelockKind`) and `livelocks` counter.
- **Analysis, coverage & diagnostics:** `compare` (`FsmEquivalenceResult` with
  counterexample trace and `.invalid` flag), `checkModel`, `checkCircuit`,
  `validateCircuit`, `declaredAmbient`, `toLcov` transition coverage export, and
  `FsmCodeOrigin.path` / `.column` with matching `hash` (paths stripped in `-d:release`
  and `-d:danger` unless `-d:fefsmFullPaths` is set).
- **DSL & build flags:** `machine private` for unexported machines, `useNotation` (local
  companion of `notation` that exports nothing) plus 1-argument `notation(MachineType)`
  and `useNotation(MachineType | machine)` shorthands, `-d:fefsmCheckConstraints`,
  `-d:fefsmVerifyBuilders`, and `-d:fefsmNoVerifyBuilders`.
- **Full round-trip text parsing:** `addText` reads everything `$` writes (`initial`,
  `final`, machine-wide `ambient`, and `group name.entry / {Effects}`), and `build`
  reports where misplaced header lines belong.
- A `nil` proc in `FsmNameView` keeps original names in `equivalent` as well as
  `compare`.

### Changed

- Cancelling a `pause` or `close` wait ends it successfully even when an activity
  shields its cleanup, so Chronos timeout wrappers can bound teardown.
- A custom `$` for a transition, finding or trigger set no longer alters `$machine`,
  `diff`, findings or coverage reports.
- Negative timer delays count as zero.
- `import fefsm/fsm_driver` no longer compiles the product search of
  `fefsm/fsm_composition`; `bindCircuit` still takes an `FsmCircuit`.
- Nimble automatically installs Chronos for the test, example and documentation tasks
  (`taskRequires`) while the core package still requires only Nim.

### Fixed

- A defect in an effect or a wire now ends the visits of the state already left, instead
  of leaving old timers and activities running in the new state.
- A driver can start its activity inside an exception handler without crashing on Nim
  2.2.0 and 2.2.4.
- Drivers can retry a `start` or `resume` lost when a cascade aborts, even when the
  scheduler had already removed the last job from the queue.
- An activity that returns an accepted trigger with no matching transition stays stopped
  for the rest of the visit, preventing an immediate respawn spin.
- Every `pauseAt` waiter for the same state completes (previously only the last waiter
  completed and earlier ones stayed pending).
- An `at` or `atGroup` deadline callback can safely add another timer to the visit it
  opens without reading a reallocated deadline sequence.
- Caller-defined overloads of names the library also overloads (`verify`, `lines`,
  `transitions`, `resolve`, `pause`, `names`, `braced`, `handle`) no longer hijack
  steps, drivers, checks or rendered text.
- Both `runEffect` overloads share one effect body, so `once` blocks and globals behave
  consistently with payload events.
- Parameterized machines recognize case-insensitive spellings of `group` throughout
  control flow, and runtime guard constraint checks stay disabled under `-d:danger`
  without `-d:release`.
- Typed and erased `verify` report nonempty ambient overrides on final states as
  `FinalTriggers`, and `toModel` retains the declared triggers.
- `equivalent` compares guard constraints across the whole product unless a constraint
  involves a guard name shared by constrained guards of different parts.
- `drive` reports dotted timer targets on machine types cleanly, guard clashes with
  states or triggers report the first guard's source location, and misplaced `machine`,
  `implement` and `drive` calls explain the module-level requirement.

### Maintenance

- Decomposed macro expansion, driver generation, scheduling, rendering and analysis into
  focused private modules under `fefsm/private/`, and added `ARCHITECTURE.md`.
- Expanded regression tests and CI coverage across compiler versions (Nim 2.2.0+),
  platforms (Linux, macOS, Windows), build modes (`release`, `danger`, `panics`,
  AddressSanitizer), zero-allocation `step` checks, randomized typed-vs-erased `verify`
  parity, and interactive manual verification.

## 1.1.0 — 2026-12-16

Hardening, API cleanup, and driver ergonomics release.

### Added
- **Pure-Nim `fefsm/fsm_scheduler` module:** Extracts `FsmScheduler`, `FsmScheduler.new`, and `cascade` into a zero-dependency (`chronos`-free) module, re-exported by `fefsm/fsm_driver`.
- **Per-state `ambient` in `machine`:** Both fixed and parameterized `machine` declarations now support per-state ambient overrides (`ambient State, {Triggers}`, `ambient {S1, S2}, {}`, and conditional per-state `ambient` inside control flow) alongside machine-wide `ambient`.
- **Cycle-free stop/resume hooks:** `FsmDriver.onStopState` / `onResumeState` and `drive`'s 1-argument `onStop state:` / `onResume state:` pass the state directly without capturing `driver` (cycle-free under `--mm:arc`, while preserving 0-argument `onStop`/`onResume` compatibility). `examples/e05_delivery.nim` and `examples/e06_driver.nim` updated to use them.
- **`drive` type aliases:** `drive foo(...)` now emits exported `FooDriver*` (`FsmDriver[...]`) and `FooFired*` (`FsmFiredTransition[...]`) aliases when not already declared.
- **Timer API parity:** Added `after(d, states: set[S], delay, event)` and `at(d, state: S, deadline, event)` overloads.
- **Bounded product state space (`compose`):** Added `FsmMaxProductStates = 65_536`, `FsmCircuit.maxStates`, and `FsmCompositionKind.TooManyStates` to halt combinatorial state-space blowups with a structured finding.
- **Bounded guard SAT solver:** Added `FsmMaxSatNodes = 65_536` node cap to guard constraint backtracking (`solveGuardConstraints`) to prevent exponential hangs during compile-time or runtime verification.

### Fixed
- **Equivalence cross-part constraint leakage:** Prevented inactive parts' guard constraints from leaking onto another part's same-named or guardless (`FsmNoGuard`) transitions under `withoutParts()`.
- **`drive` selective-import hygiene & timer evaluation:** Hygienically bound driver/Chronos symbols via `bindSym`, fixed `ctx`/`driver` timer target scoping, prevented import-time execution of dynamic timer expressions, and ensured timer `delay` and `event` evaluate once even across multi-state sets.
- **Stale `startEventJob` accounting:** Checked `d.startGen != gen` before decrementing `d.pendingStartEvents` in `FsmDriver`.
- **Compile-time missing lifecycle `runEffect` detection:** `execLifecycleEffect` now catches forgotten `runEffect(ctx, effect)` hooks at compile time even when unrelated `runEffect` overloads are in scope, while still surfacing real errors on matching 2-arg overloads.
- **`FsmNoEffect` sentinel safety:** Rejected non-empty `{noEffect}` sets across `init`, `addRegion`, `addAt`, `add(FsmStateEffects)`, and `add(FsmStartArrow)`.
- **Additional hygiene & validation fixes:** Added `nnkBlockExpr`/`nnkElifExpr` tracking in `usesIdent`, sequential shadowing in multi-def `let`/`var`/`const` inside parameterized `machine`, eager `deadline.isNil` checks in `at`/`atRegion`, contradictory-part rejection in `compose`, and extended `validateModel` checks for `declared`, `ambientDeclared`, `partsStepped`, and `triggerPart`/`guardPart` parity.
- **Windows & CI portability:** Replaced recursive cascade expansion in `compose` with an explicit heap stack (preventing native stack overflows on 1 MB Windows stacks and VM call-depth limits), fixed Windows `.exe` / CRLF handling in `fefsm.nimble` `examples` task and Windows absolute path detection in `tests/errors.nim`; expanded CI with Nim `2.2.0` floor, macOS + Windows matrix, zero-deps `-d:fefsmNoChronos` coverage across core test suites, and isolated `nimble install` consumer verification.

### Breaking Changes (minor surface cleanup)
- **Hidden internal macro helpers:** Moved internal helpers (`fefsmRegions`, `fefsmRefuse`, `fefsmNoValue`, `fefsmGuardTerm`, `fefsmGuardLabel`, `fefsmEffectSet`, `FsmLiveBox`) into `fefsm/private/`, unexported `fefsmLiveCtxBox`, stopped emitting redundant `fefsmHasDeclaredRegion`, and filtered internal `fefsm*`/`=*` entries from generated API docs.
- **Narrowed `fefsm/fsm_driver` Chronos re-export:** Exports `chronos/asyncloop` and `chronos/timer` instead of all of `chronos` (callers using Chronos transport/sync APIs like `StreamServer` import `chronos` explicitly).
- **New `FsmCompositionKind.TooManyStates` enum value:** Callers using exhaustive `case finding.kind:` over `FsmCompositionKind` must handle `TooManyStates`.

## 1.0.0 — 2026-12-11

First public release of `fefsm` — formal, compile-time verified extended finite state machines for Nim 2.2+.

### Highlights
- **Pure statically verified machines (`fefsm`):** UML-style arrow notation (`--`, `-->`, `/`, `!`), bare single-effect `/` shorthand (including chained `/` on transitions, state/region entry & exit, and start effects), `machine` fixed & parameterized builders, laminar nested regions (outer-to-inner entry, inner-to-outer exit), internal transitions, and guard constraints (`exclusive`, `exhaustive`, `oneOf`, `implies`) checked statically at compile time and in debug builds.
- **Zero external dependencies for core `fefsm`:** `fefsm.nimble` requires only `nim >= 2.2.0` (compatible with stock Nim 2.2.0 / Nimble 0.16.1+); projects importing the optional Chronos driver (`fefsm/fsm_driver`) add `requires "chronos >= 4.4.0"`.
- **Exhaustive offline verification, equivalence & composition:**
  - `verify` checks all 10 structural defect classes (including globally contradictory guard constraints) on both typed `FsmMachine` and erased `FsmModel`/`FsmProduct` values.
  - `equivalent` proves behavioral equivalence across reachable states (default & `strict` modes, `FsmNameView` / `withoutParts()`, full constraint-equivalence transitivity across single machines and exact composed-part provenance).
  - `compose` computes exact reachable FIFO cascade products across wired `FsmCircuit` graphs.
- **Runtime coverage & rendering:** `FsmCoverage`, `initCoverage`, `record`, `merge`, `missed`, `hitCount`, `missedCount`, `totalTransitions`, `summary`, canonical text `$`, `diff`, nested-region `toMermaid`, and `toDot`.
- **Optional Chronos driver (`fefsm/fsm_driver`):** Visit-isolated activities, state & region timers (`after`/`at`/`afterRegion`/`atRegion`), `FsmHandoffMode.Sequential` vs. `Concurrent`, deterministic `FsmScheduler` cascades, bounded shutdown (`stop(grace)` / `stop(graceMs)` / `beginStop` / `pruneEnding` / `stopAt(state, grace)`), cross-module pragma-backed region verification, and verified leak-free lifecycle under `--mm:orc` (`--threads:on`).
- **Interactive manual & API reference:** Live steppers, diagrams, Nim↔JS verified simulators, responsive desktop/tablet/mobile layout, and symbol search in `docs/` (`nimble docs`).
