# Changelog

All notable changes to `fefsm` are documented in this file.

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
