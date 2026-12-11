# Changelog

All notable changes to `fefsm` are documented in this file.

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
