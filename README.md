# nim-fefsm

An extended finite state machine library for Nim.

`fefsm` separates pure control graphs from mutable context data and asynchronous execution. Declare transition tables in compact UML-style arrow notation, verify the entire graph statically at compile time, prove behavioral equivalence or compose multi-machine circuits offline, and execute the verified machine either synchronously in your own loop or asynchronously on an optional [Chronos](https://github.com/status-im/nim-chronos) driver.

Open the [interactive manual and API reference](https://fcecin.github.io/nim-fefsm/) (or rebuild locally with `nimble docs`) for live steppers, diagrams, and symbol search.

## Quick start

Define a compile-time verified machine and bind it to a context with `implement` ([examples/e01_turnstile.nim](examples/e01_turnstile.nim)):

```nim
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
```

Output (followed by the generated Mermaid `stateDiagram-v2` diagram):

```
  alarm
Locked -- Push / {Alarm} --> Locked
Locked -- Coin / {Thanks} --> Unlocked
Unlocked -- Push --> Locked
Locked -- Coin / {Thanks} --> Unlocked
Unlocked -- Coin / {Thanks} --> Unlocked
Unlocked -- Push --> Locked
Locked with 3 coins
```

Forget a guard branch or leave a final state, and `fefsm` rejects the machine at compile time (or reports exact counterexamples from `verify()`, [examples/e02_door.nim](examples/e02_door.nim)):

```
-- door with two bugs
unhandled: state Locked accepts Unlock, but no transition fires when guards {} hold (path: Closed -- Lock[HasKey] --> Locked)
e02_door.nim(118): final exit: `Broken -- Open --> Opened` leaves final state Broken.
```

## Installation

Core `fefsm` has **zero external dependencies** (`requires "nim >= 2.2.0"`):

```bash
nimble install https://github.com/fcecin/nim-fefsm
```

Or add to your `.nimble` file:

```nimble
requires "https://github.com/fcecin/nim-fefsm >= 1.1.0"
```

To use the optional Chronos async driver (`import fefsm/fsm_driver`), add `requires "chronos >= 4.4.0"` to your application's `.nimble` file (or run `nimble install "chronos@>=4.4.0"`).

## Architecture: three layers

| Layer | Responsibility | Key symbols |
| --- | --- | --- |
| **1. Pure Machine** | Immutable, statically verified `FsmMachine[S, T, G, E]` transition table: states, local & ambient triggers, positive/negated guards, guard constraints, laminar nested regions, and named effects. | `machine`, `notation`, `build`, `verified`, `verify`, `equivalent`, `compose` |
| **2. Synchronous Context** | Your domain state (`ref object` or stack-allocated `var` value) supplying non-throwing (`{.raises: [].}`) hooks: pure `holds`, 2-arg lifecycle `runEffect`, optional 3-arg transition `runEffect`, and observer `unhandled`. | `implement`, `start`, `step`, `resolve`, `FsmCoverage`, `initCoverage` |
| **3. Driver Layer** | A `FsmMachine` has no clock, thread, or event loop — a **driver** feeds it events. Use your own synchronous/`std/asyncdispatch` loop around `step`, or import `fefsm/fsm_driver` for Chronos visits, activities, state & region timers, `Sequential` handoff, bounded shutdown, finality, and multi-driver `FsmScheduler` cascades. | `FsmDriver`, `FsmSharedMachine`, `FsmScheduler`, `FsmHandoffMode`, `drive` |

## Core concepts

- **States (`S`) & finality:** One `initial` state (optionally `initial Idle / {Setup}` for start effects) and zero or more terminal `final` states with no outgoing transitions or local triggers.
- **Triggers (`T`) & ambient interrupts:** Each non-final state declares local `triggers` (progress-making outputs of its work/timers). Machine-wide or per-state `ambient` triggers (e.g. `Start`, `Cancel`) are accepted globally, but progress checks (`Trap`, `DeadEnd`) follow local triggers only.
- **Guards (`G`) & guard constraints:** Positive (`HasKey`) and negated (`!HasKey`) guards are evaluated lazily and cached once per step. Declare `exclusive`, `exhaustive`, `oneOf`, or `implies` directly on the machine; static verification and composition reason only over valid assignments, and debug builds verify at runtime that `holds` obeys them (`-d:fefsmNoConstraintCheck` to disable; zero overhead in `-d:release`).
- **Effects (`E`) & event payloads:** Events can be bare triggers or any `object`/`ref object` with a `trigger: T` field. Start, region, and state entry/exit effects are event-free (2-arg `runEffect(ctx, e)`); transition effects receive the event (3-arg `runEffect(ctx, e, ev)`). Single effects accept bare `/ Effect` shorthand alongside braced `/ {A, B}` sets (e.g. `Locked -- Coin / Thanks --> Unlocked`, `initial Idle / Setup`, `Locked.entry / LightOn`).
- **Laminar nested regions & internal transitions:** Regions form a validated containment forest (disjoint or strictly nested; partial overlaps rejected) ordered outer-to-inner on entry and inner-to-outer on exit regardless of declaration order. Omitting `--> Target` declares an internal transition that runs only transition effects without crossing state or region boundaries.
- **Step performance:** `fefsm.step` allocates zero heap memory and runs in ~5–6 ns/step in release builds (roughly 2.7× a raw hand-written `case`, [benchmarks/bench_step.nim](benchmarks/bench_step.nim)).

## Nested regions, guard constraints, and `var` contexts

From [examples/e08_regions_constraints.nim](examples/e08_regions_constraints.nim): `session` contains nested `authFlow`, `oneOf` + `implies` eliminate dead fallbacks, and `implement checkout(c: var Checkout):` mutates a stack-allocated value context while keeping `holds` immutable:

```nim
machine checkout:
  initial Cart
  final {Done, Cancelled}
  ambient Cancel
  guards Standard, Express, Vip
  effects OpenSession, CloseSession, StartAuth, EndAuth, ShipFast, ShipRegular

  oneOf {Standard, Express}
  implies Vip, Express

  region session = {Auth, Active, Reauth}
  region authFlow = {Auth, Reauth}
  session.entry / {OpenSession}
  session.exit / {CloseSession}
  authFlow.entry / {StartAuth}
  authFlow.exit / {EndAuth}

  {Cart, Auth, Active, Reauth} -- Cancel --> Cancelled
  Cart -- Begin --> Auth
  Auth -- Verified --> Active
  Active -- Refresh --> Reauth
  Reauth -- Verified --> Active
  Active -- Pay[Vip] / {ShipFast} --> Done
  Active -- Pay[Express] / {ShipFast} --> Done
  Active -- Pay[Standard] / {ShipRegular} --> Done

  triggers Cart, Begin
  triggers Auth, Verified
  triggers Active, {Refresh, Pay}
  triggers Reauth, Verified
```

Rendered directly to Mermaid with nested region containers (`checkout.toMermaid(showAmbient = false)`):

```mermaid
stateDiagram-v2
  state "session<br>entry / OpenSession<br>exit / CloseSession" as session {
    Active
    state "authFlow<br>entry / StartAuth<br>exit / EndAuth" as authFlow {
      Auth
      Reauth
    }
  }
  [*] --> Cart
  Cart --> Auth : Begin
  Auth --> Active : Verified
  Active --> Reauth : Refresh
  Active --> Done : Pay [Vip] / ShipFast
  Active --> Done : Pay [Express] / ShipFast
  Active --> Done : Pay [Standard] / ShipRegular
  Reauth --> Active : Verified
  Done --> [*]
```

## Drivers

A `FsmMachine` is a passive transition table — it owns no event loop, timer, or async task. You drive it in one of two ways:

1. **Roll your own driver loop (`implement` + `step`):** Drive the machine synchronously, in a game/actor loop, or with `std/asyncdispatch` ([examples/e04_async.nim](examples/e04_async.nim)). Core `fefsm` has zero Chronos dependency, works with stack-allocated `var` value contexts, and requires no `{.gcsafe.}` annotations.
2. **Use the Chronos `FsmDriver` (`fefsm/fsm_driver`):** When async activities, timeouts, cancellation races, pause/resume/restore, or coupled machines run on Chronos, `drive` compiles hooks, per-state activities, state/region timers, and observers into an exported `proc newFoo*(...)` (plus `FooDriver*` / `FooFired*` type aliases when not already declared in scope) backed by a zero-copy `FsmSharedMachine` (preserving cross-module encapsulation and safe across threads under `--threads:on`).

From [examples/e06_driver.nim](examples/e06_driver.nim):

```nim
drive fetch(job: Job):
  guard CanRetry = job.retries < job.retryLimit
  effect CountRetry = inc job.retries
  activity Asking = job.ask()
  after Asking, 60.milliseconds, Timeout
  after Backoff, 30.milliseconds, Tick
  onStep fired = job.note($fired)
  onStop st = job.note("driver stops in " & $st)
```

Timed-out attempt 0 is cancelled cleanly before retry 1 succeeds:

```
-- slow answer, then fast
Idle -- Begin --> Asking
activity 0 asks the server
Asking -- Timeout[CanRetry] / {CountRetry} --> Backoff
driver cancels activity 0
Backoff -- Tick --> Asking
activity 1 asks the server
activity 1 receives answer
Asking -- Got --> Done
```

Key Chronos `FsmDriver` guarantees:

- **Visit isolation:** Each external state entry opens a new visit generation. Activities and state timers belong to that visit; leaving cancels them and drops stale completions to `onDrop`. Internal transitions keep the visit and its timers alive ([examples/e07_poll.nim](examples/e07_poll.nim)).
- **Region-scoped timers:** `afterRegion`/`atRegion` (or `at waiting, ...` in `drive`) start on region entry and survive intra-region moves ([examples/e05_delivery.nim](examples/e05_delivery.nim)).
- **Sequential handoff by default:** Under `FsmHandoffMode.Sequential`, leaving a state awaits cancelled activity teardown before starting the next state's activity so exclusive resources never overlap. Opt into `FsmHandoffMode.Concurrent` when overlap is safe.
- **Anti-spin contract safety:** Activities may only emit local `triggers(state)`. Invalid outputs halt the visit's activity, increment `invalidEvents`, and notify `onInvalidEvent` rather than spinning; external cancellations increment `aborted` and call `onAbort`.
- **Clean pause, bounded shutdown, resume, restore, and finality:** `await d.stop(grace = InfiniteDuration)` (and `await d.stop(graceMs = 5000)`) cancels tasks and awaits teardown up to `grace` while preserving state; `d.beginStop()` / `d.pruneEnding()` expose synchronous teardown initiation for custom orchestrators; `d.restore(saved)` rehydrates persisted state; `d.stopAt(state, grace = InfiniteDuration)` pauses deterministically on entry (cancelling its future with `CancelledError` if the driver enters a final state first or the caller cancels). Entering a final state sets `d.isFinal` to `true` and `d.isRunning` to `false` (even inside `onStep`), closes regions, makes cleanup `await d.stop()` wait for teardown without firing a spurious `onStop`, and turns later `d.start()` calls into safe no-ops without firing `onResume`.
- **Shared `FsmScheduler` cascades:** Drivers sharing a `FsmScheduler` execute wired cascades in deterministic staged FIFO order (`starts -> internal -> startEvents -> settle -> external`, where startup effects settle before `start(event)` deliveries and visit openings), matching offline `fefsm/fsm_composition` and bounded by `FsmMaxCascadeSteps = 512`.

## Verification, equivalence, and composition

- **Static verification ([fefsm/fsm_verification.nim](fefsm/fsm_verification.nim)):** `machine` blocks, `verified(m)`, `m.verify()`, and `verify(model)` check 10 defect classes — `Unhandled`, `Impossible`, `Shadowed` (single- and multi-row), `Empty`, `Undeclared`, `Unreachable`, `FinalExit`, `FinalTriggers`, `Trap`, and `DeadEnd` — on both typed `FsmMachine` values and type-erased `FsmModel`/`FsmProduct` values.
- **Behavioral equivalence ([fefsm/fsm_equivalence.nim](fefsm/fsm_equivalence.nim)):** `equivalent(a, b, view = sameNames(), strict = false)` proves two machines accept identical triggers and produce identical observable effects across all reachable states (ignoring state names), or returns the shortest diverging counterexample. `strict = true` checks ordered effect sequences, internal vs self-loop distinction, and local vs ambient triggers.
- **Multi-machine composition ([fefsm/fsm_composition.nim](fefsm/fsm_composition.nim)):** Wire multiple `FsmModel` parts via `FsmCircuit`/`FsmWire`, compute the exact reachable FIFO cascade `FsmProduct` with `compose(circuit)`, check `product.findings.len == 0`, verify it directly via `verify(toModel(product))`, or prove equivalence against a monolithic spec ([examples/e09_compose.nim](examples/e09_compose.nim)):

```nim
let circuit = FsmCircuit(
  names: @["client", "worker"],
  parts: @[toModel(client), toModel(worker)],
  wires: @[
    FsmWire(
      fromPart: 0,
      effect: effectIndex(client, ClientEffect.SendReq),
      toPart: 1,
      trigger: triggerIndex(worker, WorkerTrigger.Req),
    ),
    FsmWire(
      fromPart: 1,
      effect: effectIndex(worker, WorkerEffect.SendReply),
      toPart: 0,
      trigger: triggerIndex(client, ClientTrigger.Reply),
    ),
  ],
)
```

```
-- composed product
(Idle, Ready) -- client.Submit[worker.Cached] / {client.SendReq, client.RecordReply, worker.SendReply} --> (Done, Done)
(Idle, Ready) -- client.Submit[!worker.Cached] / {client.SendReq, worker.StartWork} --> (Waiting, Busy)
(Waiting, Busy) -- worker.Complete / {client.RecordReply, worker.SendReply} --> (Done, Done)
```

- **Transition coverage ([fefsm/fsm_coverage.nim](fefsm/fsm_coverage.nim)):** Initialize with `initCoverage(m)`, record fired transitions (`cover.record(fired)`), merge across tests (`cover.merge(other)`), inspect counts/summaries (`cover.hitCount(m)`, `cover.missedCount(m)`, `cover.totalTransitions(m)`, `cover.summary(m)`), and query `cover.missed(m)` (returning one `FsmMissedTransition` per transition row with its set of unfired triggers).

## Modules

Importing `fefsm` re-exports the 9 core modules below (keeping the pure scheduler handle, multi-machine composition, and optional Chronos driver opt-in via explicit `import fefsm/fsm_scheduler`, `import fefsm/fsm_composition`, and `import fefsm/fsm_driver`):

| Module | Responsibility |
| --- | --- |
| [fefsm.nim](fefsm.nim) | Umbrella export for the core library. |
| [fefsm/fsm_core.nim](fefsm/fsm_core.nim) | `FsmMachine[S, T, G, E]`, `FsmSharedMachine`, laminar `FsmRegion`, guard constraints, `start`, `step`, `resolve`. |
| [fefsm/fsm_uml.nim](fefsm/fsm_uml.nim) | Arrow notation (`--`, `-->`, `/`, `!`, bare `/ Effect` shorthand), `notation`, `build`, `verified`, `addText`. |
| [fefsm/fsm_declaration.nim](fefsm/fsm_declaration.nim) | `machine` macro for verified fixed machines and parameterized builders. |
| [fefsm/fsm_implementation.nim](fefsm/fsm_implementation.nim) | Pure `implement` macro (`ref` and `var` contexts) and binding validators. |
| [fefsm/fsm_verification.nim](fefsm/fsm_verification.nim) | Static verifier for typed `FsmMachine` and type-erased `FsmModel`/`FsmProduct` (10 finding kinds). |
| [fefsm/fsm_render.nim](fefsm/fsm_render.nim) | Canonical text (`$`, `lines`), `diff`, nested-region `toMermaid`, `toDot`. |
| [fefsm/fsm_coverage.nim](fefsm/fsm_coverage.nim) | Runtime transition–trigger coverage (`FsmCoverage`, `initCoverage`, `record`, `merge`, `missed`, `hitCount`, `missedCount`, `totalTransitions`, `summary`). |
| [fefsm/fsm_equivalence.nim](fefsm/fsm_equivalence.nim) | Behavioral equivalence (`equivalent`, `FsmNameView`, default & `strict` modes). |
| [fefsm/fsm_erasure.nim](fefsm/fsm_erasure.nim) | Type-erased `FsmModel`, word-level `FsmBits`, `toModel`, `validateModel`, `stepEffects`, constraint solver. |
| [fefsm/fsm_composition.nim](fefsm/fsm_composition.nim) | *(Explicit import)* Multi-machine `FsmCircuit`, `FsmWire`, `FsmProduct`, `compose`, `toModel`, `traps`, `deadEnds`. |
| [fefsm/fsm_scheduler.nim](fefsm/fsm_scheduler.nim) | *(Explicit import, zero external deps)* Pure-Nim `FsmScheduler` handle and `cascade` boundary helper (also re-exported by `fefsm/fsm_driver`). |
| [fefsm/fsm_driver.nim](fefsm/fsm_driver.nim) | *(Explicit import, requires Chronos)* Optional Chronos `FsmDriver`, `FsmScheduler`, `FsmHandoffMode`, state/region timers, bounded `stop(grace)`/`beginStop`/`pruneEnding`, and `drive` macro. |

## Examples and tasks

| Example | Demonstrates |
| --- | --- |
| [examples/e01_turnstile.nim](examples/e01_turnstile.nim) | `machine`, `implement`, `step`, and `toMermaid`. |
| [examples/e02_door.nim](examples/e02_door.nim) | Manual enums, payload events, `!Guard`, 2-arg vs 3-arg `runEffect`, `unhandled`, `path`, `diff`, `verify`. |
| [examples/e03_config.nim](examples/e03_config.nim) | Parameterized `machine fetch(cache, retry: bool):`, cross-config verification, diffs. |
| [examples/e04_async.nim](examples/e04_async.nim) | Manual `std/asyncdispatch` driver loop with `implement` and `FsmCoverage`. |
| [examples/e05_delivery.nim](examples/e05_delivery.nim) | Real-world delivery machine with `region waiting`, region-scoped `at` timer, pause/resume over TCP. |
| [examples/e06_driver.nim](examples/e06_driver.nim) | Chronos `drive`, activities, timers, cancellation, stop/restart, and dropped events. |
| [examples/e07_poll.nim](examples/e07_poll.nim) | Internal transitions keeping visits and deadlines alive, plus payload events in `drive`. |
| [examples/e08_regions_constraints.nim](examples/e08_regions_constraints.nim) | Laminar nested regions (`session` > `authFlow`), `oneOf`/`implies` guard constraints, and `var` value context. |
| [examples/e09_compose.nim](examples/e09_compose.nim) | Multi-machine `FsmCircuit` composition, `verify(toModel(product))`, and live Chronos `FsmScheduler` cascade. |

Run project tasks with Nimble (`nimble test` and `nimble examples` cover the optional Chronos driver as well, so install Chronos first with `nimble install "chronos@>=4.4.0"`):

- `nimble test` — run all 22 unit, differential, adversarial Chronos, ORC soak, multi-thread, macro-error, and doc suites.
- `nimble examples` — compile and run all 9 examples and verify output against `examples/expected/`.
- `nimble bench` — run the release-mode step latency benchmark ([benchmarks/bench_step.nim](benchmarks/bench_step.nim)).
- `nimble docs` — rebuild the interactive manual, verify Nim↔JS simulator parity, and audit layout, links, IDs, and labs in headless Chrome (requires `nph`, Node.js/npm, and Chrome/Chromium).

See [CHANGELOG.md](CHANGELOG.md) for release notes.

## Limits

- Requires Nim `>= 2.2.0`. Core `fefsm` is zero-allocation and leak-free under both `--mm:orc` (default) and `--mm:arc`. `fefsm/fsm_driver` is verified leak-free under `--mm:orc` (`--threads:on`), including unreached `stopAt`/`waitFinal` futures; under `--mm:arc` (which has no cycle collector), prefer 1-arg `onStop st:`/`onResume st:` (or `onStopState`/`onResumeState`) over capturing `driver`, and clear or cancel any driver-capturing hooks or unreached `stopAt`/`waitFinal` futures before dropping the driver.
- State, trigger, guard, and effect enums must be contiguous 0-based enums fitting in Nim `set[T]` (at most 65,536 values; up to `FsmMaxCandidateGuards = 16` distinct guards per `(state, trigger)` pair during verification, and `FsmMaxSatNodes = 65_536` backtracking nodes in the guard constraint SAT solver).
- Synchronous hooks (`holds`, `runEffect`, `unhandled`) must be `{.raises: [].}`; async work belongs in Chronos activities or caller loops around `step`.
- Regions form a laminar containment forest (disjoint or strictly nested; partial overlaps rejected). Orthogonal parallel regions are modeled by composing separate machines via `compose` and `FsmScheduler`.
- Composition and runtime `FsmScheduler` cascades are bounded by `FsmMaxCascadeSteps = 512` (`compose` bounds reachable product states at `FsmMaxProductStates = 65_536` / `FsmCircuit.maxStates` and wired trigger deliveries per cascade at `min(max(FsmMaxCascadeSteps * 3, 64), 1536)`; `FsmScheduler` bounds internal queued jobs at `max(limit * 4, 64)` = `2048` by default).
- When using `fefsm/fsm_driver`, import `fefsm/fsm_driver` (or pair selective `from fefsm/fsm_driver import drive` with `import chronos/asyncloop` or `import chronos`) so Chronos's own `Raising`/`{.async.}` macros have symbol visibility. Callers using Chronos transport or sync APIs (such as `StreamServer`) import `chronos` explicitly.

## License

Unlicense
