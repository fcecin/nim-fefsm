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
e02_door.nim(116): final exit: `Broken -- Open --> Opened` leaves final state Broken.
```

## Installation

Core `fefsm` has **zero external dependencies** (`requires "nim >= 2.2.0"`):

```bash
nimble install https://github.com/fcecin/nim-fefsm
```

Or add to your `.nimble` file:

```nimble
requires "https://github.com/fcecin/nim-fefsm >= 3.0.0"
```

Coming from 2.x? The [changelog](CHANGELOG.md) has the full migration table.

To use the optional Chronos async driver (`import fefsm/fsm_driver`, currently **experimental / evolving** while core `fefsm` is SemVer-frozen at 3.x), add `requires "chronos >= 4.4.0"` to your application's `.nimble` file (or run `nimble install "chronos@>=4.4.0"`).

## Architecture: three layers

| Layer | Responsibility | Key symbols |
| --- | --- | --- |
| **1. Pure Machine** | Immutable, statically verified `FsmMachine[S, T, G, E]` transition table: states, local & ambient triggers, positive/negated guards, guard constraints, laminar nested groups, and named effects. SemVer-frozen at 3.x. | `machine`, `build`, `verify`, `verified`, `equivalent`, `compare`, `compose` |
| **2. Synchronous Context** | Your domain state (`ref object` or stack-allocated `var` value) supplying non-throwing (`{.raises: [].}`) hooks: pure `holds`, 2-arg lifecycle `runEffect`, optional 3-arg transition `runEffect`, and observer `unhandled`. | `implement`, `start`, `step`, `resolve`, `FsmCoverage`, `initCoverage` |
| **3. Driver Layer** | A `FsmMachine` has no clock, thread, or event loop — a **driver** feeds it events. Use your own synchronous/`std/asyncdispatch` loop around `step`, or import optional `fefsm/fsm_driver` *(experimental)* for Chronos visits, activities, state & group timers, `Sequential` handoff, `start`/`pause`/`resume`/`close`, and `FsmScheduler` cascades. | `drive`, `FsmDriver`, `FsmDriverPhase`, `FsmScheduler`, `bindCircuit`, `FsmLiveCircuit` |

## Core concepts

- **States (`S`) & finality:** One `initial` state (optionally `initial Idle / {Setup}` for start effects) and zero or more terminal `final` states with no outgoing transitions or local triggers.
- **Triggers (`T`) & ambient interrupts:** Each non-final state declares local `triggers` (progress-making outputs of its work/timers). Machine-wide or per-state `ambient` triggers (e.g. `Start`, `Cancel`) are accepted globally, but progress checks (`Trap`, `DeadEnd`) follow local triggers only.
- **Guards (`G`):** Positive (`HasKey`) and negated (`!HasKey`) guards are evaluated lazily and cached once per step.
- **Guard constraints:** Declare `exclusive`, `exhaustive`, `oneOf`, or `implies` directly on the machine. Static verification and composition reason only over valid assignments. Debug builds check the guards that `holds` actually evaluates. Use `-d:fefsmNoConstraintCheck` to disable that check. `-d:fefsmCheckConstraints` takes precedence and enables it even with `-d:release` or `-d:danger`.
- **Effects (`E`) & event payloads:** Events can be bare triggers or any `object`/`ref object` with a `trigger: T` field. Start, group, and state entry/exit effects are event-free (2-arg `runEffect(ctx, e)`); transition effects receive the event (3-arg `runEffect(ctx, e, ev)`). Hand-written 3-arg `runEffect`/`holds` with a mismatched event type fail to compile instead of silently falling back to 2-arg overloads. Single effects accept bare `/ Effect` shorthand alongside braced `/ {A, B}` sets (e.g. `Locked -- Coin / Thanks --> Unlocked`, `initial Idle / Setup`, `Locked.entry / LightOn`); chained `/` is rejected so unordered set semantics stay explicit.
- **Effect order:** The effects of an arrow are a set, not a list. `/ {B, A}` and `/ {A, B}` are the same, and the effects of one set run in the order of the effect enum (for a `machine` block, the order of its `effects` line), not in the order written. When one effect must always run last (such as `Finish`), assert its enum position with `static: doAssert MyEffect.high == MyEffect.Finish` ([examples/e05_delivery.nim](examples/e05_delivery.nim)).
- **Groups:** A `group` is a named set of states with entry and exit effects. In UML terms it is a composite state, not an orthogonal region. Groups form a validated containment forest (disjoint or strictly nested; partial overlaps rejected) ordered outer-to-inner on entry and inner-to-outer on exit regardless of declaration order.
- **Internal transitions:** Omitting `--> Target` declares an internal transition that runs only transition effects without crossing state or group boundaries.
- **Step performance:** `start`, `step`, and `resolve` allocate no heap memory ([tests/test_core.nim](tests/test_core.nim) asserts this with `-d:nimAllocStats` over 10,000 steps), except when a debug or `-d:fefsmCheckConstraints` build must branch on an `exhaustive` or `oneOf` clause with two or more open guards. Per-step cost is `O(rows of the state + guards tested + effects fired + groups)` for enums up to 64 values (`setMembers` uses `countTrailingZeroBits`). Measured quiescently with Nim 2.2.6 `-d:release` (`nimble bench`, common harness overhead subtracted):
  - 4-state `door` (12 rows, 0 groups): `~7.6 ns` net on a tight 10-step script (`~8.9 ns` when reading `fired.rank`/`fired.target`, vs `~1.3 ns` for a branch-predicted hand-written `case`, ~6×), and `~12.3 ns` net on 65,536 random triggers/guards (vs `~5.9 ns` hand-written `case`, **2.1×**).
  - 13-state `delivery` (`Preferred`, 50 rows, 33 triggers, 5 guards, 12 effects, 1 group, `DeliveryEvent` payload, random): `~16.4 ns` net.
  - 50-state `wide` (200 rows, 64 triggers, 64 effects, 2 nested groups): `~7.5 ns` net (first row) to `~13.4 ns` net (10th/last row).
  - Run `nimble bench` on your own hardware to measure `bench_step`, `bench_driver`, and `bench_analysis`.

## Nested groups, guard constraints, and `var` contexts

From [examples/e08_groups_constraints.nim](examples/e08_groups_constraints.nim): `session` contains nested `authFlow`, `oneOf` + `implies` eliminate dead fallbacks, and `implement checkout(c: var Checkout):` mutates a stack-allocated value context while keeping `holds` immutable:

```nim
machine checkout:
  initial Cart
  final {Done, Cancelled}
  ambient Cancel
  guards Standard, Express, Vip
  effects OpenSession, CloseSession, StartAuth, EndAuth, ShipFast, ShipRegular

  oneOf {Standard, Express}
  implies Vip, Express

  group session = {Auth, Active, Reauth}
  group authFlow = {Auth, Reauth}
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

Rendered directly to Mermaid with nested group containers (`checkout.toMermaid(showAmbient = false)`):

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
2. **Use the optional Chronos `FsmDriver` (`fefsm/fsm_driver`, *experimental / evolving*):** When async activities, timeouts, cancellation races, pause/resume/restore, or coupled machines run on Chronos, `drive` compiles hooks, per-state activities, state/group timers, and observers into an exported `proc newFoo*(...)` (plus `FooDriver*` / `FooFired*` type aliases when not already declared in scope) backed by a zero-copy `FsmSharedMachine` (preserving cross-module encapsulation and safe across threads under `--threads:on`). When constructing many drivers from a parameterized machine type (`drive MyMachine(c: Ctx):`), wrap each configuration once with `newFsmSharedMachine(m)` and pass it to the generated `newMyMachine(shared, ctx)` constructor — a direct `newFsmDriver(shared, ctx, Ev)` skips the activities, timers, and callbacks of the `drive` block (for 10,000 drivers of a 64-state machine, `bench_driver` measures `680 B/driver` shared vs `8,280 B/driver` copied).

From [examples/e06_driver.nim](examples/e06_driver.nim):

```nim
drive fetch(job: Job):
  # Count attempts inside the activity rather than in a timeout effect so a
  # slow Sequential cleanup never burns retries on attempts that never started.
  guard CanRetry = job.asked <= job.retryLimit
  activity Asking = job.ask()
  after Asking, 60.milliseconds, Timeout
  after Backoff, 30.milliseconds, Tick
  onStep fired = job.note($fired)
  onPause st = job.note("driver pauses in " & $st)
  onResume st = job.note("driver resumes in " & $st)
```

Timed-out attempt 0 is cancelled cleanly before retry 1 succeeds:

```
-- slow answer, then fast
Idle -- Begin --> Asking
activity 0 asks the server
Asking -- Timeout[CanRetry] --> Backoff
driver cancels activity 0
Backoff -- Tick --> Asking
activity 1 asks the server
activity 1 receives answer
Asking -- Got --> Done
```

### One lifecycle

A driver is in one of six phases (`d.phase`), and four calls move it. A call that does not fit the phase changes nothing. Only `start` runs the start transition, and only `resume` calls `onResume`.

| Call | Phases | What runs |
| --- | --- | --- |
| `d.start()` | `Fresh` → `Starting` → `Running` | The start transition with its effects, one time. Then the activity and the timers of the state. |
| `await d.pause()` | `Running` → `Paused` | No exit effect: the driver keeps its state, cancels the activity and the timers, and calls `onPause(state)`. |
| `d.resume()` | `Paused` → `Starting` → `Running` | No entry effect: `onResume(state)`, and then the activity and the timers of the state. |
| `await d.close()` | any → `Closed` | `onClose(state)`, and then the driver releases every hook, timer and wire. It never runs again. |

A final state ends the run: the phase is `Final`, and no lifecycle hook runs. The pause and the resume of [examples/e06_driver.nim](examples/e06_driver.nim):

```
-- pause and resume
Idle -- Begin --> Asking
activity 0 asks the server
driver pauses in Asking
driver cancels activity 0
driver resumes in Asking
activity 1 asks the server
activity 1 receives answer
Asking -- Got --> Done
```

- **With an event:** `d.start(ev)` and `d.resume(ev)` step with `ev` when the start or the resume has settled, before the visits open. On a driver that runs already they post it. `start(ev)` never resumes a paused driver, and `resume(ev)` never starts a fresh one: they drop the event, count it in `d.dropped` and call `onDrop`.
- **Batched cascades:** `sched.cascade do (): ...` takes a synchronous `proc() {.gcsafe, raises: [].}` closure so recoverable exceptions, `await`, `break`/`continue`, and `?` early returns are rejected at compile time. A bare `return` ends only the batch, not the proc around it. In a `cascade` closure, or in a hook that a running cascade calls, `start` and `resume` only queue the work, and the phase is `Starting`. A `pause` there takes the call back with no hook: the driver is `Fresh` or `Paused` again, as it was. No cascade runs in `onLivelock`, in the `onPause` hooks of a livelock, or in the `onPause` or `onClose` of a `pause` or `close` that you call outside of a cascade: there each `start` and `resume` runs at once, so put the calls that belong together in one `cascade`. In an `onDrop` while a livelock drops the queued events, `start` and `resume` do nothing. A `Defect` that leaves the outermost `cascade` rolls back the batch without running callbacks (in a hook that a running cascade calls, only if the defect leaves the hook uncaught; such a hook that catches the defect keeps what the batch queued); nested `cascade` calls share the outermost batch.
- **Saved state:** `d.restore(saved)` puts a fresh driver into a saved state, where it is `Paused`. `d.resume()` goes on from there.
- **Pause at a state:** `d.pauseAt(state)` pauses on the next entry of `state`, after its entry effects and before its visit opens. Its future is cancelled (`CancelledError`) when the driver is final or closed before that.
- **Wait for the end:** `d.waitFinal()` completes in a final state. A `close` before that cancels it.
- **Bound the wait:** `pause` and `close` wait until each cancelled activity has cleaned up. Give them a `grace`, as in `await d.close(2.seconds)`. The wait can also be cancelled, and then it ends successfully: `await d.pause().wait(50.milliseconds)` returns normally in Chronos 4.4.1. An activity that still cleans up stays in `d.snapshot.endingActivities`, and a second `close` waits for it. Do not `await` one of the two from an activity of the same driver.
- **Hooks:** `onPause`, `onResume` and `onClose` get the state, so they need no capture of the driver. In `drive` each one stands with a name (`onPause st:`) or without (`onPause:`). `close` does not call `onPause`, and it calls `onClose` one time, for a driver that has begun and is not final. When a `Defect` ends a step, the driver does not call the `onPause` or the `onClose` that the step still owed: no hook runs while an exception is in flight.
- **Questions & read-only counters:** `d.isRunning`, `d.isPaused`, `d.isFinal` (also after a `close`) and `d.isClosed`. `d.inGroup("work")` tells if the state is in a group, and an unknown name raises `AssertionDefect`. Read-only counters `d.dropped`, `d.aborted`, `d.invalidEvents`, `d.unhandledEvents`, and `d.skippedActivities` are also included in `d.snapshot()` (`$d.snapshot()` formats one line for a log).

### Guarantees while it runs

- **Visit isolation:** Each external state entry opens a new visit generation. An activity (the UML do-activity of a state: async work that runs while the state is visited) and the state timers belong to that visit; leaving cancels them and drops stale completions to `onDrop`. Internal transitions keep the visit and its timers alive ([examples/e07_poll.nim](examples/e07_poll.nim)).
- **State timers and group timers:** `after` and `at` take a state or a set of states. `afterGroup work, 5.seconds, Timeout` and `atGroup work, deadline, Timeout` take the name of a group, bare or in quotes: one timer opens on group entry and survives moves inside the group ([examples/e05_delivery.nim](examples/e05_delivery.nim)). A name that the machine does not have is an error of the compiler for a constant machine, and an `AssertionDefect` in the constructor for each other one. Note that `pause()` cancels all timers and `resume()` restarts relative `after`/`afterGroup` timers from zero; use `at`/`atGroup` with a saved remaining duration in `onPause`/`onResume` (as in [examples/e05_delivery.nim](examples/e05_delivery.nim)) when a deadline must preserve elapsed time across pauses.
- **Sequential handoff by default:** Under `FsmHandoffMode.Sequential`, leaving a state awaits cancelled activity teardown before starting the next state's activity so exclusive resources never overlap. Opt into `FsmHandoffMode.Concurrent` when overlap is safe. Bind `onHandoffStall(state, endingCount)` to hear about a cancelled activity whose cleanup exceeds `d.handoffGrace` (30 seconds by default, measured from cancellation across visits so rapid state hops cannot hide a hung cleanup; each stalled activity triggers at most one report). If a visit ends while still waiting on handoff before its activity starts, `d.skippedActivities` increments; count attempts inside the activity rather than in timeout effects (as in [examples/e06_driver.nim](examples/e06_driver.nim)).
- **Anti-spin contract safety:** Activities may only emit local `triggers(state)`. Invalid outputs halt the visit's activity, increment `invalidEvents`, and notify `onInvalidEvent` rather than spinning. Every step that fires no transition increments `unhandledEvents` — including a step on an event from outside that the current state does not accept; an event the state *does* accept can fire no transition only on an unverified machine or runtime guard mismatch, and when returned by an activity it also halts that visit's activity. An invalid output takes no step and counts in `invalidEvents` only. An event for a driver that is not running (such as a late event after a final state) takes no step and counts in `dropped` only. External cancellations increment `aborted`, halt the visit's activity, and call `onAbort` (which may `post` a recovery trigger — note that when an activity spawns child tasks, join them in `finally` or store the deadline so external cancellation never orphans background work).
- **Value contexts are copies:** With a non-`ref` context, the driver keeps its own copy of the value that the constructor got (read it with `d.ctx`), and each activity and observer hook works on a copy made when it starts. A long activity does not see a field that an effect changed later. Use a `ref object` context when hooks must share live state.
- **Shared `FsmScheduler` cascades & overhead:** A cascade is one run-to-completion step: an event and each event that its effects post, to the end, before the next outside event. Drivers sharing a `FsmScheduler` execute wired cascades in deterministic staged FIFO order (`starts -> internal -> startEvents -> settle -> external`, where startup effects settle before `start(event)` deliveries and visit openings), matching offline `fefsm/fsm_composition`. On `bench_driver` (`-d:release`), `d.post` takes `~254 ns` with 0 timers (6 heap allocations for queued job closures), `~0.69 µs` with 1 state timer, `~1.88 µs` with 4 timers, and `~261–269 ns/step` flat across 2- to 256-driver wired cascades.
- **Livelock containment (pause-on-livelock):** A cascade over `s.limit` steps (or its bound of queued jobs) raises nothing. The scheduler refuses the next step, drops queued events (`d.dropped`, `onDrop`), cancels queued starts, **pauses every running driver that stepped in the failed cascade** (transitioning all of them to `Paused` before invoking any `onPause` hook so no half-executed circuit or spinning activity continues running), adds one to `s.livelocks`, and calls `s.onLivelock` with `FsmLivelock` (`kind`, `limit`, `count`, `droppedJobs`, and `refused` naming `"State -- Trigger"` for `Steps`). The owner decides whether to `resume` or `close` each driver (`restore` takes a fresh driver only). A second livelock inside `onPause` or `onLivelock` raises `AssertionDefect`. Because fan-out across many drivers shares one `s.limit` budget, size `s.limit = n` (positive) above the largest valid fan-out one event can trigger across drivers sharing `s`.

## Verification, equivalence, and composition

- **Total static verification ([fefsm/fsm_verification.nim](fefsm/fsm_verification.nim)):** Fixed `machine name:` blocks, `verified(m)`, `m.verify()`, and `verify(model)` are **total** over valid machines and models — never raising on guard or SAT bounds. They check 10 structural defect classes (`Unhandled`, `Impossible`, `Shadowed`, `Empty`, `Undeclared`, `Unreachable`, `FinalExit`, `FinalTriggers`, `Trap`, `DeadEnd`) plus 2 analysis-limit kinds (`TooManyGuards`, `SatLimitExceeded`). When either limit fires, `Unreachable`, `Trap`, and `DeadEnd` findings are omitted so partial exploration never emits false positives. Constrained guard enumeration uses prefix-pruned Gray-code search and connected-component clause filtering (`restrictedClauses`), so constrained 16-guard transitions (such as a 16-guard `implies` chain) verify within Nim's default VM loop cap; very dense unconstrained 16-guard compile-time tables may pass `--maxLoopIterationsVM:50000000` if needed.
- **Machine declarations** can be private. Use `machine private name:` or `machine private name(params):` to keep the generated symbols in scope without exporting them, including inside a procedure or test. A parameterized builder verifies each machine that it gives in a debug build: a finding raises `AssertionDefect` at the call, or fails compilation for a constant. Add `unchecked` (`machine unchecked name(params):`) and call `verify()` yourself to look at the findings. `-d:fefsmNoVerifyBuilders` turns the check off, and `-d:fefsmVerifyBuilders` keeps it in release and danger builds. [examples/e03_config.nim](examples/e03_config.nim) checks every configuration up front.
- **Arrows in other modules:** `M.build(...)` and `m.addText(...)` work directly without calling `notation(...)` first. A module that writes standalone arrow expressions outside of `machine`, `build`, and `addText` calls `useNotation(MachineType)`, `useNotation(machine)`, or `useNotation(State, Trigger, Guard, Effect)` (or `notation(...)` in the module defining the enums).
- **Behavioral equivalence ([fefsm/fsm_equivalence.nim](fefsm/fsm_equivalence.nim)):** `equivalent(a, b)` returns a `bool`: true when the two machines have equivalent guard constraints, agree on which states are final, accept identical triggers, and produce identical observable effects across all reachable states (ignoring state names), using Hopcroft-Karp union-find (`< 1 ms` on 255 vs 256 coprime rings). `compare(a, b)` tells why not, with the shortest counterexample: `equal`, `message` and `trace`. `invalid` marks inputs that give no comparison (a `view` that merges two used guards of one machine, two triggers of one state, or two distinct non-hidden effects of one step, contradictory constraints, or SAT/guard limits). `equivalent` is false for these too, so test `not r.equal and not r.invalid` to prove that the machines differ (a different guard constraint alone is such a difference, and `r.message` names it). `withoutParts(hidden, rename)` strips component prefixes and requires injective mappings over used guards, per-state triggers, and same-step non-hidden effects — pass `rename` when two parts share one. Both take typed machines or models, a `view`, and `strict` (`strict = true` checks ordered effect sequences, internal vs self-loop distinction, and local vs ambient triggers).
- **Text that is complete:** `$m`, `lines(m)` and `diff(a, b)` give the whole machine: groups with their effects, the initial and final states, ambient triggers, trigger contracts and arrows. `addText` reads all of it back. Pass `full = false` for groups, constraints, transitions, and start, entry and exit effects (omitting `final`, trigger contracts, and an `initial` with no start effects).
- **Check input data** with `checkModel(model)` or `checkCircuit(net)`. Each returns all structural errors as strings. `validateModel` and `compose` raise on the first error.

### Verify and run one circuit

[The client and worker example](examples/e09_compose.nim) uses one constant verified circuit for analysis and live delivery. Import `fefsm/fsm_composition` for `initCircuit`, `addPart`, `addWire`, `compose`, `verify`, `verified`, and `verifyCircuit`, and `fefsm/fsm_driver` for `bindCircuit`. The driver module does not compile the product search.

```nim
# A circuit with a deadlock, a lost message or an endless cascade does not compile.
const verifiedCircuit = verified(block:
  var net = initCircuit()
  net.addPart("client", client)
  net.addPart("worker", worker)
  net.addWire("client", client, ClientEffect.SendReq, "worker", worker, WorkerTrigger.Req)
  net.addWire("worker", worker, WorkerEffect.SendReply, "client", client, ClientTrigger.Reply)
  net
)
```

`verified(net)` composes and verifies the circuit at compile time and returns an unforgeable `FsmVerifiedCircuit` token (for runtime verification, use `verifyCircuit(net)`). `verify(compose(net))` returns both `composition` findings (including `TooManyBranches` when guard branching exceeds 65,536 outcomes and `TooManyGuards`) and `model` findings; check `report.ok`. `circuit.toMermaid()` and `circuit.toDot()` draw the parts and the wires without computing a product.

Bind the live drivers once with a named tuple in part order. `verifiedCircuit.bindCircuit(drivers)` validates every machine, the shared scheduler, and (for closed circuits, `open = false`) that no state or group timer emits a wired trigger before installing any edge, returning a `FsmLiveCircuit[D]` handle. Call `restore` after binding if needed, then `live.start()` to start `Fresh` parts and resume `Paused`/restored parts together in circuit order inside one cascade. `await live.pause(grace)`, `live.resume()`, and `await live.close(grace)` manage the whole circuit and remove wire cycles under `--mm:arc`.

```nim
  let sched = FsmScheduler.new()
  let sys = System(cached: cached)
  let dc = newClient(sys, sched)
  let dw = newWorker(sys, sched)
  # Binds the verified circuit to live drivers and starts all parts in one cascade.
  let live = verifiedCircuit.bindCircuit((client: dc, worker: dw))
  live.start()

  dc.post(Submit)
  await dc.waitFinal()
```

After each start or step finishes its effects, wires post in execution order, including repeated effects across phases. Each effect fans out in registration order. Bindings deliver bare triggers. `net.wire(...)` constructs an edge without adding it. For direct delivery between drivers use `wire(src, effect, dst, event)` with a trigger or payload, or `wire(src, effect, dst, factory)` to create an event each time. Extra wires and posts from your hooks are outside the verified circuit.

```
-- composed product
(Idle, Ready) -- client.Submit[worker.Cached] / {client.SendReq, client.RecordReply, worker.SendReply} --> (Done, Done)
(Idle, Ready) -- client.Submit[!worker.Cached] / {client.SendReq, worker.StartWork} --> (Waiting, Busy)
(Waiting, Busy) -- worker.Complete / {client.RecordReply, worker.SendReply} --> (Done, Done)
-- live cascade (cached = true)
@["client.SendReq", "worker.SendReply", "client.RecordReply"]
```

- **Transition coverage ([fefsm/fsm_coverage.nim](fefsm/fsm_coverage.nim)):** Initialize with `initCoverage(m)`, record fired transitions (`cover.record(fired)`), merge across tests (`cover.merge(other)`), inspect structured coverage with `let rep = cover.report(m)` (`FsmCoverageReport`: `.rows`, `.rowsComplete`, `.rowsTouched`, `.missed`), `m.totalTransitions()`, `cover.summary(m)`, and `cover.missed(m)` (returning one `FsmMissedTransition` per transition row with its set of unfired triggers). Export `cover.toLcov(m, testName)` to a coverage viewer. Each line counts distinct transition–trigger pairs hit at least once. Origins include `path` and `column` for tools. A `-d:release` or `-d:danger` build leaves `path` empty, so the binary does not name your directories, and `toLcov` writes the file name. Add `-d:fefsmFullPaths` to keep the full paths there.

## Modules

`import fefsm` gives the core: machines, the `machine` and `implement` macros, verification, equivalence, rendering and coverage. Of the type-erased model it gives the types, `toModel`, `validateModel` and `checkModel`. It exports no operator for the enums of other code and nothing of `std/options`. Import the three modules marked below for more.

| Module | Stability | Responsibility |
| --- | --- | --- |
| [fefsm.nim](fefsm.nim) | Stable (3.x) | Umbrella export for the core library. |
| [fefsm/fsm_core.nim](fefsm/fsm_core.nim) | Stable (3.x) | `FsmMachine[S, T, G, E]`, laminar `FsmGroup`, guard constraints, `start`, `step`, `resolve` (zero external deps, no `std/atomics`). |
| [fefsm/fsm_uml.nim](fefsm/fsm_uml.nim) | Stable (3.x) | Arrow notation (`--`, `-->`, `/`, `!`, bare `/ Effect` shorthand), `notation`, `useNotation`, `build`, `addText`. |
| [fefsm/fsm_declaration.nim](fefsm/fsm_declaration.nim) | Stable (3.x) | `machine` macro for verified fixed machines and parameterized builders. |
| [fefsm/fsm_implementation.nim](fefsm/fsm_implementation.nim) | Stable (3.x) | Pure `implement` macro (`ref` and `var` contexts) and binding validators. |
| [fefsm/fsm_verification.nim](fefsm/fsm_verification.nim) | Stable (3.x) | Total static verifier for typed `FsmMachine` and erased `FsmModel` (`verify`, 12 finding kinds, `verified`). The queries `outcomes`, `reachable` and `path` on a typed machine raise `AssertionDefect` at the guard and SAT limits. |
| [fefsm/fsm_render.nim](fefsm/fsm_render.nim) | Stable (3.x) | Canonical text (`$`, `lines`), 2-row bit-packed `diff` (`full = false` omits `final`, trigger contracts, and an `initial` with no start effects), nested-group `toMermaid`, `toDot`. |
| [fefsm/fsm_coverage.nim](fefsm/fsm_coverage.nim) | Stable (3.x) | Runtime transition–trigger coverage (`FsmCoverage`, `initCoverage`, `record`, `merge`, `report`, `FsmCoverageReport`, `missed`, `totalTransitions`, `summary`, `toLcov`). |
| [fefsm/fsm_equivalence.nim](fefsm/fsm_equivalence.nim) | Stable (3.x) | Hopcroft-Karp behavioral equivalence (`equivalent`, `compare`, `FsmNameView`, `withoutParts`, default & `strict` modes). |
| [fefsm/fsm_erasure.nim](fefsm/fsm_erasure.nim) | Stable (3.x) | *(Explicit import for full API)* Type-erased `FsmModel`, inline-word `FsmBits`, `toModel`, `checkModel`, `validateModel`, `stepEffects`, constraint solver. |
| [fefsm/fsm_composition.nim](fefsm/fsm_composition.nim) | Stable (3.x) | *(Explicit import)* Multi-machine `FsmCircuit` (`initCircuit`, `addPart`, `wire`, `addWire`, `checkCircuit`, `toMermaid`, `toDot`), `FsmWire`, `FsmProduct`, `compose`, `verify(product)`, `verified(net)`, `verifyCircuit(net)`, `FsmVerifiedCircuit`, `toModel`. |
| [fefsm/fsm_driver.nim](fefsm/fsm_driver.nim) | **Experimental** | *(Explicit import, requires Chronos)* `drive` macro, `FsmDriver`, `FsmSharedMachine`, `newFsmSharedMachine`, `FsmDriverPhase`, timers (`after`, `at`, `afterGroup`, `atGroup`), `FsmHandoffMode`, `onHandoffStall`, `snapshot`, `inGroup`, `unhandledEvents`, `skippedActivities`, `FsmLiveCircuit` (`bindCircuit`, `live.start/pause/resume/close`, `wire`), and `FsmScheduler` (`cascade`, `limit`, `livelocks`, `onLivelock`). |

## Examples and tasks

| Example | Demonstrates |
| --- | --- |
| [examples/e01_turnstile.nim](examples/e01_turnstile.nim) | `machine`, `implement`, `step`, and `toMermaid`. |
| [examples/e02_door.nim](examples/e02_door.nim) | Manual enums, payload events, `!Guard`, 2-arg vs 3-arg `runEffect`, `unhandled`, `path`, `diff`, `verify`. |
| [examples/e03_config.nim](examples/e03_config.nim) | Parameterized `machine fetch(cache, retry: bool):`, cross-config verification, diffs. |
| [examples/e04_async.nim](examples/e04_async.nim) | Manual `std/asyncdispatch` driver loop with `implement` and `FsmCoverage`. |
| [examples/e05_delivery.nim](examples/e05_delivery.nim) | Real-world delivery machine with `group waiting`, `Admission` timeout, `atGroup` deadline, `pauseAt`, and `resume` over TCP. |
| [examples/e06_driver.nim](examples/e06_driver.nim) | Chronos `drive`, activities, timers, cancellation, `pause`/`resume`, and dropped events. |
| [examples/e07_poll.nim](examples/e07_poll.nim) | Internal transitions keeping visits and deadlines alive, plus payload events in `drive`. |
| [examples/e08_groups_constraints.nim](examples/e08_groups_constraints.nim) | Laminar nested groups (`session` > `authFlow`), `oneOf`/`implies` guard constraints, and `var` value context. |
| [examples/e09_compose.nim](examples/e09_compose.nim) | One `verified(net)` constant circuit bound to a live `FsmLiveCircuit` (`bindCircuit`, `live.start`, `live.close`). |

Run project tasks with Nimble. `nimble test`, `nimble examples`, `nimble bench`, and `nimble docs` cover the optional Chronos driver as well. The package file names Chronos as a requirement of these tasks only (`taskRequires`), so Nimble installs it for them, and a project that depends on `fefsm` does not get it:

- `nimble test` — run all 25 unit, differential, adversarial Chronos, ORC soak, multi-thread, macro-error, and doc suites.
- `nimble examples` — compile and run all 9 examples and verify output against `examples/expected/`.
- `nimble bench` — run the release-mode step (`benchmarks/bench_step.nim`), driver (`benchmarks/bench_driver.nim`), and analysis (`benchmarks/bench_analysis.nim`) benchmarks.
- `nimble docs` — rebuild the interactive manual, verify Nim↔JS simulator parity, and audit layout, links, IDs, and labs in headless Chrome (requires `nph`, Node.js 22 or later with npm, and Chrome/Chromium).

See [CHANGELOG.md](CHANGELOG.md) for release notes, and [ARCHITECTURE.md](ARCHITECTURE.md) for a map of the code.

## When to use something else

`fefsm` is a transition-table library with a structural verifier and an optional async runtime. Other tools fit better in these cases:

- **Statecharts with history states, eventless (`always`) transitions, parallel states inside one chart, or charts loaded at run time:** use [XState](https://stately.ai/docs/xstate) or an [SCXML](https://www.w3.org/TR/scxml/) engine. Here hierarchy is a named group of states, parallel behavior is separate machines put together with `compose`, each step consumes one event, and the chart is compiled into the program.
- **Postponed events, selective receive, or supervised processes:** use Erlang/OTP [`gen_statem`](https://www.erlang.org/doc/apps/stdlib/gen_statem.html). Here an event that the current state does not accept is seen by `unhandled` and dropped.
- **Temporal properties such as liveness and fairness, or checks that depend on data:** use [TLA+](https://lamport.azurewebsites.net/tla/tla.html) or [SPIN](https://spinroot.com/spin/whatispin.html). `verify` checks structural rules of the control graph, and a guard is an opaque boolean to it. `FsmModel` is plain data if you want to export a machine to such a tool.

## Limits

- Requires Nim `>= 2.2.0` with `--mm:orc` (default) or `--mm:arc`.
- `start`, `step`, and `resolve` allocate no heap memory (asserted in `tests/test_core.nim` with `-d:nimAllocStats`), except when a debug or `-d:fefsmCheckConstraints` build must branch on an `exhaustive` or `oneOf` clause with two or more open guards. The core is leak-free under both memory managers.
- `--mm:arc` has no cycle collector. Call `await live.close()` on a `FsmLiveCircuit`, and `await d.close()` on each driver with a hook that captures it or with an open `pauseAt` or `waitFinal`, before releasing it. Use the state that `onPause`, `onResume` and `onClose` get, and not a capture of the driver. A context that holds its driver, and a scheduler hook (`onLivelock`) that captures the scheduler or any of its drivers, are for you to clear: a driver holds its scheduler, and `close` does not touch the hooks of the scheduler.
- Exported `machine` blocks, `implement` and `drive` require module scope, including top-level `when` branches. Use `machine private` inside a procedure or test.
- Because Nim caches each generic instantiation of `step`, `start`, and `newFsmDriver` by type arguments across the whole program, only one module may bind hooks (`implement`, `drive`, or hand-written hooks) for a given `(machineType, contextType)` pair, and those hooks must appear before the first `step`/`start` call (or a `drive` that binds no hooks, including `hooks external`) for those types. A second binding (such as a test double) needs its own nominal or `distinct` context type (two structurally equal tuple types are the same type in Nim), or `hooks external` in `drive` to reuse the first module's hooks; `implement` and `drive` reject cross-module duplicate bindings (and a hooked `implement` or `drive` after a `drive` that binds no hooks for the same types) at compile time.
- Release and danger builds skip the verification of parameterized builders unless compiled with `-d:fefsmVerifyBuilders`.
- Release builds have no source paths in the origins of the transitions unless compiled with `-d:fefsmFullPaths`.
- State, trigger, guard, and effect enums must be contiguous 0-based enums fitting in Nim `set[T]` (at most 65,536 values).
- Verification enumerates up to `FsmMaxCandidateGuards = 16` distinct guards per `(state, trigger)` pair and caps guard constraint solving at `FsmMaxSatNodes = 65_536` DPLL nodes, reporting `TooManyGuards` or `SatLimitExceeded` instead of raising.
- Synchronous hooks (`holds`, `runEffect`, `unhandled`) must be `{.raises: [].}`; async work belongs in Chronos activities or caller loops around `step`.
- Groups form a laminar containment forest (disjoint or strictly nested; partial overlaps rejected). The orthogonal (parallel) regions of UML are modeled by composing separate machines via `compose` and `FsmScheduler`.
- `compose` reports `Livelock` when a cascade exceeds `FsmMaxCascadeSteps = 512` counted steps, `TooManyStates` beyond `FsmMaxProductStates = 65_536` (or `FsmCircuit.maxStates`), `TooManyBranches` beyond 65,536 guard outcomes (or 2,097,152 retained guard facts) per cascade or `FsmMaxProductTransitions = 4_194_304` total product transitions (or `FsmCircuit.maxTransitions`), and `TooManyGuards` beyond 16 guards per pair or when cascade guard constraint solving hits `FsmMaxSatNodes = 65_536` DPLL nodes. The scheduler uses `FsmMaxCascadeSteps` as its default `limit`, bounds queued jobs per cascade at `max(4 * limit, 64)`, and pauses stepped drivers on overrun without raising.
- When using `fefsm/fsm_driver`, import `fefsm/fsm_driver` (or pair selective `from fefsm/fsm_driver import drive` with `import chronos/asyncloop` or `import chronos`) so Chronos's own `Raising`/`{.async.}` macros have symbol visibility. Callers using Chronos transport or sync APIs (such as `StreamServer`) import `chronos` explicitly.

## Versioning

`fefsm` follows [Semantic Versioning](https://semver.org/). From 3.0.0 on, the core library (`fefsm` and `fefsm/fsm_composition`, `fefsm/fsm_erasure`, etc.) is SemVer-stable: a patch release has fixes, tests, and documentation only, a minor release is additive, and only a major release removes or changes public API. `fefsm/fsm_driver` is explicitly marked **experimental / evolving** while Chronos runtime ergonomics settle. The modules in `fefsm/private/` are not public API.

## License

Unlicense
