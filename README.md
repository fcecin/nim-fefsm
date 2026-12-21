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
requires "https://github.com/fcecin/nim-fefsm >= 2.0.0"
```

Coming from 1.x? The [changelog](CHANGELOG.md) has the list of old and new names.

To use the optional Chronos async driver (`import fefsm/fsm_driver`), add `requires "chronos >= 4.4.0"` to your application's `.nimble` file (or run `nimble install "chronos@>=4.4.0"`).

## Architecture: three layers

| Layer | Responsibility | Key symbols |
| --- | --- | --- |
| **1. Pure Machine** | Immutable, statically verified `FsmMachine[S, T, G, E]` transition table: states, local & ambient triggers, positive/negated guards, guard constraints, laminar nested groups, and named effects. | `machine`, `notation`, `build`, `verify`, `equivalent`, `compose` |
| **2. Synchronous Context** | Your domain state (`ref object` or stack-allocated `var` value) supplying non-throwing (`{.raises: [].}`) hooks: pure `holds`, 2-arg lifecycle `runEffect`, optional 3-arg transition `runEffect`, and observer `unhandled`. | `implement`, `start`, `step`, `resolve`, `FsmCoverage`, `initCoverage` |
| **3. Driver Layer** | A `FsmMachine` has no clock, thread, or event loop — a **driver** feeds it events. Use your own synchronous/`std/asyncdispatch` loop around `step`, or import `fefsm/fsm_driver` for Chronos visits, activities, state & group timers, `Sequential` handoff, one lifecycle (`start`, `pause`, `resume`, `close`), and multi-driver `FsmScheduler` cascades. | `drive`, `FsmDriver`, `FsmDriverPhase`, `FsmScheduler`, `bindCircuit` |

## Core concepts

- **States (`S`) & finality:** One `initial` state (optionally `initial Idle / {Setup}` for start effects) and zero or more terminal `final` states with no outgoing transitions or local triggers.
- **Triggers (`T`) & ambient interrupts:** Each non-final state declares local `triggers` (progress-making outputs of its work/timers). Machine-wide or per-state `ambient` triggers (e.g. `Start`, `Cancel`) are accepted globally, but progress checks (`Trap`, `DeadEnd`) follow local triggers only.
- **Guards (`G`):** Positive (`HasKey`) and negated (`!HasKey`) guards are evaluated lazily and cached once per step.
- **Guard constraints:** Declare `exclusive`, `exhaustive`, `oneOf`, or `implies` directly on the machine. Static verification and composition reason only over valid assignments. Debug builds check the guards that `holds` actually evaluates. Use `-d:fefsmNoConstraintCheck` to disable that check. `-d:fefsmCheckConstraints` takes precedence and enables it even with `-d:release` or `-d:danger`.
- **Effects (`E`) & event payloads:** Events can be bare triggers or any `object`/`ref object` with a `trigger: T` field. Start, group, and state entry/exit effects are event-free (2-arg `runEffect(ctx, e)`); transition effects receive the event (3-arg `runEffect(ctx, e, ev)`). Single effects accept bare `/ Effect` shorthand alongside braced `/ {A, B}` sets (e.g. `Locked -- Coin / Thanks --> Unlocked`, `initial Idle / Setup`, `Locked.entry / LightOn`).
- **Effect order:** The effects of an arrow are a set, not a list. `/ {B, A}` and `/ {A, B}` are the same, and the effects of one set run in the order of the effect enum (for a `machine` block, the order of its `effects` line), not in the order written.
- **Groups:** A `group` is a named set of states with entry and exit effects. In UML terms it is a composite state, not an orthogonal region. Groups form a validated containment forest (disjoint or strictly nested; partial overlaps rejected) ordered outer-to-inner on entry and inner-to-outer on exit regardless of declaration order.
- **Internal transitions:** Omitting `--> Target` declares an internal transition that runs only transition effects without crossing state or group boundaries.
- **Step performance:** `step` allocates no heap memory ([tests/test_core.nim](tests/test_core.nim) asserts it over 10,000 steps). On the 4-state door machine of [benchmarks/bench_step.nim](benchmarks/bench_step.nim), a release build runs a step in ~6 ns, roughly 2.7× a hand-written `case` for the same machine (~2.3 ns). The numbers are for that machine only: run `nimble bench` on your hardware.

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
2. **Use the Chronos `FsmDriver` (`fefsm/fsm_driver`):** When async activities, timeouts, cancellation races, pause/resume/restore, or coupled machines run on Chronos, `drive` compiles hooks, per-state activities, state/group timers, and observers into an exported `proc newFoo*(...)` (plus `FooDriver*` / `FooFired*` type aliases when not already declared in scope) backed by a zero-copy `FsmSharedMachine` (preserving cross-module encapsulation and safe across threads under `--threads:on`).

From [examples/e06_driver.nim](examples/e06_driver.nim):

```nim
drive fetch(job: Job):
  guard CanRetry = job.retries < job.retryLimit
  effect CountRetry = inc job.retries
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
Asking -- Timeout[CanRetry] / {CountRetry} --> Backoff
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
- **Before it ran:** in a `cascade` block or a hook, `start` and `resume` only queue the work, and the phase is `Starting`. A `pause` there takes the call back with no hook: the driver is `Fresh` or `Paused` again, as it was. An exception that leaves a `cascade` block does the same with each driver that the block started, and drops the events of the block. A `return`, a `break` or a `continue` runs the block's batch, but write it out: one that a template hides, such as the `return` in the `?` of `results`, counts as an exception.
- **Blocks in blocks:** The outermost `cascade` block owns the batch. When an inner block raises and the outer one catches the exception, the starts and the events of the inner block stay in the batch and run with it. The same holds in a hook, where the running cascade owns the batch. `onLivelock` runs between two cascades, so a block in it has a batch of its own.
- **Saved state:** `d.restore(saved)` puts a fresh driver into a saved state, where it is `Paused`. `d.resume()` goes on from there.
- **Pause at a state:** `d.pauseAt(state)` pauses on the next entry of `state`, after its entry effects and before its visit opens. Its future is cancelled (`CancelledError`) when the driver is final or closed before that.
- **Wait for the end:** `d.waitFinal()` completes in a final state. A `close` before that cancels it.
- **Bound the wait:** `pause` and `close` wait until each cancelled activity has cleaned up. Give them a `grace`, as in `await d.close(2.seconds)`. The wait can also be cancelled, and then it ends successfully: `await d.pause().wait(50.milliseconds)` returns normally in Chronos 4.4.1. An activity that still cleans up stays in `d.snapshot.endingActivities`, and a second `close` waits for it. Do not `await` one of the two from an activity of the same driver.
- **Hooks:** `onPause`, `onResume` and `onClose` get the state, so they need no capture of the driver. In `drive` each one stands with a name (`onPause st:`) or without (`onPause:`). `close` does not call `onPause`, and it calls `onClose` one time, for a driver that has begun and is not final. When a `Defect` ends a step, the driver does not call the `onPause` or the `onClose` that the step still owed: no hook runs while an exception is in flight.
- **Questions:** `d.isRunning`, `d.isPaused`, `d.isFinal` (also after a `close`) and `d.isClosed`. `d.inGroup("work")` tells if the state is in a group, and an unknown name raises `AssertionDefect`. `$d.snapshot()` gives one line for a log: state, phase, visit, armed timers, activity, handoff, pending teardown and event counters.

### Guarantees while it runs

- **Visit isolation:** Each external state entry opens a new visit generation. An activity (the UML do-activity of a state: async work that runs while the state is visited) and the state timers belong to that visit; leaving cancels them and drops stale completions to `onDrop`. Internal transitions keep the visit and its timers alive ([examples/e07_poll.nim](examples/e07_poll.nim)).
- **State timers and group timers:** `after` and `at` take a state or a set of states. `afterGroup work, 5.seconds, Timeout` and `atGroup work, deadline, Timeout` take the name of a group, bare or in quotes: one timer opens on group entry and survives moves inside the group ([examples/e05_delivery.nim](examples/e05_delivery.nim)). A name that the machine does not have is an error of the compiler for a constant machine, and an `AssertionDefect` in the constructor for each other one. The driver has procs with the same four names.
- **Sequential handoff by default:** Under `FsmHandoffMode.Sequential`, leaving a state awaits cancelled activity teardown before starting the next state's activity so exclusive resources never overlap. Opt into `FsmHandoffMode.Concurrent` when overlap is safe. Bind `onHandoffStall(state, endingCount)` to hear about a handoff that takes longer than `d.handoffGrace` (30 seconds by default). The driver goes on waiting, and with no hook no timer runs.
- **Anti-spin contract safety:** Activities may only emit local `triggers(state)`. Invalid outputs halt the visit's activity, increment `invalidEvents`, and notify `onInvalidEvent` rather than spinning. An output that the state accepts but that fires no transition (possible only on a machine that `verify` does not pass) is stepped as an unhandled event and also halts the visit's activity. External cancellations increment `aborted` and call `onAbort`.
- **Value contexts are copies:** With a non-`ref` context, the driver keeps its own copy of the value that the constructor got (read it with `d.ctx`), and each activity and observer hook works on a copy made when it starts. A long activity does not see a field that an effect changed later. Use a `ref object` context when hooks must share live state.
- **Shared `FsmScheduler` cascades:** A cascade is one run-to-completion step: an event and each event that its effects post, to the end, before the next outside event. Drivers sharing a `FsmScheduler` execute wired cascades in deterministic staged FIFO order (`starts -> internal -> startEvents -> settle -> external`, where startup effects settle before `start(event)` deliveries and visit openings), matching offline `fefsm/fsm_composition`.
- **A livelock ends without a crash:** A cascade over `s.limit` steps (or its bound of queued jobs) raises nothing. The scheduler refuses the next step, drops the queued events (`d.dropped`, `onDrop`), adds one to `s.livelocks` and calls `s.onLivelock` with the `kind` (`Steps` or `Jobs`), `limit`, `count` and `droppedJobs`. Then each driver recovers by itself: it keeps its state, opens its timers and its activity again, and a queued start still runs. An activity whose own event began the livelock is the exception: in the same state it would give the same event again, so it halts for the visit (`d.snapshot.activityHalted`), and the timers and `post` still move the driver. In another state the next activity runs, and it halts when its event ends in a livelock too. Set the hook to log, or to `pause` the driver at fault. A second livelock in the hook or in the recovery raises `AssertionDefect`. A timer or your own code can still begin the next livelock, so watch `s.livelocks`. `s.limit = n` changes the bound, and refuses a value that is not positive.

## Verification, equivalence, and composition

- **Static verification ([fefsm/fsm_verification.nim](fefsm/fsm_verification.nim)):** Fixed `machine name:` blocks, `verified(m)`, `m.verify()`, and `verify(model)` check 10 defect classes — `Unhandled`, `Impossible`, `Shadowed` (single- and multi-row), `Empty`, `Undeclared`, `Unreachable`, `FinalExit`, `FinalTriggers`, `Trap`, and `DeadEnd` — on both typed `FsmMachine` values and type-erased `FsmModel`/`FsmProduct` values.
- **Machine declarations** can be private. Use `machine private name:` or `machine private name(params):` to keep the generated symbols in scope without exporting them, including inside a procedure or test. A parameterized builder verifies each machine that it gives in a debug build: a finding raises `AssertionDefect` at the call, or fails compilation for a constant. Add `unchecked` (`machine unchecked name(params):`) and call `verify()` yourself to look at the findings. `-d:fefsmNoVerifyBuilders` turns the check off, and `-d:fefsmVerifyBuilders` keeps it in release and danger builds. [examples/e03_config.nim](examples/e03_config.nim) checks every configuration up front.
- **Arrows in other modules:** a `machine` block and `notation(State, Trigger, Guard, Effect)` (or `notation(MachineType)`) declare the operators of the arrows for their own module. A module that imports the types and writes arrows outside of `machine`, `build` and `addText` calls `useNotation(MachineType)`, `useNotation(machine)`, or `useNotation(State, Trigger, Guard, Effect)`.
- **Behavioral equivalence ([fefsm/fsm_equivalence.nim](fefsm/fsm_equivalence.nim)):** `equivalent(a, b)` returns a `bool`: true when the two machines accept identical triggers and produce identical observable effects across all reachable states (ignoring state names). `compare(a, b)` tells why not, with the shortest counterexample: `equal`, `message` and `trace`. `invalid` marks inputs that give no comparison: a `view` that maps two names of one machine to one, or guard constraints that contradict each other. `equivalent` is false for these too, so test `not r.equal and not r.invalid` to prove that the behavior differs. Both take typed machines or models, a `view` that renames or hides names, and `strict`. `strict = true` checks ordered effect sequences, internal vs self-loop distinction, and local vs ambient triggers.
- **Text that is complete:** `$m`, `lines(m)` and `diff(a, b)` give the whole machine: groups with their effects, the initial and final states, ambient triggers, trigger contracts and arrows. `addText` reads all of it back. Pass `full = false` for the arrows alone.
- **Check input data** with `checkModel(model)` or `checkCircuit(net)`. Each returns all structural errors as strings. `validateModel` and `compose` raise on the first error.

### Verify and run one circuit

[The client and worker example](examples/e09_compose.nim) uses one constant for analysis and live delivery. Import `fefsm/fsm_composition` for `initCircuit`, `addPart`, `addWire`, `compose` and `verify`, and `fefsm/fsm_driver` for `bindCircuit`. The driver module does not compile the product search.

```nim
const circuit = block:
  var net = initCircuit()
  net.addPart("client", client)
  net.addPart("worker", worker)
  net.addWire("client", client, ClientEffect.SendReq, "worker", worker, WorkerTrigger.Req)
  net.addWire("worker", worker, WorkerEffect.SendReply, "client", client, ClientTrigger.Reply)
  net

# A circuit with a deadlock, a lost message or an endless cascade does not compile.
static:
  let report = verify(compose(circuit))
  doAssert report.ok, $report
```

The report includes both `composition` and `model` findings. A halted cascade can leave an incomplete model that passes `verify(toModel(product))` alone, so look at `report.ok`. A cascade puts the guards of several parts into one transition, and more than 16 guards on one state and trigger raise. For a large circuit look at `guardLimitProblem(toModel(product))` first. `circuit.toMermaid()` and `circuit.toDot()` draw the parts and the wires, and they compute no product.

Bind the live drivers one time with a named tuple in part order. The binding checks every machine and the shared scheduler before installing any edge. It raises `AssertionDefect` for a driver that is not `Fresh` or is bound already. So bind first, call `restore` after that if you need it, and start the parts together: `startCircuit` takes the same tuple and starts all parts in one cascade. `closeCircuit` closes them, with one `grace` for all, and takes the wires off, which is what frees the drivers under `--mm:arc`.

```nim
  let sched = FsmScheduler.new()
  let sys = System(cached: cached)
  let dc = newClient(sys, sched)
  let dw = newWorker(sys, sched)
  # Adds the wires of the circuit, after it has checked that each driver runs the
  # machine of its part.
  let drivers = (client: dc, worker: dw)
  circuit.bindCircuit(drivers)
  startCircuit(drivers) # All starts in one cascade, as `compose` computes them.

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

- **Transition coverage ([fefsm/fsm_coverage.nim](fefsm/fsm_coverage.nim)):** Initialize with `initCoverage(m)`, record fired transitions (`cover.record(fired)`), merge across tests (`cover.merge(other)`), inspect counts/summaries (`cover.hitCount(m)`, `cover.missedCount(m)`, `m.totalTransitions()`, `cover.summary(m)`), and query `cover.missed(m)` (returning one `FsmMissedTransition` per transition row with its set of unfired triggers). Export `cover.toLcov(m, testName)` to a coverage viewer. Each line counts distinct transition–trigger pairs hit at least once. Origins include `path` and `column` for tools. A `-d:release` or `-d:danger` build leaves `path` empty, so the binary does not name your directories, and `toLcov` writes the file name. Add `-d:fefsmFullPaths` to keep the full paths there.

## Modules

`import fefsm` gives the core: machines, the `machine` and `implement` macros, verification, equivalence, rendering and coverage. Of the type-erased model it gives the types, `toModel`, `validateModel` and `checkModel`. It exports no operator for the enums of other code and nothing of `std/options`. Import the three modules marked below for more.

| Module | Responsibility |
| --- | --- |
| [fefsm.nim](fefsm.nim) | Umbrella export for the core library. |
| [fefsm/fsm_core.nim](fefsm/fsm_core.nim) | `FsmMachine[S, T, G, E]`, `FsmSharedMachine`, laminar `FsmGroup`, guard constraints, `start`, `step`, `resolve`. |
| [fefsm/fsm_uml.nim](fefsm/fsm_uml.nim) | Arrow notation (`--`, `-->`, `/`, `!`, bare `/ Effect` shorthand), `notation`, `useNotation`, `build`, `buildVerified`, `addText`. |
| [fefsm/fsm_declaration.nim](fefsm/fsm_declaration.nim) | `machine` macro for verified fixed machines and parameterized builders. |
| [fefsm/fsm_implementation.nim](fefsm/fsm_implementation.nim) | Pure `implement` macro (`ref` and `var` contexts) and binding validators. |
| [fefsm/fsm_verification.nim](fefsm/fsm_verification.nim) | Static verifier for typed `FsmMachine` and type-erased `FsmModel`/`FsmProduct` (`verify`, 10 finding kinds, and `verified`, which stops the compiler). |
| [fefsm/fsm_render.nim](fefsm/fsm_render.nim) | Canonical text (`$`, `lines`), `diff`, all of the whole machine (`full = false` for the arrows alone), nested-group `toMermaid`, `toDot`. |
| [fefsm/fsm_coverage.nim](fefsm/fsm_coverage.nim) | Runtime transition–trigger coverage (`FsmCoverage`, `initCoverage`, `record`, `merge`, `missed`, `hitCount`, `missedCount`, `totalTransitions`, `summary`, `toLcov`). |
| [fefsm/fsm_equivalence.nim](fefsm/fsm_equivalence.nim) | Behavioral equivalence (`equivalent` returns a `bool`, `compare` a counterexample `trace`, `FsmNameView`, default & `strict` modes). |
| [fefsm/fsm_erasure.nim](fefsm/fsm_erasure.nim) | *(Explicit import for all of it)* Type-erased `FsmModel`, word-level `FsmBits`, `toModel`, `checkModel`, `validateModel`, `stepEffects`, constraint solver. |
| [fefsm/fsm_composition.nim](fefsm/fsm_composition.nim) | *(Explicit import)* Multi-machine `FsmCircuit` (`initCircuit`, `addPart`, `wire`, `addWire`, `checkCircuit`, `toMermaid`, `toDot`), `FsmWire`, `FsmProduct`, `compose`, `verify(product)`, `toModel`, `traps`, `deadEnds`. |
| [fefsm/fsm_driver.nim](fefsm/fsm_driver.nim) | *(Explicit import, requires Chronos)* The `drive` macro and `FsmDriver`: `start`, `pause`, `resume`, `close`, `restore`, `pauseAt`, `waitFinal`, `FsmDriverPhase`, timers (`after`, `at`, `afterGroup`, `atGroup`), `FsmHandoffMode`, `onHandoffStall`, `snapshot`, `inGroup`, live circuits (`bindCircuit`, `startCircuit`, `closeCircuit`, `wire`), and the `FsmScheduler` that drivers share (`cascade`, `limit`, `livelocks`, `onLivelock`). |

## Examples and tasks

| Example | Demonstrates |
| --- | --- |
| [examples/e01_turnstile.nim](examples/e01_turnstile.nim) | `machine`, `implement`, `step`, and `toMermaid`. |
| [examples/e02_door.nim](examples/e02_door.nim) | Manual enums, payload events, `!Guard`, 2-arg vs 3-arg `runEffect`, `unhandled`, `path`, `diff`, `verify`. |
| [examples/e03_config.nim](examples/e03_config.nim) | Parameterized `machine fetch(cache, retry: bool):`, cross-config verification, diffs. |
| [examples/e04_async.nim](examples/e04_async.nim) | Manual `std/asyncdispatch` driver loop with `implement` and `FsmCoverage`. |
| [examples/e05_delivery.nim](examples/e05_delivery.nim) | Real-world delivery machine with `group waiting`, an `atGroup` deadline, `pauseAt` and `resume` over TCP. |
| [examples/e06_driver.nim](examples/e06_driver.nim) | Chronos `drive`, activities, timers, cancellation, `pause`/`resume`, and dropped events. |
| [examples/e07_poll.nim](examples/e07_poll.nim) | Internal transitions keeping visits and deadlines alive, plus payload events in `drive`. |
| [examples/e08_groups_constraints.nim](examples/e08_groups_constraints.nim) | Laminar nested groups (`session` > `authFlow`), `oneOf`/`implies` guard constraints, and `var` value context. |
| [examples/e09_compose.nim](examples/e09_compose.nim) | One constant circuit that the compiler verifies, and `bindCircuit`, `startCircuit` and `closeCircuit` run live. |

Run project tasks with Nimble. `nimble test`, `nimble examples` and `nimble docs` cover the optional Chronos driver as well. The package file names Chronos as a requirement of these three tasks only (`taskRequires`), so Nimble installs it for them, and a project that depends on `fefsm` does not get it:

- `nimble test` — run all 24 unit, differential, adversarial Chronos, ORC soak, multi-thread, macro-error, and doc suites.
- `nimble examples` — compile and run all 9 examples and verify output against `examples/expected/`.
- `nimble bench` — run the release-mode step latency benchmark ([benchmarks/bench_step.nim](benchmarks/bench_step.nim)).
- `nimble docs` — rebuild the interactive manual, verify Nim↔JS simulator parity, and audit layout, links, IDs, and labs in headless Chrome (requires `nph`, Node.js/npm, and Chrome/Chromium).

See [CHANGELOG.md](CHANGELOG.md) for release notes, and [ARCHITECTURE.md](ARCHITECTURE.md) for a map of the code.

## When to use something else

`fefsm` is a transition-table library with a structural verifier and an optional async runtime. Other tools fit better in these cases:

- **Statecharts with history states, eventless (`always`) transitions, parallel states inside one chart, or charts loaded at run time:** use [XState](https://stately.ai/docs/xstate) or an [SCXML](https://www.w3.org/TR/scxml/) engine. Here hierarchy is a named group of states, parallel behavior is separate machines put together with `compose`, each step consumes one event, and the chart is compiled into the program.
- **Postponed events, selective receive, or supervised processes:** use Erlang/OTP [`gen_statem`](https://www.erlang.org/doc/apps/stdlib/gen_statem.html). Here an event that the current state does not accept is seen by `unhandled` and dropped.
- **Temporal properties such as liveness and fairness, or checks that depend on data:** use [TLA+](https://lamport.azurewebsites.net/tla/tla.html) or [SPIN](https://spinroot.com/spin/whatispin.html). `verify` checks structural rules of the control graph, and a guard is an opaque boolean to it. `FsmModel` is plain data if you want to export a machine to such a tool.

## Limits

- Requires Nim `>= 2.2.0` with `--mm:orc` (default) or `--mm:arc`.
- Core `fefsm` is zero-allocation and leak-free under both memory managers.
- `--mm:arc` has no cycle collector. Call `closeCircuit` with the drivers of a circuit, and `close` on each driver with a hook that captures it or with an open `pauseAt` or `waitFinal`, before you release it. Use the state that `onPause`, `onResume` and `onClose` get, and not a capture of the driver. A context that holds its driver, and a scheduler hook (`onLivelock`) that captures the scheduler or any of its drivers, are for you to clear: a driver holds its scheduler, and `close` does not touch the hooks of the scheduler.
- Exported `machine` blocks, `implement` and `drive` require module scope, including top-level `when` branches. Use `machine private` inside a procedure or test.
- Release and danger builds skip the verification of parameterized builders unless compiled with `-d:fefsmVerifyBuilders`.
- Release builds have no source paths in the origins of the transitions unless compiled with `-d:fefsmFullPaths`.
- State, trigger, guard, and effect enums must be contiguous 0-based enums fitting in Nim `set[T]` (at most 65,536 values).
- Verification takes up to `FsmMaxCandidateGuards = 16` distinct guards per `(state, trigger)` pair, and the guard constraint solver takes up to `FsmMaxSatNodes = 65_536` backtracking nodes.
- Synchronous hooks (`holds`, `runEffect`, `unhandled`) must be `{.raises: [].}`; async work belongs in Chronos activities or caller loops around `step`.
- Groups form a laminar containment forest (disjoint or strictly nested; partial overlaps rejected). The orthogonal (parallel) regions of UML are modeled by composing separate machines via `compose` and `FsmScheduler`.
- `compose` reports a finding when a cascade exceeds `FsmMaxCascadeSteps = 512` counted steps. The scheduler uses the same default as its `limit`, and ends such a cascade without a defect.
- `compose` also bounds the reachable product states (`FsmMaxProductStates = 65_536`, or `FsmCircuit.maxStates`) and the wired trigger deliveries of one cascade (1,536). A `FsmScheduler` also bounds the queued jobs of one cascade at four times its step limit, with a minimum of 64 jobs (2,048 by default).
- When using `fefsm/fsm_driver`, import `fefsm/fsm_driver` (or pair selective `from fefsm/fsm_driver import drive` with `import chronos/asyncloop` or `import chronos`) so Chronos's own `Raising`/`{.async.}` macros have symbol visibility. Callers using Chronos transport or sync APIs (such as `StreamServer`) import `chronos` explicitly.

## Versioning

`fefsm` follows [Semantic Versioning](https://semver.org/). From 2.0.0 on, a patch release has fixes, tests and documentation only. A minor release can add API and keeps the API that exists. Only a major release removes or changes public API. The modules in `fefsm/private/` are not public API.

## License

Unlicense
