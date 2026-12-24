# Architecture of `fefsm`

A map for contributors: what each module owns, how data and generated code flow,
and which invariants a change must keep. The README is the guide for users.

## Two ideas explain most of the code

1. **A machine is a value.** `FsmMachine[S, T, G, E]` holds states, transitions,
   groups and guard constraints. It holds no closure and no current state, so
   the compiler can build it, verify it and print it as a constant.
2. **There are two representations.** The *typed* machine uses the enums of the
   user. The *erased* `FsmModel` uses integer ids and name tables. Code that works
   on one machine type stays typed. Code that must mix machines of different
   types (equivalence, composition) or that only needs names (diagrams) is erased.

```text
machine / build / init+add ──► FsmMachine[S,T,G,E] ──toModel──► FsmModel
                                   │   │                         │  │  │
                     step, start ◄─┘   └► verify (typed)         │  │  └► toMermaid, toDot
                     FsmDriver                                   │  └► compare, equivalent
                                          verify (erased) ◄──────┤
                                                 ▲               └► compose ──► FsmProduct
                                                 └──────────────── toModel ◄───────┘
```

## Modules

Each arrow lists direct project imports. The right side omits the `fsm_` and
`private/` prefixes. Only the last three rows need Chronos; `private/shared` is
the only module that imports `std/atomics`.

```text
leaf      private/{idents, nodes, origins, subsets, uml_internal}
          private/constraints            ──► subsets
          private/{hooks, identuse}      ──► nodes
core      fsm_core                       ──► constraints, hooks, idents, origins, subsets
          private/{shared, scheduler}    ──► core
          private/texts                  ──► core, subsets
          private/parts                  ──► core, nodes
erased    fsm_erasure                    ──► core, constraints, subsets, texts
          private/modelops               ──► core, erasure, constraints, texts
          private/circuit                ──► core, erasure, constraints, modelops, texts
          private/layout                 ──► core, erasure
analysis  fsm_render                     ──► core, erasure, modelops, subsets, texts
          fsm_verification               ──► core, erasure, render, constraints, modelops, subsets, texts
          fsm_equivalence                ──► core, erasure, constraints, modelops, subsets, texts
          fsm_composition                ──► core, erasure, verification, circuit, layout, modelops, texts
          fsm_coverage                   ──► core, render, subsets, texts
notation  fsm_uml                        ──► core, nodes, origins, parts, subsets, uml_internal
          private/contract               ──► nodes, parts
          fsm_declaration                ──► core, uml, verification, contract, nodes, parts, uml_internal
hooks     private/hookgen                ──► core, identuse, nodes, parts
          fsm_implementation             ──► hookgen, parts
async     private/drivegen               ──► core, hookgen, identuse, nodes, parts, scheduler, shared, subsets, Chronos
          private/futures                ──► scheduler, Chronos
          fsm_driver                     ──► core, erasure, implementation, circuit, drivegen, futures,
                                             hookgen, hooks, modelops, parts, scheduler, shared, subsets, Chronos
```

`fefsm.nim` re-exports the core modules, but not composition and the driver. Of
`fsm_erasure` it exports only the types of a model, `toModel`, `validateModel`,
and `checkModel`. `fsm_composition` and `fsm_driver` both share circuit types
through `private/circuit`, so the driver does not import the product search of
`compose`. Modules in `private/` are not public API. A symbol exported from one
of them can be renamed unless a public module re-exports it: `fsm_core` exports
`FsmMaxSatNodes` (`private/constraints`), `fsm_erasure` exports `SatOutcome`
(`private/constraints`), `fsm_uml` exports `FsmGuardTerm`, `FsmStateMark`, and
the four `FsmArrow*` types (`private/uml_internal`), `fsm_composition` exports
`private/circuit` except `makeVerifiedCircuit`, and `fsm_driver` exports
`private/shared`, `FsmVerifiedCircuit` / `circuitOf` / `isVerified`
(`private/circuit`), and `FsmScheduler` / `new` / `cascade` / `limit` /
`livelocks` / `FsmLivelock` / `FsmLivelockKind` (`private/scheduler`).
Each private file opens with its invariants.

## The macro pipelines

**`machine`** builds one `Contract` in `private/contract`. The emitters in
`fsm_declaration` read it without changing it.

| Step | What it does | Where |
| --- | --- | --- |
| Scan | Collects directives, aliases and guards from constraints and arrows | `contract.scan` |
| Validate | Resolves states and triggers and checks name kinds | `contract.validate` |
| Declare | Emits the enums, machine type and free-name checks (no operators) | `emitDeclarations` |
| Build | Emits the verified constant or builder `func` | `emitConstant`, `emitBuilder` |

The guard enum follows the `guards` line when present. Otherwise the first
occurrence of each guard in source order determines its position, whether it
appears in a constraint or an arrow. A parameterized block contains Nim code.
`rewrite` qualifies its names while a `Scope` (`private/nodes`) tracks locals
and groups that hide machine names. Single-effect expressions wrap dynamic
locals in `fefsmEffectSet`, and chained `/` is rejected at compile time.

`machine private` runs the same steps with `MachineNames.exported = false`.
`emitBuilder` adds a `verify` of the result in a debug build and with
`-d:fefsmVerifyBuilders`, unless the block is `unchecked`.

**`notation` and `useNotation`** (`fsm_uml`) declare the arrow operators (`--`,
`!`, `[]`, `/`, `entry`, `exit`) for standalone arrow expressions outside
`machine`, `build`, and `addText`. Neither `machine` nor `useNotation` exports
`--` overloads across module boundaries. `build` and `addText` bind
`private/uml_internal`'s `fefsmSource` directly, so they work without calling
`notation(...)` first.

**`implement` and `drive`** share the head and clause parsers and the hook
emitters of `private/hookgen`. Each `implement` or `drive` becomes a
`HookTarget` (what is bound) and `HookClauses` (the code), and `emitContextHooks`
gives `holds`, `runEffect` and `unhandled`. `drive` parses the rest of its block
into a `DriveSpec` (`private/drivegen`) and emits activities, timers, callbacks
and the constructor `newName`. Generated hooks read the live context through
`FsmLiveBox.value` for both `ref` and value contexts so hooks never hold the
driver itself.

A timer clause says by its keyword what its subject is: `after`/`at` take
states, and `afterGroup`/`atGroup` take a group name (`TimerClause.isGroup`).
For a constant machine the check runs at compile time; for runtime machines it
runs in the constructor. `groupInStateTimer` refuses passing a group name to
`after`/`at`.

**Rules for all macros**

- An error must name a node of the user, so the compiler reports the user's line.
- The first error wins, so the order of checks is behavior.
- Generated code refers to the library through `bindSym` so selective imports
  always compile.
- `quote` and new nodes take line info from the compiler; use `withPlace` or
  `copyLineInfo` for any node that can appear in an error message.

**Rule for all generic code and templates:** qualify overloaded library calls
(`fsm_core.transitions(m, state)`, `algorithm.sort(rows)`, `system.incl`,
`system.excl`, `system.card`, `system.ord`, `system.add`, `system.len`,
`system.high`, `system.pop`, `system.swap`, `system.items`, `system.pairs`,
`system.mitems`, `system.contains`), use the set helpers
in `private/subsets` (`has`, `isPartOf`, `isStrictPartOf`, `setUnion`,
`setDiff`, `setInter`, `setEqual`, `setEmpty`), and iterate enums/sets with
`enumValues` / `setMembers` so caller-defined overloads (including `low`,
`high`, `len`, `ord`, `contains`, `incl`, `excl`, `<=`, `<`, `+`, `-`, `*`,
`==`, `items`, `pairs`, `pop`, `swap`, or `add`) cannot hijack them
(`test_names` tests this).

## Run-time contracts

**One step** (`fsm_core`): `resolve` picks the first transition whose trigger and
guards match, evaluating each guard at most once. Set iteration uses
`setMembers` (`countTrailingZeroBits` over 1/2/4/8-byte words), so firing effects
and checking guards is `O(members)` rather than `O(enum size)` for enums up to
64 values. Exit effects of the state and exited groups (inner first) run, the
state updates, then transition effects and entered group/state entries (outer
first) run. Hand-written 3-arg `runEffect`/`holds` with a mismatched event type
fail at compile time via `refuseWrongHookEvent`.

`-d:fefsmCheckConstraints` enables guard checks in `resolve` even in release
and danger builds (taking precedence over `-d:fefsmNoConstraintCheck`). The DPLL
solver (`private/constraints`) computes the connected closure on the stack
(`closureOf`) and allocates its explicit heap stack lazily only when an
`exhaustive` or `oneOf` clause actually branches on two or more open guards,
keeping unit-propagation paths zero-allocation (`test_core` verifies zero
allocations with `-d:nimAllocStats` in both debug and release builds).

**Verified live circuits** use `FsmCircuit` (`initCircuit`, `addPart`, `wire`,
`addWire`) passed through `verified(net)` (compile time) or `verifyCircuit(net)`
(runtime) to construct an unforgeable `FsmVerifiedCircuit` token. `bindCircuit`
requires that token, validates every driver's machine, shared scheduler, `Fresh`
phase, and (when `not net.open`) absence of timers emitting wired triggers before
installing any wire, returning a `FsmLiveCircuit[D]` handle with `live.start()`,
`live.pause(grace)`, `live.resume()`, and `live.close(grace)`.

**The scheduler** (`private/scheduler`) runs one job at a time across strict
priority queues: `starts`, `internal`, `startEvents`, `settle`, `external`.
`cascade` takes a synchronous `proc() {.gcsafe, raises: [].}` closure, so
recoverable exceptions, `await`, `break`, `continue`, and `?` early returns are
rejected by Nim's type checker rather than AST exit-rewriting. Only a `Defect`
can unwind out of `cascade`. Outside of a job, the outermost `cancelHold` then
discards the batch without running callbacks. Inside a running job (`busy`) it
keeps the batch, because the queues hold other jobs of the cascade too; `drain`
clears all queues only when the defect leaves the job uncaught.

A cascade over `limit` counted steps (or `max(4 * limit, 64)` queued jobs) is a
livelock and raises nothing:

1. The refused step does not mutate state; `nameRefused` records
   `"State -- Trigger"` in `FsmLivelock.refused` (empty for `Jobs`).
2. `discardCascade` takes all queued events out of the queues before calling any
   `onDrop` callback (so `droppedJobs` is exact and posts from `onDrop` only
   increment `dropped`), cancels queued starts (`loseStarts`), and collects all
   drivers registered via `markStepped` in the active cascade.
3. The scheduler increments `abortGen`, clears its queues, and exits `busy`.
4. `finishLivelock` transitions **every** running stepped driver to `Paused`
   (closing its visits and cancelling activities/timers) before firing any
   `onPause` hook, then calls `onLivelock(report)`. The owner decides whether to
   `resume` or `close` each driver (`restore` takes a fresh driver only). A
   second livelock inside `onPause` or `onLivelock` raises `AssertionDefect`.

**The life of a driver** (`fsm_driver`):

| Phase | How the driver got there |
| --- | --- |
| `Fresh` | New, or its first start was lost or paused before it ran |
| `Starting` | `start` or `resume` queued a job that has not run |
| `Running` | The job runs or ran (`takeStart` if not `begun`, else `onResume`) |
| `Paused` | `pause`, `pauseAt`, `restore`, a livelock pause, or a `resume` taken back |
| `Final` | The machine entered a final state (`leaveMachine` + `endFinal`) or `restore` put it there |
| `Closed` | `close`, from any other phase. Nothing leaves it |

`FsmDriver` stores state timers in flat `delays`/`deadlines` sequences rather
than per-state arrays (`680 B/driver` for 10,000 64-state drivers sharing one
`FsmSharedMachine`), and deduplicates pending settle jobs per driver via
`settleQueued` + `settleAbortGen`. Under `Sequential` handoff, `ActivityHandle`
records `cancelledAt: Moment` and `reported: bool` so `watchHandoff` measures
`handoffGrace` from cancellation across rapid visits (`graceLeft` in
`private/futures`) and reports each stuck activity at most once; visits ending
while `waitingHandoff` on a state with an activity increment `skippedActivities`,
and steps with `not fired.handled` (including triggers the state does not accept)
increment `unhandledEvents`.

**Memory:** generated callbacks hold `FsmLiveBox[C]` and never the driver.
An activity callback holds the driver, and the driver lets go of it when the
activity ends. An open `pauseAt` or `waitFinal` is a reference cycle of one
driver. The driver holds the future, and the cancel callback of the future holds
the driver. The cycle ends with the future, or with `d.close()`. Wires between
drivers form cycles broken by `live.close()` / `d.close()`. `FsmSharedMachine`
(`private/shared`) is an atomically refcounted immutable box shared across
drivers and threads.

## Twins that must agree

Some code exists twice on purpose. A change on one side needs the other.

| Twins | Shared part | Test |
| --- | --- | --- |
| `verify(FsmMachine)` and `verify(FsmModel)` | finding texts (`private/texts`), solver (`private/constraints`) | `test_verify` (60 random machines + 25 constraint seeds) |
| `lines(FsmMachine)` and `lines(FsmModel)` | `constraintClauses`, `private/texts` | `test_verify`, `test_render` |
| Cascades of `compose` and of live drivers | scheduler queue priority & wire order | `test_differential` |
| Arrow rewriters of `fsm_uml` and `fsm_declaration` | helpers in `private/nodes` | `test_notation`, `test_declaration` |
| Nim library and the manual simulator | generated `docs/assets/data.js` | `nimble docs` |

Only `toModel` refuses an enum that does not begin at 0 (`countOf` in `fsm_erasure`).
The typed core does not check it, so typed code must not assume `ord(x)` starts at
0. Why `verify(FsmMachine)` does not delegate to `verify(toModel(m))`: the typed
engine avoids `toModel` string/table allocation and `FsmBits` indirection where it
matters most — compile-time `machine` / `verified` checks in the Nim VM and
parameterized configuration sweeps at runtime. Measured quiescently with
`benchmarks/bench_analysis.nim` (Nim 2.2.6 `-d:release`, 6 guards with `oneOf` +
`implies`):

| Machine size | Runtime `verify` (typed vs `toModel`+erased) | Compile-time VM `verify` (typed vs `toModel`+erased) |
| --- | --- | --- |
| 4 states | 0.005 ms vs 0.040 ms (7.7×) | 2.7 ms vs 7.5 ms (2.8×) |
| 40 states | 0.094 ms vs 0.662 ms (7.0×) | 40.2 ms vs 83.4 ms (2.1×) |
| 100 states | 0.239 ms vs 1.276 ms (5.3×) | 89.2 ms vs 183.2 ms (2.1×) |

## Algorithmic bounds & totality

- **Total analysis:** `verify` (typed + erased) reports `TooManyGuards` and
  `SatLimitExceeded` instead of raising (omitting `Unreachable`/`Trap`/`DeadEnd`
  when incomplete). `compose` caps guard-branch expansion per cascade at 65,536
  outcomes (`TooManyBranches`) and reports `TooManyGuards` instead of raising.
  `compare` reports limits via `invalid = true`.
- **Single-pass verification & pruned Gray-code search:** Both `verify` engines
  enumerate each `(state, trigger)` once per phase using connected-component
  clause filtering (`restrictedClauses`) and prefix-pruned Gray-code iteration,
  with `O(S + E)` reverse-BFS for `Trap` and `DeadEnd` and a shared report-wide
  witness-path budget (`FsmMaxReportHops = 1_048_576`) so huge finding chains
  never blow up quadratically in RAM.
- **Hopcroft-Karp equivalence:** `compare` / `equivalent` maintains a union-find
  over state pairs so bisimulation completes in `O(n log n)` pairs (`< 1 ms` on
  255 vs 256 coprime rings).
- **Compact bitsets, sink moves & bounded 2-row LCS:** `FsmBits` stores bits `0..63`
  inline in `inline0: uint64` with overflow `extra: seq[uint64]`; `toModel` and
  `verify` take `sink FsmProduct` to move large tables without copying; `diff`
  uses a 2-row 1-bit/cell LCS capped at `2^30` line pairs (128 MiB) with equal-suffix
  trimming and a remove/add fallback instead of an unbounded `O(N * M)` matrix.
- **`checkModel` and `checkCircuit`** return all structural errors as strings;
  `validateModel` and `compose` raise on the first error.
- **`FsmCodeOrigin`** compares and hashes only `file` and `line`; `path` and
  `column` serve tools like `toLcov` (with `path` stripped in `-d:release` and
  `-d:danger` unless `-d:fefsmFullPaths` is set).

## Where to look

| You want to change | Start in |
| --- | --- |
| The arrow syntax | `fsm_uml` (operators, `namedArrow`), then `fsm_declaration.arrowOf` |
| A directive of `machine` | `private/contract.scanDirective`, then `rewriteDirective` |
| A rule of `verify` or its text | both engines in `fsm_verification`; `private/texts` |
| A guard constraint or SAT pruning | `private/constraints` (`solveIterative`, `restrictedClauses`), `fsm_core` |
| A clause of `drive` | `private/drivegen.parseClause`, then its emitter |
| The hooks of `implement` and `drive` | `private/hookgen` |
| "Does this effect read the event?" | `private/identuse` |
| Order or bounds of a cascade | `private/scheduler` and `fsm_composition.expand` |
| Timers, visits and their handoff | `fsm_driver` (`settle`, `openVisit`, `watchHandoff`), `private/futures` |
| `start`, `pause`, `resume`, `close` and the phase | `fsm_driver` (`startJob`, `beginPause`, `beginClose`, `leaveMachine`, `endStep`) |
| What a livelock pauses and reports | `private/scheduler` (`discardCascade`, `finishLivelock`), `fsm_driver.markStepped` |
| Shared atomic machine box | `private/shared` |
| Product ID packing | `private/layout` |
| Diagrams, `lines` and 2-row LCS `diff` | `fsm_render` |
| Coverage, `report` and `toLcov` | `fsm_coverage` |
| Typed circuit builders, `verified`, `checkCircuit` | `private/circuit`, `fsm_composition` |

## Before you send a change

- `nimble test`, `nimble examples`, and `nimble docs` when the manual can change.
  `nimble bench` when `fsm_core`, `fsm_driver`, or analysis changes.
- Core modules must compile without Chronos: `-d:fefsmNoChronos` for the tests.
- Run `tests/test_core.nim` with `-d:nimAllocStats` (debug and release).
- Error messages, finding texts and diagrams are contracts; tests compare them
  letter by letter.
- Core `fefsm` is SemVer-frozen at 3.x; `fefsm/fsm_driver` is marked experimental.
