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
`private/` prefixes. Only the last three rows need Chronos.

```text
leaf      private/{constraints, idents, nodes, origins, subsets, uml_internal}
          private/{hooks, identuse}      ──► nodes
core      fsm_core                      ──► constraints, hooks, idents, origins
          private/{texts, scheduler}    ──► core
          private/parts                 ──► core, nodes
erased    fsm_erasure                   ──► core, constraints
          private/modelops              ──► core, erasure, constraints, texts
          private/circuit               ──► core, erasure, constraints, modelops, texts
analysis  fsm_render                    ──► core, erasure, modelops, texts
          fsm_verification              ──► core, erasure, render, modelops, subsets, texts
          fsm_equivalence               ──► core, erasure, modelops, subsets, texts
          fsm_composition               ──► core, erasure, verification, circuit, modelops, texts
          fsm_coverage                  ──► core, render, texts
notation  fsm_uml                       ──► core, verification, nodes, origins, parts, uml_internal
          private/contract              ──► nodes, parts
          fsm_declaration               ──► core, uml, verification, contract, nodes, parts, uml_internal
hooks     private/hookgen               ──► core, identuse, nodes, parts
          fsm_implementation            ──► hookgen, parts
async     private/drivegen              ──► core, hookgen, identuse, nodes, parts, scheduler, Chronos
          private/futures               ──► scheduler, Chronos
          fsm_driver                    ──► core, erasure, implementation, circuit, drivegen, futures,
                                            hookgen, hooks, modelops, parts, scheduler, Chronos
```

`fefsm.nim` re-exports the core modules, but not composition and the driver. Of
`fsm_erasure` it exports only the types of a model, `toModel` and the two checks.
`fsm_composition` and `fsm_driver` both read a circuit through `private/circuit`,
so the driver does not import the product search of `compose`. Modules in
`private/` are not public API. A symbol that is exported from one of them can be
renamed, unless a public module re-exports it: `fsm_composition` exports all of
`private/circuit`, and `fsm_driver` exports `FsmScheduler`, `new`, `cascade`,
`limit`, `livelocks` and the report of a livelock from `private/scheduler`. Each
private file opens with its invariants.

## The macro pipelines

**`machine`** builds one `Contract` in `private/contract`. The emitters in
`fsm_declaration` read it without changing it.

| Step | What it does | Where |
| --- | --- | --- |
| Scan | Collects directives, aliases and guards from constraints and arrows | `contract.scan` |
| Validate | Resolves states and triggers and checks name kinds | `contract.validate` |
| Declare | Emits the enums, machine type, free-name checks and notation | `emitDeclarations` |
| Build | Emits the verified constant or builder `func` | `emitConstant`, `emitBuilder` |

The guard enum follows the `guards` line when present. Otherwise the first
occurrence of each guard in source order determines its position, whether it
appears in a constraint or an arrow. A parameterized block contains Nim code.
`rewrite` qualifies its names while a `Scope` (`private/nodes`) tracks locals
and groups that hide machine names.

`machine private` runs the same steps. `MachineNames.exported` is false, so
`visibleName` leaves the export marker out, and `useNotation` replaces
`notation`. Nothing is exported, so such a machine can stand in a local scope.
`emitBuilder` adds a `verify` of the result in a debug build and with
`-d:fefsmVerifyBuilders`, unless the block is `unchecked`.

**`notation`** (`fsm_uml`) declares the exported `--`, and for the calling module
also `!`, `[]`, `/`, `entry` and `exit` on the enums of the machine. `useNotation`
declares all of them for the calling scope and exports none, for a module that
imports the enums. Three rules keep the operators free of conflicts with other code:

- They are not exported. Two modules can have machines that share an enum, and
  equal operators from both would be ambiguous in a module that imports them.
- Their first parameter has the form `[X: S]` and not `S`. So a module can still
  declare a routine such as `entry(state: S)`, and that one wins.
- Each set of operators is declared one time for its types in a module
  (`fefsmHasOperators`), because two machines of a module can share an enum.

The macros bind operators of `private/uml_internal` that take each enum. No public
module exports those, so an arrow outside of `machine`, `build` and `addText` always
uses the typed ones.

**`build` and `addText`** (`fsm_uml`) rewrite arrows for a machine type that
exists. They read the names from the enums and need no contract.

**`implement` and `drive`** share the head and clause parsers and the hook
emitters of `private/hookgen`. Each `implement` or `drive` becomes a
`HookTarget` (what is bound) and `HookClauses` (the code), and `emitContextHooks`
gives `holds`, `runEffect` and `unhandled`. `drive` parses the rest of its block
into a `DriveSpec` (`private/drivegen`) and emits activities, timers, callbacks
and the constructor `newName`. The outer macro takes its arguments untyped and
calls an inner one (`implementFor`, `driveFor`) whose machine argument is typed.

A timer clause says by its keyword what its subject is. `after` and `at` take
states, and `afterGroup` and `atGroup` take the name of a group, which
`TimerClause.isGroup` marks. Nothing guesses. For a constant machine the check of
the subject runs in the compiler, and for each other form in the constructor
(`checkCode`). The state set of a group has the name of the group, so `after` with
that name would compile and give each state a timer of its own. `groupInStateTimer`
refuses it.

**Rules for all macros**

- An error must name a node of the user, so that the compiler reports a line of
  the user.
- The first error wins, so the order of the checks is behavior.
- Generated code refers to the library through `bindSym`. It must compile in a
  module that imports only the macro.
- `quote` and new nodes take their line info from the compiler, not from you.
  Use `withPlace` or `copyLineInfo` for a node that can appear in a message.

**Rule for all generic code and templates:** the compiler looks up an overloaded
name again in the module of the caller, so a more exact overload there would win.
Put the module in front of such a name (`fsm_core.transitions(m, state)`,
`algorithm.sort(rows)`). A name with one meaning is bound where it stands. Hooks
such as `holds`, and `$` of an enum, are open on purpose. `$` of a library type or of
a set is not: write ``fsm_render.`$`(arrow)``, and `bracedSet(triggers)` of
`private/texts`. `test_names` declares colliding overloads.

## Run-time contracts

**One step** (`fsm_core`): `resolve` picks the first transition whose trigger and
guards match, and evaluates each guard at most one time. Then the exit effects of
the state and of the groups that it leaves (inner first) run, the state changes,
and the transition effects and the entry effects (outer groups first) run. An
internal transition runs only its own effects. Exit, entry and start effects never
receive the event. `stepEffects` of `fsm_erasure` gives the same order for a model.

`-d:fefsmCheckConstraints` enables guard checks in `resolve` even in release
and danger builds. It takes precedence over `-d:fefsmNoConstraintCheck`.

**Circuit binding** uses the `FsmCircuit` from `initCircuit`, `addPart` and typed
`wire` or `addWire`. `verify(product)` combines composition and model findings.
`bindCircuit` checks the named tuple against the erased parts (without the source
locations) and the shared scheduler before installing any wire. It takes a driver
one time, and only while it is `Fresh`. `startCircuit` and `closeCircuit` take the same
tuple and need no circuit. The driver allocates its effect table on the first
wire. After hooks finish, it replays the ordered phases of `startEffectsOf` or
`stepEffects`, preserving repetitions and fan-out order. Payload factories belong
to direct wires. The product models triggers only.

**The scheduler** (`private/scheduler`) runs one job at a time. It always takes the
next job from the first queue that is not empty: starts, internal events, start
events, settle jobs, external events. So a cascade ends before the next outside
event begins, and a driver opens its visits only when the cascade is over.
A step counts toward `limit` when a transition can take the trigger, even if its
guards reject it. A separate job limit bounds cascades without such steps.

A cascade over a bound is a livelock, and it raises nothing. `countStep` marks the
cascade, the driver returns before it changes anything, and the running loop stops.
Then, in this order:

1. The refused job and each queued event go to their `onDrop` while the scheduler is
   still busy, so a post from there only counts as a drop, and `start` and `resume`
   do nothing. The loop takes all jobs from the queues first, so `droppedJobs` counts
   no job that a callback adds.
2. The scheduler increments `abortGen` and resets its queues and flags. The queued
   starts are not lost, so `lostStartGen` stays, and `phase` says `Starting` for each
   driver that waits for one of them.
3. `onLivelock` runs, if it is set.
4. The queued starts and the settle jobs of the failed cascade run again. They carry
   no event, and each does nothing when its driver does not need it any more. So a
   running driver opens its visits, a queued start still runs, and a driver that the
   hook paused or closed stays as it is.

An event that an activity returned is always the first job of a cascade, because the
event loop calls the driver. So the callback of the activity marks the whole cascade
(`ownCascade`), and `settle` finds the mark in step 4 when that cascade became the
livelock. It halts the activity when the state is the one where the activity ran, or
when the livelock is the second one in a row (`livelocked`). A driver that ends in
another state gets the activity of that state one time. Without this rule a prompt
activity would begin the same livelock again in each poll, with a clean scheduler
between them.

A second livelock in step 3 or 4 raises `AssertionDefect` (`LivelockStage`). Else two
livelocks could take turns for ever. The counter `livelocks` survives the reset.

If a defect of a hook interrupts the loop, it discards the queued work without a
callback and increments `abortGen` and `lostStartGen`, even if the failing job had
already emptied the queue. A defect that leaves `onLivelock` or the recovery loses the
starts too, and counts. A driver that waits for a start keeps a `StartStamp`, and
`isStartLost` compares it with the count: with another one the start is lost, and `phase`
is what it was before the call. A loss inside of `onLivelock` has a count of its own
(`lostInReport`), because the starts of the failed cascade are not in the queue then. A
running driver can be without its visits after a defect, and `start` opens them. The
visits of a state that the machine has left are over all the same (`endLeftVisits`).

**No code of the user runs while an exception is in flight.** It could start
asynchronous code, and that ends in a crash on Nim 2.2.0. So a `finally` in the driver
only changes state, cancels futures, or gives a job to `callSoon`:

- `cascade` ends with `cancelHold` when an exception leaves its block. The outermost
  hold drops all queues and counts as a defect does. An inner one drops nothing, and
  neither does one inside a job: the outermost block or the running loop owns the
  queues. At a `return`, a `break` or a `continue` the batch runs (`release`), and at the
  end of the block it runs behind the `finally`.
- `payHooks` calls `onPause` and `onClose` only after a sound step. After a defect it
  forgets the pause and releases a closed driver.

A `finally` in Nim cannot tell these cases apart. `getCurrentException` also gives the
exception of a handler around the block, or an old one that a `raise e` left behind. So
the macro `markExits` puts a mark before each `return`, `break` and `continue` that
leaves the block (`withExitMarks` in `private/nodes`), and a way out with no mark is an
exception. `isLeaving` has the two cases where a mark is wrong by the end of the block.
The macro reads the code before the compiler expands it, so it cannot see a `return` that
a template adds. A handler can also call `start` or end a block: `drain` puts its
exception back, because a new asynchronous proc clears it before Nim 2.2.6.

**The life of a driver** (`fsm_driver`):

| Phase | How the driver got there |
| --- | --- |
| `Fresh` | New, or its first start was lost or paused before it ran |
| `Starting` | `start` or `resume` queued a job that has not run |
| `Running` | The job runs or ran: the start transition for a driver that has not `begun`, and `onResume` for each other one |
| `Paused` | `pause` or a `pauseAt` on a running driver, `restore`, or a `resume` that was lost or paused before it ran |
| `Final` | The machine entered a final state (`leaveMachine`, then `endFinal` for the open futures), or `restore` put it there |
| `Closed` | `close`, from each other phase. Nothing leaves it |

`life` is the stored phase, and the public `phase` also knows a lost start. Only
`leavePhase`, the start job, `leaveMachine` and `restore` write it. A `pause` on a
`Starting` driver only goes back to `origin`, since no visit is open and no hook ran. So
`Paused` always means that the driver has `begun`: `start` alone runs the start
transition, and `resume` alone runs `onResume`. `begun` still tells a `Closed` driver
that ran from one that never did.

`startGen` makes a queued start that a `pause` or a `close` took back harmless. The
number of a `Visit` does the same for the timers of an old visit. The state and each
group have a `Visit`, and one set of procs opens and ends both kinds by slot. `settle`
runs after each cascade: it opens the visits that are not open and starts the
activity. With `Sequential` handoff it waits until the cancelled activity has ended.

The hooks `onPause` and `onClose` run at the end of a step (`payHooks`), after
`onStep`, when a hook of the machine or a wire called `pause` or `close` in it. The
order of the two is the order of the calls. Each `onPause` follows a start transition
or an `onResume` that ran, so a start that was taken back calls no hook. A step has one
frame, for `handleEvent` and `takeStart` alike: `leaveMachine` ends the part in which the
machine runs hooks, and `endStep` ends the step.

`snapshot` counts unfinished futures without changing the lists. With
`onHandoffStall` set, `handoffGrace` arms one timer in a visit that waits. A handoff names the
cancelled activity it waits for (`blocker`). The end of that one posts a `settle`,
which waits for the next or starts the activity, so it does not matter who prunes
the list of ending activities, or if the visit is another one by then. `waitEnding` treats Chronos
cancellation as grace expiry for both `pause` and `close`. It removes callbacks
from pending futures and cancels its own timer.

A `cancelCallback` that clears itself frees what its closure captured while it still
runs. So it copies the captured references first and uses the copies.

**Memory:** generated callbacks hold the context cell (`FsmLiveBox`) and never the
driver. The callback of an activity holds the driver, and the driver holds the
callback so that `close` can take it off. The callback removes itself from the
driver when it runs, so a driver that nobody closes is still no reference cycle
under `--mm:arc`. Wires can hold drivers in both directions, and only `close` (or
`closeCircuit` for all of them) breaks that cycle. The machine is one atomically counted, immutable box for all
drivers and threads.

`close` sets the phase before `onClose` runs, so no hook can start the driver
again, and then releases hooks, wires, timer registrations and open requests. In
a step, which includes its wires, it leaves both to the end of the step. So it does
in `onStep` when the step still owes `onPause`. The cancelled
activities stay in the driver without their callbacks until they end: `snapshot`
counts them, and a later `close` waits for them. Because any hook can call
`close`, the driver calls each hook through `heldCallback`: the closure must
outlive the field that holds it.

## Twins that must agree

Some code exists two times on purpose. A change of one side needs the other.

| Twins | Shared part | Test |
| --- | --- | --- |
| `verify(FsmMachine)` and `verify(FsmModel)` | text of findings in `private/texts` | `test_verify` |
| `lines(FsmMachine)` and `lines(FsmModel)` | `constraintClauses`, `private/texts` | `test_verify`, `test_render` |
| Cascades of `compose` and of the drivers | order of the scheduler queues | `test_differential` |
| Arrow rewriters of `fsm_uml` and `fsm_declaration` | helpers in `private/nodes` | `test_notation`, `test_declaration` |
| Nim library and the simulator of the manual | generated `docs/assets/data.js` | `nimble docs` |

The typed `verify` does not delegate to the erased one, for two reasons. It runs
in the VM of the compiler for each `machine`, where the conversion to a model and
the bit sets of the model take about 3.4 times as long (8 to 40 states, 4 to 12
triggers, Nim 2.2.6). And `toModel` needs enums without holes, but `verify`
accepts trigger and guard enums with holes.

## Checks that raise and checks that report

`checkModel` and `checkCircuit` return each error as text. `validateModel` and
`compose` raise the first one, so the order of the checks is behavior. A check
must not raise: `trySolveGuardConstraints` reports a search that is too large, and
`solveGuardConstraints` raises for it.

`FsmCodeOrigin` compares and prints only `file` and `line`. `path` and `column` are
detail for tools such as `toLcov`, so they change no finding and no merged row.
`hash` uses the two fields of `==`. A release build leaves `path` empty
(`private/origins`), because a constant machine would carry it into the binary.

`compare` keeps the counterexample trace alongside its message, and `equivalent` is
its yes or no. A message that tells of the inputs and not of the behavior sets `invalid`:
a name view that merges two names, and contradictory guard constraints. `refused` sets it,
and so does `checkConstraintsMatch`, for a view that merges two guards of a constraint.
`lines` and `diff` give the whole machine unless `full = false`.
`toLcov` groups distinct covered transition–trigger pairs by source line.

## Where to look

| You want to change | Start in |
| --- | --- |
| The arrow syntax | `fsm_uml` (operators, `namedArrow`), then `fsm_declaration.arrowOf` |
| A directive of `machine` | `private/contract.scanDirective`, then `rewriteDirective` |
| A rule of `verify` or its text | both engines in `fsm_verification`; `private/texts` |
| A guard constraint | `private/constraints` (solver), `fsm_core` (`addExclusive`, ...) |
| A clause of `drive` | `private/drivegen.parseClause`, then its emitter |
| The hooks of `implement` and `drive` | `private/hookgen` |
| "Does this effect read the event?" | `private/identuse` |
| Order or bounds of a cascade | `private/scheduler` and `fsm_composition.expand` |
| Timers, visits and their handoff | `fsm_driver` (`settle`, `openVisit`, `watchHandoff`), `private/futures` |
| `start`, `pause`, `resume`, `close` and the phase | `fsm_driver` (`startJob`, `beginPause`, `beginClose`, `leaveMachine`, `endStep`) |
| What a livelock drops and what runs again | `private/scheduler` (`discardCascade`, `recover`), and `settle` for the activity |
| What an exception does to a cascade | `private/scheduler` (`runJobs`, `cancelHold`) |
| The ways out of a `cascade` block | `private/scheduler` (`isLeaving`, `leaveBlock`), `private/nodes` (`withExitMarks`) |
| Diagrams, `lines` and `diff` | `fsm_render` |
| Coverage and its LCOV export | `fsm_coverage` |
| Typed circuit builders, their checks and diagrams | `private/circuit` (`addPart`, `wire`, `checkCircuit`, `toMermaid`) |
| The product and its report | `fsm_composition` (`compose`, `verify`) |

## Before you send a change

- `nimble test`, `nimble examples`, and `nimble docs` when the manual can change.
  `nimble bench` when `fsm_core` or the driver changes.
- Core modules must compile without Chronos: `-d:fefsmNoChronos` for the tests.
- Error messages, finding texts and diagrams are contracts. The tests compare
  them letter by letter.
- A patch release changes no public symbol and no inferred effect of one.
