## `fefsm` is a Nim library for extended finite state machines written in UML
## arrow notation.
##
## A `FsmMachine` is a pure value: it stores states, transitions, groups, and
## guard constraints without holding runtime state or closures. This allows
## machines to be verified at compile time, printed, diffed, rendered to
## Mermaid or Graphviz DOT, checked for behavioral equivalence, and composed
## into multi-machine circuits.
##
## * Import `fefsm` for core machines, the `machine` and `implement` macros,
##   verification, rendering, coverage, and equivalence checking.
## * Import `fefsm/fsm_erasure` to read or build a type-erased `FsmModel` by hand:
##   the bitset `FsmBits`, the ordinals of the enums, and the constraint solver.
##   `fefsm` itself gives only the types of a model, `toModel` and its checks.
## * Import `fefsm/fsm_composition` to wire multiple machines into a `FsmCircuit` and
##   compute their product and cross-machine diagnostics.
## * Import `fefsm/fsm_driver` to run machines asynchronously with `chronos`: the
##   `drive` macro, activities, timers, the lifecycle of a driver, and the
##   `FsmScheduler` that drivers share. `bindCircuit` runs a circuit that
##   `verified(net)` or `verifyCircuit(net)` has checked.

import
  fefsm/[
    fsm_core, fsm_uml, fsm_declaration, fsm_implementation, fsm_verification, fsm_render, fsm_coverage, fsm_erasure,
    fsm_equivalence,
  ]

export
  fsm_core, fsm_uml, fsm_declaration, fsm_implementation, fsm_verification, fsm_render, fsm_coverage, fsm_equivalence
export
  fsm_erasure.FsmModel, fsm_erasure.FsmModelTransition, fsm_erasure.FsmModelGroup, fsm_erasure.toModel,
  fsm_erasure.validateModel, fsm_erasure.checkModel
