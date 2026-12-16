## `fefsm` is a Nim library for extended finite state machines written in UML
## arrow notation.
##
## A `FsmMachine` is a pure value: it stores states, transitions, regions, and
## guard constraints without holding runtime state or closures. This allows
## machines to be verified at compile time, printed, diffed, rendered to
## Mermaid or Graphviz DOT, checked for behavioral equivalence, and composed
## into multi-machine circuits.
##
## * Import `fefsm` for core machines, the `machine` and `implement` macros,
##   verification, rendering, coverage, and equivalence checking.
## * Import `fefsm/fsm_scheduler` for the pure-Nim (zero-dependency) `FsmScheduler`
##   handle and `cascade` boundary helper (also re-exported by `fefsm/fsm_driver`).
## * Import `fefsm/fsm_driver` to run machines asynchronously with `chronos`
##   (including the `drive` macro, visits, activities, timers, and cascades).
## * Import `fefsm/fsm_composition` to wire multiple machines into a `FsmCircuit` and
##   compute their product and cross-machine diagnostics.

import
  fefsm/[
    fsm_core, fsm_uml, fsm_declaration, fsm_implementation, fsm_verification, fsm_render, fsm_coverage, fsm_erasure,
    fsm_equivalence,
  ]

export
  fsm_core, fsm_uml, fsm_declaration, fsm_implementation, fsm_verification, fsm_render, fsm_coverage, fsm_erasure,
  fsm_equivalence
