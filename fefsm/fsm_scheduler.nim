## Pure-Nim FIFO cascade scheduler (`FsmScheduler`, `cascade`).
##
## Coordinates serialized multi-machine cascades bounded by `FsmMaxCascadeSteps`
## without depending on `chronos`. Re-exported by `fefsm/fsm_driver`.

{.push raises: [].}

import ./fsm_core
import ./private/scheduler

type
  FsmScheduler* = scheduler.FsmScheduler
    ## Runs driver steps in serialized FIFO cascades.
    ## Startup transitions and their cascading effects drain before
    ## `start(event)` / batched cascade posts, which settle before visits open
    ## and subsequent external events.

proc new*(T: type FsmScheduler, limit = FsmMaxCascadeSteps): FsmScheduler =
  ## Creates a scheduler. Cascades exceeding `limit` counted steps raise
  ## `AssertionDefect` as a livelock. `limit` must be positive.
  newFsmScheduler(limit)

template cascade*(s: FsmScheduler, body: untyped) =
  ## Batches starts and posts inside `body` into a single cascade.
  ## All new drivers started in `body` execute their start transitions before
  ## any events posted by start effects are processed, matching circuit start
  ## in `fefsm/fsm_composition`.
  ## `body` must be synchronous and must not `await` (holding the scheduler
  ## pauses all driver cascades on `s` until `body` exits).
  let held = s
  hold(held)
  try:
    body
  finally:
    release(held)
