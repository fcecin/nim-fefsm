## A wait for a condition, for the tests of the driver. The tests let the
## event loop of chronos run until the condition holds.

import chronos

export chronos

template eventually*(cond: untyped, limit = 2.seconds): bool =
  ## Lets the event loop run until `cond` holds, for `limit` at most. The
  ## limit is far more than the condition needs, so a slow machine does not
  ## make the test fail, and a condition that never holds fails the test.
  block:
    let deadline = Moment.now() + limit
    while not (cond) and Moment.now() < deadline:
      waitFor sleepAsync(1.milliseconds)
    cond
