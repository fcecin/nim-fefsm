## A parameterized machine configured by feature flags (`cache` and `retry`).
## Configuration flags choose transitions once when building the machine, while
## guards evaluate runtime facts on each step. Every configuration can be
## verified statically with no network or context.

import fefsm

machine fetch(cache, retry: bool):
  initial Idle
  final {Done, Failed}
  ambient Start
  guards CanRetry
  effects Store, CountRetry

  let first = if cache: Cache else: Fetch
  var running = {Idle, Fetch}
  if cache:
    running.incl(Cache)
  if retry:
    running.incl(Backoff)

  running -- Start --> first
  if cache:
    Cache -- Hit --> Done
    Cache -- Miss --> Fetch
  Fetch -- Got / {Store} --> Done
  if retry:
    Fetch -- {Timeout, ServerError}[CanRetry] / {CountRetry} --> Backoff
    Backoff -- Tick --> Fetch
  Fetch -- {Timeout, ServerError} --> Failed

  triggers Idle, {Start}
  if cache:
    triggers Cache, {Hit, Miss}
  triggers Fetch, {Got, Timeout, ServerError}
  if retry:
    triggers Backoff, {Tick}

# Verify every configuration up front.
for cache in [false, true]:
  for retry in [false, true]:
    doAssert fetch(cache, retry).verify().len == 0

echo "-- machine with cache and retries"
echo fetch(cache = true, retry = true)
echo "-- diff from plain fetch"
for line in diff(fetch(false, false), fetch(true, true)):
  echo line
echo "-- diagram (ambient restarts hidden except where local)"
echo fetch(true, true).toMermaid(showAmbient = false)
