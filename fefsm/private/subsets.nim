## Walks over all subsets of a small set in Gray-code order.
##
## Invariants:
## * Two subsets that follow each other differ in one element, so a walk over
##   `2^n` subsets costs `O(2^n)` single changes, not `O(n * 2^n)`.
## * The walk starts with the empty subset, and it gives each subset one time.
## * `subsets` raises `AssertionDefect` before the first subset when the set is
##   larger than `limit` or than the bits of an `int` allow.

{.push raises: [].}

import std/bitops

iterator grayFlips*(count: int): int =
  ## For each subset of `count` elements after the empty one, the index of the
  ## one element that enters or leaves the subset before it.
  for step in 1 ..< (1 shl count):
    yield countTrailingZeroBits(step)

iterator subsets*[G](guards: set[G], limit: int): set[G] =
  ## Yields every subset of `guards`, starting with `{}`.
  ## Uses Gray-code single-bit flips so enumerating `2^n` subsets runs in
  ## `O(2^n)` loop iterations instead of `O(n * 2^n)`.
  ## Raises `AssertionDefect` if `guards.card > limit`.
  var list: seq[G]
  for guard in guards:
    list.add(guard)
  const maxBits = sizeof(int) * 8 - 2
  if list.len > limit:
    raiseAssert "guard set has " & $list.len & " guards, exceeding the limit of " & $limit
  if list.len > maxBits:
    raiseAssert "guard set has " & $list.len & " guards, exceeding bit width limit of " & $maxBits
  var facts: set[G]
  yield facts
  for flip in grayFlips(list.len):
    let g = list[flip]
    if g in facts:
      facts.excl(g)
    else:
      facts.incl(g)
    yield facts
