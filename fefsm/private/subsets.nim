## Internal helper for iterating over subsets of a small enum set.

{.push raises: [].}

import std/bitops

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
  let total = 1 shl list.len
  for step in 1 ..< total:
    let g = list[countTrailingZeroBits(step)]
    if g in facts:
      facts.excl(g)
    else:
      facts.incl(g)
    yield facts
