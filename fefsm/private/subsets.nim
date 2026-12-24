## Walks over the values of an enum, over the members of a set, and over all
## subsets of a small set in Gray-code order.
##
## Invariants:
## * Generic code walks an enum with `enumValues` and a set with `setMembers`. A
##   plain `for` loop calls `items` of Nim, which calls `low` and `high` in the
##   module of the caller, and an overload there can leave members out.
## * Generic code tests for a member of a set with `has`. The operator `in` calls
##   `contains`, which also finds a `contains` of the module of the caller.
## * For the same reason generic code uses `isPartOf` (`<=`), `isStrictPartOf`
##   (`<`), `setUnion` (`+`), `setDiff` (`-`), `setInter` (`*`), `setEqual`
##   (`==`), `setEmpty` (`== {}`), `system.add`, `system.len`, `system.high`,
##   `system.pop`, and `system.swap`. A `for` loop over a sequence or `openArray`
##   calls `system.items`, `system.pairs`, or `system.mitems`.
## * Two subsets that follow each other differ in one element, so a walk over
##   `2^n` subsets costs `O(2^n)` single changes, not `O(n * 2^n)`.
## * The walk starts with the empty subset, and it gives each subset one time.
## * `subsets` raises `AssertionDefect` before the first subset when the set is
##   larger than `limit` or than the bits of an `int` allow.

{.push raises: [].}

import std/bitops

template has*[T](s: set[T], value: T): bool =
  ## `value in s`, always with the `contains` of `system`.
  system.contains(s, value)

template isPartOf*[T](part, whole: set[T]): bool =
  ## `part <= whole`, always with the `<=` of `system`.
  system.`<=`(part, whole)

template isStrictPartOf*[T](part, whole: set[T]): bool =
  ## `part < whole`, always with the `<` of `system`.
  system.`<`(part, whole)

template setUnion*[T](a, b: set[T]): set[T] =
  ## `a + b`, always with the `+` of `system`.
  system.`+`(a, b)

template setDiff*[T](a, b: set[T]): set[T] =
  ## `a - b`, always with the `-` of `system`.
  system.`-`(a, b)

template setInter*[T](a, b: set[T]): set[T] =
  ## `a * b`, always with the `*` of `system`.
  system.`*`(a, b)

template setEqual*[T](a, b: set[T]): bool =
  ## `a == b`, always with the `==` of `system`.
  system.`==`(a, b)

template setEmpty*[T](s: set[T]): bool =
  ## `s == {}`, always with the `==` of `system`.
  system.`==`(s, system.default(set[T]))

iterator enumValues*[T: enum](E: typedesc[T]): T {.inline.} =
  ## Each value of the enum `E` in ascending order.
  for i in system.ord(system.low(T)) .. system.ord(system.high(T)):
    yield cast[T](i)

iterator setMembers*[T](s: set[T]): T {.inline.} =
  ## Visits the values in `s` in ascending order. At run time, and for an enum of up
  ## to 64 values, this takes O(members) and does not scan every enum slot (`P03-02`).
  ## A larger enum and the Nim VM scan every slot.
  when nimvm:
    if not setEmpty(s):
      for i in system.ord(system.low(T)) .. system.ord(system.high(T)):
        if has(s, cast[T](i)):
          yield cast[T](i)
  else:
    when sizeof(set[T]) <= 8:
      var bits =
        when sizeof(set[T]) == 1: uint64(cast[uint8](s))
        elif sizeof(set[T]) == 2: uint64(cast[uint16](s))
        elif sizeof(set[T]) == 4: uint64(cast[uint32](s))
        else: cast[uint64](s)
      while bits != 0'u64:
        yield cast[T](system.ord(system.low(T)) + countTrailingZeroBits(bits))
        bits = bits and (bits - 1'u64)
    else:
      if not setEmpty(s):
        for i in system.ord(system.low(T)) .. system.ord(system.high(T)):
          if has(s, cast[T](i)):
            yield cast[T](i)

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
  for guard in setMembers(guards):
    system.add(list, guard)
  const maxBits = sizeof(int) * 8 - 2
  if system.len(list) > limit:
    raiseAssert "guard set has " & $system.len(list) & " guards, exceeding the limit of " & $limit
  if system.len(list) > maxBits:
    raiseAssert "guard set has " & $system.len(list) & " guards, exceeding bit width limit of " & $maxBits
  var facts: set[G]
  yield facts
  for flip in grayFlips(system.len(list)):
    let g = list[flip]
    if has(facts, g):
      system.excl(facts, g)
    else:
      system.incl(facts, g)
    yield facts
