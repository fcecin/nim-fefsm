## Transition coverage tracking for test suites.
##
## Record each `FsmFiredTransition` returned by `step`, merge coverages across
## tests, and query `missed` to find transitions with unfired triggers (rows
## with empty trigger sets are caught by `verify`).

{.push raises: [].}

import std/[hashes, strutils]
import ./[fsm_core, fsm_render]
import ./private/texts

type
  FsmCoverage*[S, T] = object
    ## Tracks which `(state, transitionRank, trigger)` pairs have fired in tests.
    fired: array[S, seq[set[T]]]
    rowHashes: array[S, seq[Hash]]
    hasShape: bool
    shape: Hash

  FsmMissedTransition*[S, T, G, E] = object
    ## Transition row with one or more triggers that never fired in a `FsmCoverage` run.
    transition*: FsmTransition[S, T, G, E]
    rank*: int
    triggers*: set[T]
    origin*: FsmCodeOrigin

func rowHash[S, T, G, E](arrow: FsmTransition[S, T, G, E]): Hash =
  var h: Hash = hash(ord(arrow.target)) !& hash(arrow.internal)
  for t in arrow.triggers:
    h = h !& hash(ord(t))
  h = h !& 0x101
  when G isnot FsmNoGuard:
    for g in arrow.guards:
      h = h !& hash(ord(g))
    h = h !& 0x202
    for g in arrow.negated:
      h = h !& hash(ord(g))
    h = h !& 0x303
  when E isnot FsmNoEffect:
    for e in arrow.effects:
      h = h !& hash(ord(e))
    h = h !& 0x404
  !$h

func machineShape[S, T, G, E](m: FsmMachine[S, T, G, E]): Hash =
  var h: Hash = 0
  for state in S:
    let rows = m.transitions(state)
    h = h !& hash(ord(state)) !& hash(rows.len)
    for arrow in rows:
      h = h !& rowHash(arrow)
  !$h

func init*[S, T, G, E](C: type FsmCoverage[S, T], m: FsmMachine[S, T, G, E]): C =
  ## Initializes an empty coverage table sized and fingerprinted for `m`.
  for state in S:
    let rows = m.transitions(state)
    result.fired[state] = newSeq[set[T]](rows.len)
    result.rowHashes[state] = newSeq[Hash](rows.len)
    for rank, arrow in rows:
      result.rowHashes[state][rank] = rowHash(arrow)
  result.hasShape = true
  result.shape = machineShape(m)

func initCoverage*[S, T, G, E](m: FsmMachine[S, T, G, E]): FsmCoverage[S, T] =
  ## Type-inferred shorthand for `FsmCoverage[S, T].init(m)`.
  FsmCoverage[S, T].init(m)

func record*[S, T, G, E](
    cover: var FsmCoverage[S, T], fired: FsmFiredTransition[S, T, G, E]
) =
  ## Records a handled transition firing. Unhandled steps are ignored.
  if fired.handled:
    let rh = rowHash(fired.transition)
    if cover.hasShape:
      if fired.rank >= cover.fired[fired.source].len or
          cover.rowHashes[fired.source][fired.rank] != rh:
        raiseAssert "FsmCoverage recorded a transition out of " & $fired.source &
          " (rank " & $fired.rank & ") that does not match the initialized machine"
    else:
      if fired.rank < 0 or fired.rank > 1_000_000:
        raiseAssert "FsmCoverage rank out of range: " & $fired.rank
      if fired.rank >= cover.fired[fired.source].len:
        cover.fired[fired.source].setLen(fired.rank + 1)
        cover.rowHashes[fired.source].setLen(fired.rank + 1)
      if cover.fired[fired.source][fired.rank] != {} and
          cover.rowHashes[fired.source][fired.rank] != rh:
        raiseAssert "FsmCoverage recorded a conflicting transition out of " & $fired.source &
          " (rank " & $fired.rank & ") from a different machine"
      cover.rowHashes[fired.source][fired.rank] = rh
    cover.fired[fired.source][fired.rank].incl(fired.trigger)

func merge*[S, T](cover: var FsmCoverage[S, T], other: FsmCoverage[S, T]) =
  ## Merges another coverage table (for the same machine) into `cover`.
  if cover.hasShape and other.hasShape and cover.shape != other.shape:
    raiseAssert "cannot merge FsmCoverage tables initialized for different machines"
  if cover.hasShape and not other.hasShape:
    for state in S:
      if other.fired[state].len > cover.fired[state].len:
        raiseAssert "cannot merge FsmCoverage table with out-of-range rank for " & $state
      for rank in 0 ..< other.fired[state].len:
        if other.fired[state][rank] != {} and
            other.rowHashes[state][rank] != cover.rowHashes[state][rank]:
          raiseAssert "cannot merge FsmCoverage table with transition mismatch for " & $state &
            " (rank " & $rank & ")"
  if not cover.hasShape and other.hasShape:
    for state in S:
      if cover.fired[state].len > other.fired[state].len:
        raiseAssert "cannot merge FsmCoverage table with out-of-range rank for " & $state
      for rank in 0 ..< cover.fired[state].len:
        if cover.fired[state][rank] != {} and
            cover.rowHashes[state][rank] != other.rowHashes[state][rank]:
          raiseAssert "cannot merge FsmCoverage table with transition mismatch for " & $state &
            " (rank " & $rank & ")"
    cover.hasShape = true
    cover.shape = other.shape
    cover.rowHashes = other.rowHashes
  if not cover.hasShape and not other.hasShape:
    for state in S:
      let common = min(cover.fired[state].len, other.fired[state].len)
      for rank in 0 ..< common:
        if cover.fired[state][rank] != {} and other.fired[state][rank] != {} and
            cover.rowHashes[state][rank] != other.rowHashes[state][rank]:
          raiseAssert "cannot merge FsmCoverage tables from different machines for " & $state &
            " (rank " & $rank & ")"
  for state in S:
    if cover.fired[state].len < other.fired[state].len:
      cover.fired[state].setLen(other.fired[state].len)
      if not cover.hasShape:
        cover.rowHashes[state].setLen(other.fired[state].len)
    for rank in 0 ..< other.fired[state].len:
      if not cover.hasShape and other.fired[state][rank] != {}:
        cover.rowHashes[state][rank] = other.rowHashes[state][rank]
      cover.fired[state][rank] = cover.fired[state][rank] + other.fired[state][rank]

func missed*[S, T, G, E](
    cover: FsmCoverage[S, T], m: FsmMachine[S, T, G, E]
): seq[FsmMissedTransition[S, T, G, E]] =
  ## Returns one `FsmMissedTransition` per transition row of `m` that has at
  ## least one trigger that never fired.
  if cover.hasShape:
    if cover.shape != machineShape(m):
      raiseAssert "FsmCoverage table was initialized for a different machine"
  else:
    for state in S:
      let rows = m.transitions(state)
      if cover.fired[state].len > rows.len:
        raiseAssert "FsmCoverage table has out-of-range rank for " & $state &
          " compared to machine"
      for rank in 0 ..< cover.fired[state].len:
        if cover.fired[state][rank] != {} and
            cover.rowHashes[state][rank] != rowHash(rows[rank]):
          raiseAssert "FsmCoverage table has transition mismatch for " & $state &
            " (rank " & $rank & ") compared to machine"
  for state in S:
    for rank, arrow in m.transitions(state):
      let fired =
        if rank < cover.fired[state].len:
          cover.fired[state][rank]
        else:
          {}
      let missing = arrow.triggers - fired
      if missing != {}:
        result.add(
          FsmMissedTransition[S, T, G, E](
            transition: arrow,
            rank: rank,
            triggers: missing,
            origin: m.origin(state, rank),
          )
        )

func `$`*[S, T, G, E](miss: FsmMissedTransition[S, T, G, E]): string =
  ## Formats a single missed transition finding with its source location.
  originPrefix(miss.origin) & "`" & $miss.transition & "` never fired on " &
    $miss.triggers & "."

func `$`*[S, T, G, E](misses: seq[FsmMissedTransition[S, T, G, E]]): string =
  ## Formats a list of missed transitions, one per line.
  var list: seq[string]
  for miss in misses:
    list.add($miss)
  list.join("\n")

func totalTransitions*[S, T, G, E](m: FsmMachine[S, T, G, E]): int =
  ## Total number of transition rows in `m`.
  for state in S:
    result += m.transitions(state).len

func missedCount*[S, T, G, E](
    cover: FsmCoverage[S, T], m: FsmMachine[S, T, G, E]
): int =
  ## Number of transition rows in `m` with at least one unfired trigger.
  cover.missed(m).len

func hitCount*[S, T, G, E](
    cover: FsmCoverage[S, T], m: FsmMachine[S, T, G, E]
): int =
  ## Number of transition rows in `m` whose triggers all fired in `cover`.
  m.totalTransitions() - cover.missedCount(m)

func summary*[S, T, G, E](
    cover: FsmCoverage[S, T], m: FsmMachine[S, T, G, E], label = ""
): string =
  ## Compact `"hit/total"` (or `"label=hit/total"`) transition coverage summary.
  let total = m.totalTransitions()
  let hit = total - cover.missedCount(m)
  if label.len > 0:
    label & "=" & $hit & "/" & $total
  else:
    $hit & "/" & $total
