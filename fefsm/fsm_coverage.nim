## Transition coverage tracking for test suites.
##
## Make a table for a machine with `initCoverage`, record each
## `FsmFiredTransition` returned by `step`, merge coverages across tests, and
## query `missed` to find transitions with unfired triggers (rows
## with empty trigger sets are caught by `verify`). `toLcov` writes the same
## data per source line, for coverage viewers.

{.push raises: [].}

import std/[algorithm, hashes, strutils]
import ./[fsm_core, fsm_render]
import ./private/texts

type
  FsmCoverage*[S, T] = object
    ## Tracks which `(state, transitionRank, trigger)` pairs have fired in tests.
    ## A table belongs to one machine: `initCoverage(m)` makes it. Every use of a
    ## default value raises `AssertionDefect`.
    fired: array[S, seq[set[T]]]
    rowHashes: array[S, seq[Hash]]
    ready: bool ## `init` made the table.
    shape: Hash

  FsmMissedTransition*[S, T, G, E] = object
    ## Transition row with one or more triggers that never fired in a `FsmCoverage` run.
    transition*: FsmTransition[S, T, G, E]
    rank*: int
    triggers*: set[T]
    origin*: FsmCodeOrigin

const
  # `rowHash` mixes one of these in after each set, so that a value that moves
  # from one set to the next gives another hash.
  afterTriggers = 0x101
  afterGuards = 0x202
  afterNegated = 0x303
  afterEffects = 0x404

func rowHash[S, T, G, E](arrow: FsmTransition[S, T, G, E]): Hash =
  ## A fingerprint of a transition, to see that two tables are of one machine.
  var h: Hash = hashes.hash(ord(arrow.target)) !& hashes.hash(arrow.internal)
  for t in arrow.triggers:
    h = h !& hashes.hash(ord(t))
  h = h !& afterTriggers
  when G isnot FsmNoGuard:
    for g in arrow.guards:
      h = h !& hashes.hash(ord(g))
    h = h !& afterGuards
    for g in arrow.negated:
      h = h !& hashes.hash(ord(g))
    h = h !& afterNegated
  when E isnot FsmNoEffect:
    for e in arrow.effects:
      h = h !& hashes.hash(ord(e))
    h = h !& afterEffects
  !$h

func machineShape[S, T, G, E](m: FsmMachine[S, T, G, E]): Hash =
  var h: Hash = 0
  for state in S:
    let rows = fsm_core.transitions(m, state)
    h = h !& hashes.hash(ord(state)) !& hashes.hash(rows.len)
    for arrow in rows:
      h = h !& rowHash(arrow)
  !$h

func init*[S, T, G, E](
    C: type FsmCoverage[S, T], m: FsmMachine[S, T, G, E]
): FsmCoverage[S, T] =
  ## Initializes an empty coverage table sized and fingerprinted for `m`:
  ## `FsmCoverage.init(m)`.
  for state in S:
    let rows = fsm_core.transitions(m, state)
    result.fired[state] = newSeq[set[T]](rows.len)
    result.rowHashes[state] = newSeq[Hash](rows.len)
    for rank, arrow in rows:
      result.rowHashes[state][rank] = rowHash(arrow)
  result.ready = true
  result.shape = machineShape(m)

func initCoverage*[S, T, G, E](m: FsmMachine[S, T, G, E]): FsmCoverage[S, T] =
  ## The same as `FsmCoverage.init(m)`, for a call such as `m.initCoverage`.
  fsm_coverage.init(FsmCoverage[S, T], m)

func requireReady[S, T](cover: FsmCoverage[S, T]) =
  if not cover.ready:
    raiseAssert "FsmCoverage is not initialized; make it with `initCoverage(machine)`"

func record*[S, T, G, E](
    cover: var FsmCoverage[S, T], fired: FsmFiredTransition[S, T, G, E]
) =
  ## Records a handled transition firing. Unhandled steps are ignored.
  requireReady(cover)
  if fired.handled:
    if fired.rank >= cover.fired[fired.source].len or
        cover.rowHashes[fired.source][fired.rank] != rowHash(fired.transition):
      raiseAssert "FsmCoverage recorded a transition out of " & $fired.source &
        " (rank " & $fired.rank & ") that does not match the initialized machine"
    cover.fired[fired.source][fired.rank].incl(fired.trigger)

func merge*[S, T](cover: var FsmCoverage[S, T], other: FsmCoverage[S, T]) =
  ## Merges another coverage table (for the same machine) into `cover`.
  requireReady(cover)
  requireReady(other)
  # The rows decide. Two machines can have one `shape` by accident, and then the
  # loop below would go over the end of a row.
  if cover.shape != other.shape or cover.rowHashes != other.rowHashes:
    raiseAssert "cannot merge FsmCoverage tables initialized for different machines"
  for state in S:
    for rank in 0 ..< other.fired[state].len:
      cover.fired[state][rank] = cover.fired[state][rank] + other.fired[state][rank]

func requireSameMachine[S, T, G, E](
    cover: FsmCoverage[S, T], m: FsmMachine[S, T, G, E]
) =
  ## Raises `AssertionDefect` when `cover` holds steps of another machine.
  requireReady(cover)
  if cover.shape != machineShape(m):
    raiseAssert "FsmCoverage table was initialized for a different machine"

func missed*[S, T, G, E](
    cover: FsmCoverage[S, T], m: FsmMachine[S, T, G, E]
): seq[FsmMissedTransition[S, T, G, E]] =
  ## Returns one `FsmMissedTransition` per transition row of `m` that has at
  ## least one trigger that never fired.
  requireSameMachine(cover, m)
  for state in S:
    for rank, arrow in fsm_core.transitions(m, state):
      let missing = arrow.triggers - cover.fired[state][rank]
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
  originPrefix(miss.origin) & "`" & fsm_render.`$`(miss.transition) &
    "` never fired on " & bracedSet(miss.triggers) & "."

func `$`*[S, T, G, E](misses: seq[FsmMissedTransition[S, T, G, E]]): string =
  ## Formats a list of missed transitions, one per line.
  var list: seq[string]
  for miss in misses:
    list.add(fsm_coverage.`$`(miss))
  strutils.join(list, "\n")

func totalTransitions*[S, T, G, E](m: FsmMachine[S, T, G, E]): int =
  ## Total number of transition rows in `m`.
  for state in S:
    result += fsm_core.transitions(m, state).len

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

type LineHits = tuple[file: string, line, hits: int]

func lineHits[S, T, G, E](
    cover: FsmCoverage[S, T], m: FsmMachine[S, T, G, E]
): seq[LineHits] =
  ## One entry for each source line with a transition of `m`, sorted by file
  ## and line. Rows on one line add their hits.
  var rows: seq[LineHits]
  for state in S:
    for rank in 0 ..< fsm_core.transitions(m, state).len:
      let origin = m.origin(state, rank)
      let file = if origin.path.len > 0: origin.path else: origin.file
      if file.len > 0 and origin.line > 0:
        rows.add((file, origin.line, system.card(cover.fired[state][rank])))
  algorithm.sort(rows)
  for row in rows:
    if result.len > 0 and result[^1].file == row.file and result[^1].line == row.line:
      result[^1].hits += row.hits
    else:
      result.add(row)

func lcovRecord(testName: string, lines: openArray[LineHits]): string =
  ## The record of one source file. `lines` are its lines in ascending order.
  var hit = 0
  result = "TN:" & testName & "\nSF:" & lines[0].file & "\n"
  for (_, line, hits) in lines:
    result &= "DA:" & $line & "," & $hits & "\n"
    if hits > 0:
      inc hit
  result &= "LF:" & $lines.len & "\nLH:" & $hit & "\nend_of_record\n"

func toLcov*[S, T, G, E](
    cover: FsmCoverage[S, T], m: FsmMachine[S, T, G, E], testName = ""
): string =
  ## Formats transition coverage as LCOV tracefile records, one for each source
  ## file of `m`, for tools such as `genhtml` and coverage viewers of editors.
  ##
  ## `DA:line,hits` counts distinct transition triggers and not steps: `hits`
  ## is the number of `(transition, trigger)` pairs declared on the line that
  ## fired at least one time. So a line is hit when any trigger of any
  ## transition on it fired. A hit line can still have triggers that never
  ## fired: `missed` lists them.
  ##
  ## `SF` is the full path of the file, or its name when the origin has no path,
  ## as in a `-d:release` build without `-d:fefsmFullPaths`. Transitions with no
  ## file or no positive line are left out. Records of several machines can be
  ## joined with `&`: LCOV tools merge records of the same file.
  requireSameMachine(cover, m)
  let name = strutils.multiReplace(testName, ("\r", " "), ("\n", " "))
  let lines = lineHits(cover, m)
  var first = 0
  for i in 1 .. lines.len:
    if i == lines.len or lines[i].file != lines[first].file:
      result &= lcovRecord(name, lines.toOpenArray(first, i - 1))
      first = i
