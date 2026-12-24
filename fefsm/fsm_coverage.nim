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
import ./private/[subsets, texts]

export fsm_core.FsmCodeOrigin, fsm_core.`==`, fsm_core.hash, fsm_core.`$`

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

  FsmCoverageReport*[S, T, G, E] = object
    ## Complete transition coverage snapshot for one machine.
    rows*: int ## Total transition rows in the machine.
    rowsComplete*: int ## Rows whose declared triggers all fired.
    rowsTouched*: int ## Rows where at least one trigger fired.
    missed*: seq[FsmMissedTransition[S, T, G, E]]

const
  # Non-zero seeds prevent `0 !& 0 == 0` in `std/hashes` from absorbing ordinal 0.
  rowHashSeed = 0x505
  shapeSeed = 0x606
  # `rowHash` mixes one of these in after each set, so that a value that moves
  # from one set to the next gives another hash.
  afterTriggers = 0x101
  afterGuards = 0x202
  afterNegated = 0x303
  afterEffects = 0x404

func rowHash[S, T, G, E](arrow: FsmTransition[S, T, G, E]): Hash =
  ## A fingerprint of a transition, to see that two tables are of one machine.
  # `!&` adds its operands before mixing. Starting from `rowHashSeed` ensures
  # `ord(target) == 0, internal == false` still leaves a non-zero state before
  # hashing triggers, so trigger ordinal `0` is never absorbed by `0 !& 0 == 0`.
  var h: Hash =
    rowHashSeed !& hashes.hash(system.ord(arrow.target)) !& hashes.hash(arrow.internal)
  for t in setMembers(arrow.triggers):
    h = h !& hashes.hash(system.ord(t))
  h = h !& afterTriggers
  when G isnot FsmNoGuard:
    for g in setMembers(arrow.guards):
      h = h !& hashes.hash(system.ord(g))
    h = h !& afterGuards
    for g in setMembers(arrow.negated):
      h = h !& hashes.hash(system.ord(g))
    h = h !& afterNegated
  when E isnot FsmNoEffect:
    for e in setMembers(arrow.effects):
      h = h !& hashes.hash(system.ord(e))
    h = h !& afterEffects
  !$h

func machineShape[S, T, G, E](m: FsmMachine[S, T, G, E]): Hash =
  var h: Hash = shapeSeed
  for state in enumValues(S):
    let rows = fsm_core.transitions(m, state)
    h = h !& hashes.hash(system.ord(state)) !& hashes.hash(system.len(rows))
    for arrow in system.items(rows):
      h = h !& rowHash(arrow)
  !$h

func initCoverage*[S, T, G, E](m: FsmMachine[S, T, G, E]): FsmCoverage[S, T] =
  ## Initializes an empty coverage table sized and fingerprinted for `m`.
  for state in enumValues(S):
    let rows = fsm_core.transitions(m, state)
    result.fired[state] = system.newSeq[set[T]](system.len(rows))
    result.rowHashes[state] = system.newSeq[Hash](system.len(rows))
    for rank, arrow in system.pairs(rows):
      result.rowHashes[state][rank] = fsm_coverage.rowHash(arrow)
  result.ready = true
  result.shape = fsm_coverage.machineShape(m)

func requireReady[S, T](cover: FsmCoverage[S, T]) =
  if not cover.ready:
    raiseAssert "FsmCoverage is not initialized; make it with `initCoverage(machine)`"

func record*[S, T, G, E](
    cover: var FsmCoverage[S, T], fired: FsmFiredTransition[S, T, G, E]
) =
  ## Records a handled transition firing. Unhandled steps are ignored.
  fsm_coverage.requireReady(cover)
  if fsm_core.handled(fired):
    let src = fsm_core.source(fired)
    if fired.rank >= system.len(cover.fired[src]) or
        cover.rowHashes[src][fired.rank] != fsm_coverage.rowHash(fired.transition):
      raiseAssert "FsmCoverage recorded a transition out of " & texts.nameOf(src) &
        " (rank " & $fired.rank & ") that does not match the initialized machine"
    system.incl(cover.fired[src][fired.rank], fired.trigger)

func sameRowHashes[S, T](a, b: FsmCoverage[S, T]): bool =
  for state in enumValues(S):
    if system.len(a.rowHashes[state]) != system.len(b.rowHashes[state]):
      return false
    for rank in 0 ..< system.len(a.rowHashes[state]):
      if a.rowHashes[state][rank] != b.rowHashes[state][rank]:
        return false
  true

func merge*[S, T](cover: var FsmCoverage[S, T], other: FsmCoverage[S, T]) =
  ## Merges another coverage table (for the same machine) into `cover`.
  fsm_coverage.requireReady(cover)
  fsm_coverage.requireReady(other)
  # The rows decide. Two machines can have one `shape` by accident, and then the
  # loop below would go over the end of a row.
  if cover.shape != other.shape or not fsm_coverage.sameRowHashes(cover, other):
    raiseAssert "cannot merge FsmCoverage tables initialized for different machines"
  for state in enumValues(S):
    for rank in 0 ..< system.len(other.fired[state]):
      cover.fired[state][rank] =
        setUnion(cover.fired[state][rank], other.fired[state][rank])

func requireSameMachine[S, T, G, E](
    cover: FsmCoverage[S, T], m: FsmMachine[S, T, G, E]
) =
  ## Raises `AssertionDefect` when `cover` holds steps of another machine.
  fsm_coverage.requireReady(cover)
  if cover.shape != fsm_coverage.machineShape(m):
    raiseAssert "FsmCoverage table was initialized for a different machine"

func missed*[S, T, G, E](
    cover: FsmCoverage[S, T], m: FsmMachine[S, T, G, E]
): seq[FsmMissedTransition[S, T, G, E]] =
  ## Returns one `FsmMissedTransition` per transition row of `m` that has at
  ## least one trigger that never fired.
  fsm_coverage.requireSameMachine(cover, m)
  for state in enumValues(S):
    for rank, arrow in system.pairs(fsm_core.transitions(m, state)):
      let missing = setDiff(arrow.triggers, cover.fired[state][rank])
      if not setEmpty(missing):
        system.add(
          result,
          FsmMissedTransition[S, T, G, E](
            transition: arrow,
            rank: rank,
            triggers: missing,
            origin: fsm_core.origin(m, state, rank),
          ),
        )

func `$`*[S, T, G, E](miss: FsmMissedTransition[S, T, G, E]): string =
  ## Formats a single missed transition finding with its source location.
  originPrefix(miss.origin) & "`" & fsm_render.`$`(miss.transition) &
    "` never fired on " & bracedSet(miss.triggers) & "."

func `$`*[S, T, G, E](misses: seq[FsmMissedTransition[S, T, G, E]]): string =
  ## Formats a list of missed transitions, one per line.
  var list: seq[string]
  for miss in system.items(misses):
    system.add(list, fsm_coverage.`$`(miss))
  strutils.join(list, "\n")

func totalTransitions*[S, T, G, E](m: FsmMachine[S, T, G, E]): int =
  ## Total number of transition rows in `m`.
  for state in enumValues(S):
    result += system.len(fsm_core.transitions(m, state))

func report*[S, T, G, E](
    cover: FsmCoverage[S, T], m: FsmMachine[S, T, G, E]
): FsmCoverageReport[S, T, G, E] =
  ## Computes complete coverage counts (`rows`, `rowsComplete`, `rowsTouched`)
  ## and all `missed` transition rows for `m`.
  fsm_coverage.requireSameMachine(cover, m)
  for state in enumValues(S):
    for rank, arrow in system.pairs(fsm_core.transitions(m, state)):
      inc result.rows
      let hit = cover.fired[state][rank]
      if not setEmpty(hit):
        inc result.rowsTouched
      let missing = setDiff(arrow.triggers, hit)
      if setEmpty(missing):
        inc result.rowsComplete
      else:
        system.add(
          result.missed,
          FsmMissedTransition[S, T, G, E](
            transition: arrow,
            rank: rank,
            triggers: missing,
            origin: fsm_core.origin(m, state, rank),
          ),
        )

func summary*[S, T, G, E](
    cover: FsmCoverage[S, T], m: FsmMachine[S, T, G, E], label = ""
): string =
  ## Compact `"complete/total"` (or `"label=complete/total"`) transition coverage summary.
  let rep = fsm_coverage.report(cover, m)
  if system.len(label) > 0:
    label & "=" & $rep.rowsComplete & "/" & $rep.rows
  else:
    $rep.rowsComplete & "/" & $rep.rows

type LineHits = tuple[file: string, line, hits: int]

func lineHits[S, T, G, E](
    cover: FsmCoverage[S, T], m: FsmMachine[S, T, G, E]
): seq[LineHits] =
  ## One entry for each source line with a transition of `m`, sorted by file
  ## and line. Rows on one line add their hits.
  var rows: seq[LineHits]
  for state in enumValues(S):
    for rank in 0 ..< system.len(fsm_core.transitions(m, state)):
      let origin = fsm_core.origin(m, state, rank)
      let file = if system.len(origin.path) > 0: origin.path else: origin.file
      if system.len(file) > 0 and origin.line > 0:
        system.add(rows, (file, origin.line, system.card(cover.fired[state][rank])))
  algorithm.sort(rows)
  for row in system.items(rows):
    if system.len(result) > 0:
      let last = system.high(result)
      if result[last].file == row.file and result[last].line == row.line:
        result[last].hits += row.hits
        continue
    system.add(result, row)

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
  fsm_coverage.requireSameMachine(cover, m)
  let name = strutils.multiReplace(testName, ("\r", " "), ("\n", " "))
  let lines = fsm_coverage.lineHits(cover, m)
  var first = 0
  for i in 1 .. system.len(lines):
    if i == system.len(lines) or lines[i].file != lines[first].file:
      result &= fsm_coverage.lcovRecord(name, system.toOpenArray(lines, first, i - 1))
      first = i
