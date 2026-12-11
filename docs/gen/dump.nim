## Serializes `FsmMachine` tables, findings, and reference step traces to JSON for
## the interactive site and its simulator parity check (`docs/gen/check.mjs`).

import std/[json, os, strutils]
import fefsm
import fefsm/private/subsets

export json

type Probe* = ref object
  facts*: seq[int]
  asked*: seq[string]
  effects*: seq[string]

proc holds*[G, Ev](p: Probe, guard: G, event: Ev): bool =
  p.asked.add($guard)
  ord(guard) in p.facts

proc runEffect*[E, Ev](p: Probe, effect: E, event: Ev) =
  p.effects.add($effect)

proc runEffect*[E](p: Probe, effect: E) =
  p.effects.add($effect)

proc findingsJson*[S, T, G, E](m: FsmMachine[S, T, G, E]): JsonNode =
  result = newJArray()
  for finding in m.verify():
    var path = newJArray()
    for hop in finding.path:
      path.add(
        %*{
          "from": ord(hop.transition.source),
          "rank": hop.rank,
          "trigger": $hop.trigger,
          "to": ord(hop.transition.target),
        }
      )
    result.add(
      %*{
        "kind": $finding.kind,
        "text": $finding,
        "state": ord(finding.state),
        "rank": finding.rank,
        "path": path,
      }
    )

proc constraintsJson(m: FsmModel): tuple[exclusives, exhaustives, implications: JsonNode] =
  result.exclusives = newJArray()
  for bits in m.exclusives:
    result.exclusives.add(%members(bits))
  result.exhaustives = newJArray()
  for bits in m.exhaustives:
    result.exhaustives.add(%members(bits))
  result.implications = newJArray()
  for (a, b) in m.implications:
    result.implications.add(%[a, b])

proc modelArrowText(m: FsmModel, state: int, tr: FsmModelTransition): string =
  var trigs: seq[string]
  for t in tr.triggers:
    trigs.add(m.triggers[t])
  let tPart = if trigs.len == 1: trigs[0] else: "{" & trigs.join(", ") & "}"
  var gs: seq[string]
  for g in tr.guards:
    gs.add(m.guards[g])
  for g in tr.negated:
    gs.add("!" & m.guards[g])
  let gPart = if gs.len > 0: "[" & gs.join(", ") & "]" else: ""
  var fxs: seq[string]
  for e in tr.effects:
    fxs.add(m.effects[e])
  let ePart = if fxs.len > 0: " / {" & fxs.join(", ") & "}" else: ""
  if tr.internal:
    m.states[state] & " -- " & tPart & gPart & ePart
  else:
    m.states[state] & " -- " & tPart & gPart & ePart & " --> " & m.states[tr.target]

proc modelJson*(m: FsmModel, printText = ""): JsonNode =
  var rows = newJArray()
  for state, stateRows in m.transitions:
    var list = newJArray()
    for tr in stateRows:
      list.add(
        %*{
          "triggers": members(tr.triggers),
          "guards": tr.guards,
          "negated": tr.negated,
          "target": tr.target,
          "internal": tr.internal,
          "effects": tr.effects,
          "line": tr.origin.line,
          "text": modelArrowText(m, state, tr),
        }
      )
    rows.add(list)
  var localTriggers = newJArray()
  var ambient = newJArray()
  for bits in m.stateTriggers:
    localTriggers.add(%members(bits))
  for bits in m.ambient:
    ambient.add(%members(bits))
  var regions = newJArray()
  for r in m.regions:
    regions.add(
      %*{
        "name": r.name,
        "states": members(r.states),
        "entries": r.entries,
        "exits": r.exits,
      }
    )
  let c = constraintsJson(m)
  var findings = newJArray()
  for f in verify(m):
    var path = newJArray()
    for hop in f.path:
      path.add(
        %*{
          "from": hop.source,
          "rank": hop.rank,
          "trigger": m.triggers[hop.trigger],
          "to": hop.target,
        }
      )
    findings.add(
      %*{
        "kind": $f.kind,
        "text": $f,
        "state": f.state,
        "rank": f.rank,
        "path": path,
      }
    )
  result = %*{
    "states": m.states,
    "initial": m.initial,
    "startEffects": m.startEffects,
    "final": members(m.final),
    "triggers": m.triggers,
    "guards": m.guards,
    "effects": m.effects,
    "regions": regions,
    "exclusives": c.exclusives,
    "exhaustives": c.exhaustives,
    "implications": c.implications,
    "rows": rows,
    "entries": m.entries,
    "exits": m.exits,
    "localTriggers": localTriggers,
    "ambient": ambient,
    "findings": findings,
  }
  if printText.len > 0:
    result["print"] = %printText

proc machineJson*[S, T, G, E](m: FsmMachine[S, T, G, E], full = true): JsonNode =
  let model = toModel(m)
  var rows = newJArray()
  var lines: seq[seq[string]]
  for state in S:
    lines.add(@[])
  for arrow in m.transitions:
    lines[ord(arrow.source)].add($arrow)
  for state, stateRows in model.transitions:
    var list = newJArray()
    for rank, tr in stateRows:
      list.add(
        %*{
          "triggers": members(tr.triggers),
          "guards": tr.guards,
          "negated": tr.negated,
          "target": tr.target,
          "internal": tr.internal,
          "effects": tr.effects,
          "line": tr.origin.line,
          "text": lines[state][rank],
        }
      )
    rows.add(list)
  var localTriggers = newJArray()
  var ambient = newJArray()
  for bits in model.stateTriggers:
    localTriggers.add(%members(bits))
  for bits in model.ambient:
    ambient.add(%members(bits))
  var regions = newJArray()
  for r in model.regions:
    regions.add(
      %*{
        "name": r.name,
        "states": members(r.states),
        "entries": r.entries,
        "exits": r.exits,
      }
    )
  let c = constraintsJson(model)
  result = %*{
    "states": model.states,
    "initial": model.initial,
    "startEffects": model.startEffects,
    "final": members(model.final),
    "triggers": model.triggers,
    "guards": model.guards,
    "effects": model.effects,
    "regions": regions,
    "exclusives": c.exclusives,
    "exhaustives": c.exhaustives,
    "implications": c.implications,
    "rows": rows,
    "entries": model.entries,
    "exits": model.exits,
    "localTriggers": localTriggers,
    "ambient": ambient,
  }
  if full:
    result["print"] = %($m)
    result["mermaid"] = %m.toMermaid()
    result["dot"] = %m.toDot()
    result["findings"] = m.findingsJson()

func namesOf[V](values: set[V]): seq[string] =
  for value in values:
    result.add($value)

proc stepsJson*[S, T, G, E](m: FsmMachine[S, T, G, E]): JsonNode =
  ## Reference start and step results across every `(state, trigger, facts)`
  ## combination for validating `docs/assets/sim.js`.
  result = newJArray()
  let starter = Probe()
  var begun = S.high
  m.start(starter, begun)
  let startDuring = namesOf(m.startEffects)
  var startRegionEntries: seq[string]
  for r in m.regions:
    if m.initial in r.states:
      startRegionEntries.add(namesOf(r.entries))
  let startEntries = startRegionEntries & namesOf(m.entryEffects(m.initial))
  doAssert startDuring & startEntries == starter.effects,
    "start effect phases mismatch"
  result.add(
    %*{
      "start": true,
      "target": ord(begun),
      "effects": starter.effects,
      "during": startDuring,
      "entries": startEntries,
    }
  )
  for state in S:
    for trigger in T:
      var factSets: seq[seq[int]]
      let candGuards = m.guardsOf(state, trigger)
      for chosen in subsets(candGuards, FsmMaxCandidateGuards):
        when G isnot FsmNoGuard:
          if not m.isValidFacts(candGuards, chosen):
            continue
        var facts: seq[int]
        for guard in chosen:
          facts.add(ord(guard))
        factSets.add(facts)
      for facts in factSets:
        let probe = Probe(facts: facts)
        var now = state
        let fired = m.step(probe, now, trigger)
        var exits, during, entries: seq[string]
        if fired.handled:
          during = namesOf(fired.transition.effects)
          if not fired.transition.internal:
            exits = namesOf(m.exitEffects(state))
            for i in countdown(m.regions.high, 0):
              if state in m.regions[i].states and now notin m.regions[i].states:
                exits.add(namesOf(m.regions[i].exits))
            for i in 0 .. m.regions.high:
              if state notin m.regions[i].states and now in m.regions[i].states:
                entries.add(namesOf(m.regions[i].entries))
            entries.add(namesOf(m.entryEffects(now)))
        doAssert exits & during & entries == probe.effects,
          "step effect phases mismatch"
        result.add(
          %*{
            "state": ord(state),
            "trigger": ord(trigger),
            "facts": facts,
            "rank": fired.rank,
            "target": ord(now),
            "asked": probe.asked,
            "effects": probe.effects,
            "exits": exits,
            "during": during,
            "entries": entries,
            "print": $fired,
          }
        )

proc coverageRun*[S, T, G, E](
    name: string, m: FsmMachine[S, T, G, E], steps: JsonNode, cover: FsmCoverage[S, T]
): JsonNode =
  var missed = newJArray()
  for miss in cover.missed(m):
    missed.add(
      %*{
        "text": $miss.transition, "rank": miss.rank, "triggers": namesOf(miss.triggers)
      }
    )
  %*{"machine": name, "steps": steps, "missed": missed}

type Docs* = ref object
  machines*, steps*, expansions*, extra*, checks*: JsonNode

proc newDocs*(): Docs =
  Docs(
    machines: newJObject(),
    steps: newJObject(),
    expansions: newJObject(),
    extra: newJObject(),
    checks: newJObject(),
  )

proc constraintChecksJson*[S, T, G, E](m: FsmMachine[S, T, G, E]): JsonNode =
  result = newJArray()
  when G isnot FsmNoGuard:
    if m.hasConstraints:
      var allG: set[G]
      for g in G:
        allG.incl(g)
      for chosen in subsets(allG, FsmMaxCandidateGuards):
        var facts: seq[int]
        for g in chosen:
          facts.add(ord(g))
        result.add(%*{"facts": facts, "valid": m.isValidFacts(allG, chosen)})

proc constraintStepChecksJson*[S, T, G, E](m: FsmMachine[S, T, G, E]): JsonNode =
  result = newJArray()
  when G isnot FsmNoGuard:
    if m.hasConstraints:
      for state in S:
        for trigger in T:
          let candGuards = m.guardsOf(state, trigger)
          for chosen in subsets(candGuards, FsmMaxCandidateGuards):
            var asked, holding: set[G]
            let eligible = not m.isFinal(state) and trigger in m.accepts(state)
            if eligible:
              for arrow in m.transitions(state):
                if trigger notin arrow.triggers:
                  continue
                if (arrow.guards * arrow.negated) != {}:
                  continue
                let needed = arrow.guards + arrow.negated
                var fires = true
                for g in needed:
                  if g notin asked:
                    asked.incl(g)
                    if g in chosen:
                      holding.incl(g)
                  if (g in arrow.guards and g notin holding) or
                      (g in arrow.negated and g in holding):
                    fires = false
                    break
                if fires:
                  break
            var facts: seq[int]
            for g in chosen:
              facts.add(ord(g))
            let violation = eligible and not m.isValidFacts(asked, holding)
            result.add(
              %*{
                "state": ord(state),
                "trigger": ord(trigger),
                "facts": facts,
                "constraintViolation": violation,
              }
            )

proc modelStepsJson*(m: FsmModel): JsonNode =
  result = newJArray()
  var startDuring, startEntries: seq[string]
  for e in m.startEffects:
    startDuring.add(m.effects[e])
  for r in m.regions:
    if m.initial in r.states:
      for e in r.entries:
        startEntries.add(m.effects[e])
  for e in m.entries[m.initial]:
    startEntries.add(m.effects[e])
  result.add(
    %*{
      "start": true,
      "target": m.initial,
      "effects": startDuring & startEntries,
      "during": startDuring,
      "entries": startEntries,
    }
  )
  for state in 0 ..< m.states.len:
    let acc = m.stateTriggers[state] + m.ambient[state]
    for trigger in 0 ..< m.triggers.len:
      var cand: seq[int]
      for tr in m.transitions[state]:
        if trigger in tr.triggers:
          for g in tr.guards:
            if g notin cand: cand.add(g)
          for g in tr.negated:
            if g notin cand: cand.add(g)
      if cand.len > FsmMaxCandidateGuards:
        continue
      for mask in 0 ..< (1 shl cand.len):
        var facts: seq[int]
        var factBits: FsmBits
        for i, g in cand:
          if (mask and (1 shl i)) != 0:
            facts.add(g)
            factBits.incl(g)
        var askedNames: seq[string]
        var known, holding: FsmBits
        var firedRank = -1
        if trigger in acc:
          for rank, tr in m.transitions[state]:
            if trigger notin tr.triggers:
              continue
            let pos = toBits(tr.guards)
            let neg = toBits(tr.negated)
            if not (pos * neg).isEmpty:
              continue
            let needed = pos + neg
            var fires = true
            for g in needed:
              if g notin known:
                known.incl(g)
                askedNames.add(m.guards[g])
                if g in factBits:
                  holding.incl(g)
              if (g in pos and g notin holding) or (g in neg and g in holding):
                fires = false
                break
            if fires:
              firedRank = rank
              break
        var exits, during, entries: seq[string]
        var target = state
        var printTxt = "unhandled " & m.states[state] & " -- " & m.triggers[trigger]
        if firedRank >= 0:
          let tr = m.transitions[state][firedRank]
          target = tr.target
          printTxt = modelArrowText(m, state, tr)
          for e in tr.effects:
            during.add(m.effects[e])
          if not tr.internal:
            for e in m.exits[state]:
              exits.add(m.effects[e])
            for i in countdown(m.regions.high, 0):
              if state in m.regions[i].states and target notin m.regions[i].states:
                for e in m.regions[i].exits:
                  exits.add(m.effects[e])
            for i in 0 .. m.regions.high:
              if state notin m.regions[i].states and target in m.regions[i].states:
                for e in m.regions[i].entries:
                  entries.add(m.effects[e])
            for e in m.entries[target]:
              entries.add(m.effects[e])
        result.add(
          %*{
            "state": state,
            "trigger": trigger,
            "facts": facts,
            "rank": firedRank,
            "target": target,
            "asked": askedNames,
            "effects": exits & during & entries,
            "exits": exits,
            "during": during,
            "entries": entries,
            "print": printTxt,
          }
        )

proc addMachine*[S, T, G, E](
    d: Docs, name: string, m: FsmMachine[S, T, G, E], full = true
) =
  doAssert not d.machines.hasKey(name), "duplicate machine key: " & name
  d.machines[name] = machineJson(m, full)
  d.steps[name] = stepsJson(m)
  let cc = constraintChecksJson(m)
  if cc.len > 0:
    if not d.checks.hasKey("constraints"):
      d.checks["constraints"] = newJObject()
    d.checks["constraints"][name] = cc
  let csc = constraintStepChecksJson(m)
  if csc.len > 0:
    if not d.checks.hasKey("constraintSteps"):
      d.checks["constraintSteps"] = newJObject()
    d.checks["constraintSteps"][name] = csc

proc addModel*(d: Docs, name: string, m: FsmModel, printText = "") =
  doAssert not d.machines.hasKey(name), "duplicate machine key: " & name
  d.machines[name] = modelJson(m, printText)
  d.steps[name] = modelStepsJson(m)

proc write*(d: Docs, name: string) =
  let dir =
    currentSourcePath().parentDir().parentDir().parentDir() / "tmp" / "docsgen" / "parts"
  createDir(dir)
  writeFile(
    dir / (name & ".json"),
    $(
      %*{
        "machines": d.machines,
        "steps": d.steps,
        "expansions": d.expansions,
        "extra": d.extra,
        "checks": d.checks,
      }
    ),
  )
