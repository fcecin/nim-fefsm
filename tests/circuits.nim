## Helper utilities for composition tests.

import std/sequtils
import fefsm, fefsm/[fsm_composition, fsm_erasure]

export fsm_composition, fsm_erasure

func circuitOf*(
    names: openArray[string], parts: openArray[FsmModel], occurrences = 2
): FsmCircuit =
  FsmCircuit(names: @names, parts: @parts, occurrences: occurrences)

template wire*(
    net: var FsmCircuit,
    source: int,
    a: typed,
    started: typed,
    target: int,
    b: typed,
    given: typed,
) =
  doAssert net.parts[source] == toModel(a),
    "part " & $source & " does not match machine " & astToStr(a)
  doAssert net.parts[target] == toModel(b),
    "part " & $target & " does not match machine " & astToStr(b)
  net.wires.add(
    FsmWire(
      fromPart: source,
      effect: a.effectIndex(started),
      toPart: target,
      trigger: b.triggerIndex(given),
    )
  )

func kinds*(findings: seq[FsmCompositionFinding]): seq[FsmCompositionKind] =
  findings.mapIt(it.kind)

func productStateNames*(product: FsmProduct, ids: openArray[int]): seq[string] =
  for id in ids:
    result.add(product.stateNames[id])
