## Core execution tests: `step`, `start`, `resolve`, guard evaluation,
## positive & negated guards, guard constraints, regions, 2-arg/3-arg hooks,
## `ref object` events, and observer-only `unhandled`.

import std/unittest
import fefsm

type
  S = enum
    Idle
    WorkA
    WorkB
    Done

  T = enum
    Go
    Switch
    Finish
    Ping

  G = enum
    Ready
    Fast
    Admin

  E = enum
    Setup
    EnterRegion
    ExitRegion
    EnterA
    ExitA
    EnterB
    ExitB
    TransFx
    NotePayload

notation(S, T, G, E)

type M = FsmMachine[S, T, G, E]

type
  Ev = ref object
    trigger: T
    tag: string

  Ctx = ref object
    facts: set[G]
    asked: seq[G]
    log: seq[string]
    unhandledLog: seq[(S, T, string)]

  ValCtx = object
    facts: set[G]
    log: seq[string]
    unhandledCount: int

proc holds(v: ValCtx, g: G): bool =
  g in v.facts

proc runEffect(v: var ValCtx, e: E) =
  v.log.add($e)

proc unhandled(v: var ValCtx, state: S, trig: T) =
  inc v.unhandledCount

proc holds(c: Ctx, g: G, ev: Ev): bool =
  c.asked.add(g)
  g in c.facts

proc holds(c: Ctx, g: G): bool =
  c.asked.add(g)
  g in c.facts

proc runEffect(c: Ctx, e: E, ev: Ev) =
  if e == NotePayload:
    c.log.add("payload:" & ev.tag)
  else:
    c.log.add($e)

proc runEffect(c: Ctx, e: E) =
  c.log.add($e)

proc unhandled(c: Ctx, state: S, ev: Ev) =
  c.unhandledLog.add((state, ev.trigger, ev.tag))

proc unhandled(c: Ctx, state: S, trig: T) =
  c.unhandledLog.add((state, trig, ""))

# Types and 3-arg-only hooks for regression testing `refuseMissingLifecycleEffect`
# with subtype contexts, generic containers, `auto`/`untyped` templates, and
# unrelated constrained generic 2-arg overloads.
type
  SimpleEff = enum Hit
  SimpleEv = object
    trigger: T
    tag: string
  AltSimpleEv = object
    trigger: T
    tag: string
  SimpleM = FsmMachine[S, T, FsmNoGuard, SimpleEff]

  BaseHookCtx = ref object of RootObj
    hits: seq[string]
  SubHookCtx = ref object of BaseHookCtx

  GenericHookBox[V] = ref object
    val: V
    hits: seq[string]

  IntHookBox = GenericHookBox[int]

  PlainHookObj = object
    hits: seq[string]

  UnionHookA = ref object
    hits: seq[string]
  UnionHookB = ref object
    hits: seq[string]

  TcEvHookCtx = ref object
    hits: seq[string]

  UnionGenA = ref object
    hits: seq[string]
  UnionGenB = ref object
    hits: seq[string]

  UnionTmplA = ref object
    hits: seq[string]
  UnionTmplB = ref object
    hits: seq[string]

  AutoHookCtx = ref object
    hits: seq[string]

  TmplHookCtx = ref object
    hits: seq[string]

  OnlyTagged = concept x
    x.specialTag is int

proc runEffect[C: OnlyTagged](c: C, e: SimpleEff) {.used, raises: [].} =
  discard c.specialTag

proc runEffect(c: BaseHookCtx, e: SimpleEff, ev: SimpleEv) {.raises: [].} =
  c.hits.add($e & ":" & ev.tag)

proc runEffect[V](c: GenericHookBox[V], e: SimpleEff, ev: SimpleEv) {.raises: [].} =
  c.hits.add($e & ":" & $c.val & ":" & ev.tag)

proc runEffect(c: ref PlainHookObj, e: SimpleEff, ev: SimpleEv) {.raises: [].} =
  c.hits.add("ref:" & $e & ":" & ev.tag)

proc runEffect(c: UnionHookA | UnionHookB, e: SimpleEff, ev: SimpleEv) {.raises: [].} =
  c.hits.add("union:" & $e & ":" & ev.tag)

proc runEffect(c: TcEvHookCtx, e: SimpleEff, ev: SimpleEv | AltSimpleEv) {.raises: [].} =
  c.hits.add("tcev:" & $e & ":" & ev.tag)

proc runEffect[Ev](c: UnionGenA | UnionGenB, e: SimpleEff, ev: Ev) {.raises: [].} =
  c.hits.add("ugen:" & $e & ":" & ev.tag)

template runEffect(c: UnionTmplA | UnionTmplB, e: SimpleEff, ev: untyped) =
  c.hits.add("utmpl:" & $e & ":" & ev.tag)

proc runEffect(c: AutoHookCtx, e: auto, ev: SimpleEv) {.raises: [].} =
  c.hits.add($e & ":" & ev.tag)

template runEffect(c: TmplHookCtx, e, ev: untyped) =
  c.hits.add($e & ":" & ev.tag)

suite "Core":
  test "step executes exit, region exit, state update, transition, region entry, state entry":
    let m = M.build(initial = Idle / {Setup}, final = {Done}):
      region active = {WorkA, WorkB}
      active.entry / {EnterRegion}
      active.exit / {ExitRegion}
      WorkA.entry / {EnterA}
      WorkA.exit / {ExitA}
      WorkB.entry / {EnterB}
      WorkB.exit / {ExitB}

      Idle -- Go / {TransFx, NotePayload} --> WorkA
      WorkA -- Switch / {TransFx} --> WorkB
      WorkB -- Switch / {TransFx} --> WorkA
      WorkA -- Finish / {TransFx} --> Done
      WorkB -- Finish / {TransFx} --> Done

    let c = Ctx()
    var state = Done
    m.start(c, state)
    check:
      state == Idle
      c.log == @["Setup"]

    # Enter region `active` and state `WorkA` using a ref object event!
    c.log.setLen(0)
    let f1 = m.step(c, state, Ev(trigger: Go, tag: "req-1"))
    check:
      f1.handled
      state == WorkA
      c.log == @["TransFx", "payload:req-1", "EnterRegion", "EnterA"]

    # Intra-region move WorkA --> WorkB does NOT exit or re-enter `active`.
    c.log.setLen(0)
    let f2 = m.step(c, state, Ev(trigger: Switch, tag: "s1"))
    check:
      f2.handled
      state == WorkB
      c.log == @["ExitA", "TransFx", "EnterB"]

    # Exit region `active` going to `Done`: ExitB then ExitRegion then TransFx.
    c.log.setLen(0)
    let f3 = m.step(c, state, Ev(trigger: Finish, tag: "end"))
    check:
      f3.handled
      state == Done
      c.log == @["ExitB", "ExitRegion", "TransFx"]

  test "start runs start effects, region entries containing initial, and initial entries":
    let m = M.build(initial = WorkA / {Setup}, final = {Done}):
      region active = {WorkA, WorkB}
      active.entry / {EnterRegion}
      WorkA.entry / {EnterA}
      WorkA -- Finish --> Done

    let c = Ctx()
    var state = Idle
    m.start(c, state)
    check:
      state == WorkA
      c.log == @["Setup", "EnterRegion", "EnterA"]

  test "nested regions exit inside-out and enter outside-in":
    let m = M.build(initial = Idle, final = {Done}):
      region outer = {WorkA, WorkB}
      region inner = {WorkA}
      outer.entry / {EnterRegion}
      outer.exit / {ExitRegion}
      inner.entry / {EnterA}
      inner.exit / {ExitA}
      Idle -- Go --> WorkA
      WorkA -- Finish --> Done

    let c = Ctx()
    var state = Idle
    discard m.step(c, state, Go)
    check c.log == @["EnterRegion", "EnterA"]
    c.log.setLen(0)
    discard m.step(c, state, Finish)
    check c.log == @["ExitA", "ExitRegion"]

  test "negated guards and lazy once-per-step guard evaluation":
    let m = M.build(initial = Idle, final = {Done}):
      Idle -- Go[Ready, Fast] --> Done
      Idle -- Go[Ready, !Fast] --> WorkA
      Idle -- Go[!Ready] --> WorkB
      {WorkA, WorkB} -- Finish --> Done

    let c1 = Ctx(facts: {Ready})
    var s1 = Idle
    let f1 = m.step(c1, s1, Go)
    check:
      f1.handled
      f1.rank == 1
      s1 == WorkA
      # Ready and Fast were each asked at most once!
      c1.asked == @[Ready, Fast]

    let c2 = Ctx(facts: {})
    var s2 = Idle
    let f2 = m.step(c2, s2, Go)
    check:
      f2.handled
      f2.rank == 2
      s2 == WorkB
      # Fast was never needed because Ready was already false!
      c2.asked == @[Ready]

  test "resolve inspects without mutating state or running effects":
    let m = M.build(initial = Idle, final = {Done}):
      Idle -- Go[Ready] / {TransFx} --> Done
      Idle.exit / {ExitA}
      Done.entry / {EnterA}

    let c = Ctx(facts: {Ready})
    let f = m.resolve(c, Idle, Ev(trigger: Go, tag: "dry"))
    check:
      f.handled
      f.target == Done
      c.log.len == 0
      c.unhandledLog.len == 0

    let u = m.resolve(c, Idle, Ev(trigger: Ping, tag: "dry"))
    check:
      not u.handled
      u.rank == -1
      u.transition.internal
      c.unhandledLog.len == 0

  test "unhandled event leaves state unchanged, runs no effects, and notifies observer":
    let m = M.build(initial = Idle, final = {Done}):
      Idle -- Go / {TransFx} --> Done

    let c = Ctx()
    var state = Idle
    let fired = m.step(c, state, Ev(trigger: Ping, tag: "oops"))
    check:
      not fired.handled
      state == Idle
      c.log.len == 0
      c.unhandledLog == @[(Idle, Ping, "oops")]

  test "self-loop exits and re-enters state, stays in region":
    let m = M.build(initial = WorkA, final = {Done}):
      region active = {WorkA, WorkB}
      active.entry / {EnterRegion}
      active.exit / {ExitRegion}
      WorkA.entry / {EnterA}
      WorkA.exit / {ExitA}
      WorkA -- Ping / {TransFx} --> WorkA
      WorkA -- Finish --> Done

    let c = Ctx()
    var state = WorkA
    discard m.step(c, state, Ping)
    check:
      state == WorkA
      c.log == @["ExitA", "TransFx", "EnterA"]

  test "guard constraint solver handles exclusive, exhaustive, oneOf, and transitive implies":
    var m = M.init(initial = Idle, final = {Done})
    m.addImplies(Admin, Ready)
    m.addExclusive({Admin, Fast})
    check:
      m.isValidFacts({Admin, Ready, Fast}, {Admin, Ready})
      not m.isValidFacts({Admin, Ready, Fast}, {Admin}) # violates Admin -> Ready
      not m.isValidFacts({Admin, Ready, Fast}, {Admin, Ready, Fast}) # violates exclusive
      m.isValidFacts({Admin, Ready, Fast}, {Fast})

    # Transitive implication + exhaustive
    var m2 = M.init(initial = Idle, final = {Done})
    m2.addOneOf({Ready, Fast})
    m2.addImplies(Admin, Ready)
    check:
      not m2.isValidFacts({Ready, Fast}, {})
      not m2.isValidFacts({Ready, Fast}, {Ready, Fast})
      m2.isValidFacts({Ready, Fast}, {Ready})
      m2.isValidFacts({Ready, Fast}, {Fast})
      not m2.isValidFacts({Admin, Fast}, {Admin, Fast}) # Admin -> Ready clashes with exclusive {Ready, Fast}

  test "FsmSharedMachine exposes read-only machine reference":
    let m = M.build(initial = Idle, final = {Done}):
      Idle -- Go --> Done
    let shared = newFsmSharedMachine(m)
    check:
      shared.machineOf.initial == Idle
      shared.machineOf.final == {Done}
      shared.machineOf.transitions(Idle).len == 1

  test "states includes states referenced only by setAmbient":
    var m = M.build(initial = Idle, final = {Done}):
      Idle -- Go --> Done
    m.setAmbient(WorkB, {Ping})
    check:
      WorkB in m.states
      m.verify().len == 1
      m.verify()[0].kind == FsmFindingKind.Unreachable
      m.verify()[0].state == WorkB

  test "laminar region forest normalizes inner-before-outer order and rejects overlaps or duplicates":
    # Declaring inner BEFORE outer still enters outside-in and exits inside-out.
    let m = M.build(initial = Idle, final = {Done}):
      region inner = {WorkA}
      region outer = {WorkA, WorkB}
      inner.entry / {EnterA}
      inner.exit / {ExitA}
      outer.entry / {EnterRegion}
      outer.exit / {ExitRegion}
      Idle -- Go --> WorkA
      WorkA -- Finish --> Done

    let c = Ctx()
    var state = Idle
    discard m.step(c, state, Go)
    check c.log == @["EnterRegion", "EnterA"]
    c.log.setLen(0)
    discard m.step(c, state, Finish)
    check c.log == @["ExitA", "ExitRegion"]

    # Starting inside nested regions also enters outside-in.
    let mStart = M.build(initial = WorkA, final = {Done}):
      region inner = {WorkA}
      region outer = {WorkA, WorkB}
      inner.entry / {EnterA}
      outer.entry / {EnterRegion}
      WorkA -- Finish --> Done
    let cs = Ctx()
    var st = Done
    mStart.start(cs, st)
    check cs.log == @["EnterRegion", "EnterA"]

    # Partial overlap is rejected.
    expect AssertionDefect:
      var bad = M.init(initial = Idle, final = {Done})
      bad.addRegion("r1", {Idle, WorkA})
      bad.addRegion("r2", {WorkA, WorkB})

    # Duplicate state set under a different name is rejected.
    expect AssertionDefect:
      var dup = M.init(initial = Idle, final = {Done})
      dup.addRegion("r1", {WorkA, WorkB})
      dup.addRegion("r2", {WorkA, WorkB})

  test "debug builds enforce guard constraints at runtime in resolve and step":
    when not defined(release) and not defined(fefsmNoConstraintCheck):
      let mOneOf = M.build(initial = Idle, final = {Done}):
        oneOf {Ready, Fast}
        Idle -- Go[Ready] --> WorkA
        Idle -- Go[Fast] --> WorkB
        {WorkA, WorkB} -- Finish --> Done
        triggers Idle, Go
        triggers WorkA, Finish
        triggers WorkB, Finish

      var sOk = Idle
      let fOk = mOneOf.step(Ctx(facts: {Ready}), sOk, Go)
      check fOk.handled and sOk == WorkA

      # Both false violates `oneOf {Ready, Fast}`.
      expect AssertionDefect:
        discard mOneOf.resolve(Ctx(facts: {}), Idle, Go)
      expect AssertionDefect:
        var sBad = Idle
        discard mOneOf.step(Ctx(facts: {}), sBad, Go)

      # Implication violation: Ready is false and Admin is true violates `implies Admin, Ready`.
      let mImp = M.build(initial = Idle, final = {Done}):
        implies Admin, Ready
        Idle -- Go[Ready] --> WorkA
        Idle -- Go[Admin] --> Done
        Idle -- Go --> WorkB
        {WorkA, WorkB} -- Finish --> Done
      expect AssertionDefect:
        discard mImp.resolve(Ctx(facts: {Admin}), Idle, Go)
      expect AssertionDefect:
        var sBad = Idle
        discard mImp.step(Ctx(facts: {Admin}), sBad, Go)

  test "step and start support stack-allocated var value contexts":
    let m = M.build(initial = Idle / {Setup}, final = {Done}):
      Idle -- Go[Ready] / {TransFx} --> Done
      Idle -- Go[!Ready] --> WorkA
      WorkA -- Finish --> Done
      Done.entry / {EnterA}
    var v = ValCtx(facts: {Ready})
    var st = WorkA
    m.start(v, st)
    check:
      st == Idle
      v.log == @["Setup"]
    let fired = m.step(v, st, Go)
    check:
      fired.handled
      st == Done
      v.log == @["Setup", "TransFx", "EnterA"]
    let unh = m.step(v, st, Ping)
    check:
      not unh.handled
      v.unhandledCount == 1

  test "regionIndex uses Nim identifier matching (first character case-sensitive)":
    var m = M.init(initial = Idle, final = {Done})
    m.addRegion("waiting", {WorkA, WorkB})
    m.addRegion("Waiting", {Idle})
    check:
      m.regionIndex("waiting") == 0
      m.regionIndex("wait_ing") == 0
      m.regionIndex("waitIng") == 0
      m.regionIndex("Waiting") == 1
      m.regionIndex("_waiting") == -1
      m.regionIndex("") == -1

  test "FsmSharedMachine copy/dup/destroy lifecycle, nil check, and pure query helpers":
    var uninit: FsmSharedMachine[S, T, G, E]
    check uninit.isNil
    expect AssertionDefect:
      discard uninit.machineOf

    let m = M.build(initial = Idle, final = {Done}):
      Idle -- Go[Ready, !Fast] --> Done
      Idle -- Go --> WorkA
      WorkA -- Finish --> Done
    let s1 = newFsmSharedMachine(m)
    var s2 = s1
    s2 = s2 # self-assignment
    check:
      not s1.isNil
      not s2.isNil
      s2.machineOf.initial == Idle
      m.transitions(Idle)[0].matches({Ready})
      not m.transitions(Idle)[0].matches({Ready, Fast})
      m.transition(Idle, Go, {Ready}).isSome
      m.transition(Idle, Go, {Ready}).get.target == Done
      m.transition(Idle, Go, {}).get.target == WorkA
      m.transition(Idle, Finish, {}).isNone

  test "FsmBits.incl rejects negative indices and stepEffects/startEffectsOf match runtime nested regions":
    var bits: FsmBits
    expect AssertionDefect:
      bits.incl(-1)

    let m = M.build(initial = WorkA / {Setup}, final = {Done}):
      region inner = {WorkA}
      region outer = {WorkA, WorkB}
      inner.entry / {EnterB}
      inner.exit / {ExitB}
      outer.entry / {EnterRegion}
      outer.exit / {ExitRegion}
      WorkA.entry / {EnterA}
      WorkA.exit / {ExitA}
      Done.entry / {NotePayload}
      WorkA -- Finish / {TransFx} --> Done

    let model = toModel(m)
    let ctx = Ctx()
    var st = Idle
    m.start(ctx, st)
    var expectedStart: seq[string]
    for e in model.startEffectsOf():
      expectedStart.add(model.effects[e])
    check ctx.log == expectedStart

    ctx.log.setLen(0)
    discard m.step(ctx, st, Finish)
    var expectedStep: seq[string]
    for e in model.stepEffects(ord(WorkA), model.transitions[ord(WorkA)][0]):
      expectedStep.add(model.effects[e])
    check ctx.log == expectedStep

  test "guard constraint DPLL solver backtracks across multiple exhaustive groups and tracks ambientDeclared":
    type
      BG = enum G0, G1, G2, G3
      BM = FsmMachine[S, T, BG, FsmNoEffect]
    # Branch G0=true conflicts with exhaustive {G2, G3} via exclusives {G0, G2} and {G0, G3};
    # solver must backtrack to G1=true (allowing G2=true).
    var mSat = BM.init(initial = Idle, final = {Done})
    mSat.addExhaustive({G0, G1})
    mSat.addExhaustive({G2, G3})
    mSat.addExclusive({G0, G2})
    mSat.addExclusive({G0, G3})
    check:
      mSat.isValidFacts({}, {})
      not mSat.isValidFacts({G0}, {G0})
      mSat.isValidFacts({G1}, {G1})

    # Adding exclusives for G1 as well makes all branches unsatisfiable after backtracking.
    var mUnsat = mSat
    mUnsat.addExclusive({G1, G2})
    mUnsat.addExclusive({G1, G3})
    check not mUnsat.isValidFacts({}, {})

    # isAmbientDeclared distinguishes explicit setAmbient(s, {}) from untouched states.
    var mAmb = M.init(initial = Idle, final = {Done})
    mAmb.setAmbient(WorkB, {})
    check:
      mAmb.isAmbientDeclared(WorkB)
      not mAmb.isAmbientDeclared(WorkA)
      WorkB in mAmb.states
      WorkA notin mAmb.states

  test "FsmNoEffect machines reject non-empty {noEffect} sets everywhere":
    # Regression: FsmMachine[..., FsmNoEffect] skips executing effects at runtime,
    # so previously passing `{noEffect}` to init, addRegion, addAt, add(FsmStateEffects),
    # or add(FsmStartArrow) was silently accepted and created ghost effects in metadata
    # that never ran. All constructors and mutators must reject non-empty `{noEffect}`.
    type NoEffM = FsmMachine[S, T, FsmNoGuard, FsmNoEffect]
    expect AssertionDefect:
      discard NoEffM.init(initial = Idle, final = {Done}, startEffects = {noEffect})
    expect AssertionDefect:
      var m = NoEffM.init(initial = Idle, final = {Done})
      m.addRegion("r", {WorkA}, entries = {noEffect})
    expect AssertionDefect:
      var m = NoEffM.init(initial = Idle, final = {Done})
      m.addRegion("r", {WorkA}, exits = {noEffect})
    expect AssertionDefect:
      var m = NoEffM.init(initial = Idle, final = {Done})
      m.addAt(
        [
          FsmTransition[S, T, FsmNoGuard, FsmNoEffect](
            source: Idle, triggers: {Go}, target: Done, effects: {noEffect}
          )
        ],
        FsmCodeOrigin(file: "x", line: 1),
      )
    expect AssertionDefect:
      var m = NoEffM.init(initial = Idle, final = {Done})
      m.add(Idle.entry / {noEffect})
    expect AssertionDefect:
      var m = NoEffM.init(initial = Idle, final = {Done})
      m.add(FsmStartArrow[S, FsmNoEffect](target: Idle, effects: {noEffect}))

  test "3-arg-only runEffect supports subtypes, generic boxes, auto/untyped, and unrelated constrained 2-arg overloads":
    # Regression: refuseMissingLifecycleEffect previously used strict `sameType` on
    # getImpl ASTs and checked generic 2-arg heads loosely, rejecting valid 3-arg-only
    # hooks (on machines with zero lifecycle effects) when using subtype contexts,
    # generic containers, auto/untyped templates, or alongside unrelated constrained
    # generic 2-arg runEffect overloads.
    var sm = SimpleM.init(initial = Idle, final = {Done})
    sm.addAt(
      [
        FsmTransition[S, T, FsmNoGuard, SimpleEff](
          source: Idle, triggers: {Go}, target: Done, effects: {Hit}
        )
      ],
      FsmCodeOrigin(file: "test_core", line: 1),
    )

    let sub = SubHookCtx()
    var s1 = Done
    sm.start(sub, s1)
    discard sm.step(sub, s1, SimpleEv(trigger: Go, tag: "sub"))
    check s1 == Done and sub.hits == @["Hit:sub"]

    let box = GenericHookBox[int](val: 7)
    var s2 = Done
    sm.start(box, s2)
    discard sm.step(box, s2, SimpleEv(trigger: Go, tag: "box"))
    check s2 == Done and box.hits == @["Hit:7:box"]

    # Concrete type alias to generic container (`IntHookBox = GenericHookBox[int]`)
    let aliasBox = IntHookBox(val: 9)
    var s2b = Done
    sm.start(aliasBox, s2b)
    discard sm.step(aliasBox, s2b, SimpleEv(trigger: Go, tag: "alias"))
    check s2b == Done and aliasBox.hits == @["Hit:9:alias"]

    # Anonymous `ref PlainHookObj` parameter type
    let refObj = new(PlainHookObj)
    var s2c = Done
    sm.start(refObj, s2c)
    discard sm.step(refObj, s2c, SimpleEv(trigger: Go, tag: "refobj"))
    check s2c == Done and refObj.hits == @["ref:Hit:refobj"]

    # Typeclass union `UnionHookA | UnionHookB` parameter type
    let ub = UnionHookB()
    var s2d = Done
    sm.start(ub, s2d)
    discard sm.step(ub, s2d, SimpleEv(trigger: Go, tag: "union"))
    check s2d == Done and ub.hits == @["union:Hit:union"]

    # Regression: typeclass 3rd parameter (`ev: SimpleEv | AltSimpleEv`) and
    # union context combined with generic/template 3rd parameter previously failed
    # because anonymous `proc` probes cannot accept typeclass parameters in Nim 2.2.
    let tcEv = TcEvHookCtx()
    var s2e = Done
    sm.start(tcEv, s2e)
    discard sm.step(tcEv, s2e, AltSimpleEv(trigger: Go, tag: "alt"))
    check s2e == Done and tcEv.hits == @["tcev:Hit:alt"]

    let uGen = UnionGenB()
    var s2f = Done
    sm.start(uGen, s2f)
    discard sm.step(uGen, s2f, SimpleEv(trigger: Go, tag: "ugen"))
    check s2f == Done and uGen.hits == @["ugen:Hit:ugen"]

    let uTmpl = UnionTmplA()
    var s2g = Done
    sm.start(uTmpl, s2g)
    discard sm.step(uTmpl, s2g, SimpleEv(trigger: Go, tag: "utmpl"))
    check s2g == Done and uTmpl.hits == @["utmpl:Hit:utmpl"]

    let ac = AutoHookCtx()
    var s3 = Done
    sm.start(ac, s3)
    discard sm.step(ac, s3, SimpleEv(trigger: Go, tag: "auto"))
    check s3 == Done and ac.hits == @["Hit:auto"]

    let tc = TmplHookCtx()
    var s4 = Done
    sm.start(tc, s4)
    discard sm.step(tc, s4, SimpleEv(trigger: Go, tag: "tmpl"))
    check s4 == Done and tc.hits == @["Hit:tmpl"]
