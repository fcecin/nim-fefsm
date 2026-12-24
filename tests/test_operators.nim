## Tests of the operators that `notation` and `useNotation` declare for the types
## of one machine: `--`, `!`, `[]`, `/`, `entry` and `exit`. `fefsm` has no such
## operator for the enums of other code.

import std/macros
import fefsm
import ./compile_check

type
  S = enum Idle, Wait, Run
  Other = enum Here, There
  T = enum Go, Retry
  G = enum Ready, Fast
  E = enum Log, Beep

# Three machines of one module share enums, so each operator is declared once.
notation(S, T, G, E)
notation(Other, T, G, E)
notation(Other, S, FsmNoGuard, FsmNoEffect)

type M = FsmMachine[S, T, G, E]

machine lamp:
  initial Off
  effects Ring
  Off -- Push[Wired] / {Ring} --> On
  Off -- Push[!Wired]
  On -- Push --> Off
  triggers Off, Push
  triggers On, Push

# A module can have routines of its own with the names of the operators.
func entry(state: LampState): string = "into " & $state
func exit(state: LampState): string = "out of " & $state
func `!`(guard: LampGuard): string = "no " & $guard

# Routines with names that the library uses inside do not take their place.
func fefsmGuardLabel(triggers: T, guards: seq[FsmGuardTerm[G]]): FsmArrowGuardLabel[T, G] =
  raiseAssert "called the label builder of the application"

func fefsmGuardLabel(
    triggers: set[T], guards: varargs[FsmGuardTerm[G]]
): FsmArrowGuardLabel[T, G] =
  raiseAssert "called the label builder of the application"

func guardLabelOf(
    triggers: set[T], first: G, more: openArray[FsmGuardTerm[G]]
): FsmArrowGuardLabel[T, G] =
  raiseAssert "called the label builder of the application"

macro isTyped(call: typed): bool =
  ## True when the compiler took an operator of `notation` for `call`. These
  ## are private to the module.
  newLit(not call[0].isExported)

suite "Operators of notation":
  test "each operator is one of the module":
    check:
      isTyped(!Ready)
      isTyped(Go[Ready])
      isTyped(Go[!Ready])
      isTyped(Go[Ready, !Fast])
      isTyped({Go, Retry}[Ready])
      isTyped({Go, Retry}[!Ready, Fast])
      isTyped(Go / Log)
      isTyped(Go / {Log})
      isTyped({Go, Retry} / Log)
      isTyped({Go, Retry} / {Log})
      isTyped(Idle / Log)
      isTyped(Idle / {Log})
      isTyped(entry(Idle))
      isTyped(entry({Idle, Wait}))
      isTyped(exit(Idle))
      isTyped(exit({Idle, Wait}))
      isTyped(Here.entry)

  test "no operator takes an enum of no notation, and `not` negates no guard":
    type
      Free = enum FreeA
      FreeFx = enum FreeLog
      FreeGuard = enum FreeOk
    check:
      not compiles(!FreeA)
      not compiles(FreeA / FreeLog)
      not compiles({FreeA} / {FreeLog})
      not compiles(FreeA[FreeOk])
      not compiles(FreeA[!FreeOk])
      not compiles(entry(FreeA))
      not compiles(FreeA.exit)
      not compiles(not Ready)
      not compiles(Go[not Ready])
      # Values of two machines give no label.
      not compiles(Go / Ring)
      not compiles(Push[Ready])
      # `FsmNoGuard` and `FsmNoEffect` get no operator.
      not compiles(!noGuard)
      not compiles(Here / noEffect)

  test "useNotation declares the operators in a local scope, and one time":
    type
      Lane = enum North, South
      Beat = enum Tick
      Rule = enum Calm
      Sound = enum Chime
    proc arrows(): seq[string] =
      useNotation(Lane, Beat, Rule, Sound)
      useNotation(Lane, Beat, Rule, Sound)
      for made in [
        (North -- Tick --> South)[0], ({North} -- {Tick}[!Calm] / {Chime} --> South)[0],
        (North -- Tick[Calm] / Chime --> North)[0], (South -- Tick).internal[0],
      ]:
        result.add($made)
      doAssert North.entry.states == {North} and exit({South}).exit
    check:
      arrows() == @[
        "North -- Tick --> South", "North -- Tick[!Calm] / {Chime} --> South",
        "North -- Tick[Calm] / {Chime} --> North", "South -- Tick",
      ]
      not compiles(North -- Tick)
      not compiles(!Calm)
    # `notation` declared these at the top level, so nothing is there two times.
    useNotation(S, T, G, E)
    check $(Idle -- Go[!Ready] / Log --> Run)[0] == "Idle -- Go[!Ready] / {Log} --> Run"

  test "each form of label gives the same transition as `build`":
    var m = M.init(initial = Idle)
    m.add(Idle -- Go --> Run)
    m.add(Idle -- {Go, Retry} --> Run)
    m.add(Idle -- Go[Ready] --> Run)
    m.add(Idle -- Go[!Ready] --> Run)
    m.add(Idle -- {Go, Retry}[Ready, !Fast] --> Run)
    m.add(Idle -- Go / Log --> Run)
    m.add(Idle -- Go / {Log} --> Run)
    m.add(Idle -- {Go, Retry} / Log --> Run)
    m.add(Idle -- {Go, Retry} / {Log, Beep} --> Run)
    m.add(Idle -- Go / {Log, Beep} --> Run)
    m.add(Idle -- Go[Ready] / Log --> Run)
    m.add(Idle -- Go[!Ready, Fast] / {Log, Beep} --> Run)
    m.add(Idle -- {Go, Retry}[!Ready, !Fast] / {Log})
    m.add({Idle, Wait} -- Go / Log --> Run)
    m.add({Idle, Wait} -- Retry[Fast] / {Beep})
    m.add(entry(Idle) / Log)
    m.add(Wait.entry / {Log, Beep})
    m.add(entry({Wait, Run}) / {Beep})
    m.add(exit(Idle) / {Log})
    m.add(exit({Wait, Run}) / Beep)
    m.add(Run.exit / {Log})
    m.add(initial Idle / {Log})

    let built = M.build(initial = Idle / {Log}):
      Idle -- Go --> Run
      Idle -- {Go, Retry} --> Run
      Idle -- Go[Ready] --> Run
      Idle -- Go[!Ready] --> Run
      Idle -- {Go, Retry}[Ready, !Fast] --> Run
      Idle -- Go / Log --> Run
      Idle -- Go / {Log} --> Run
      Idle -- {Go, Retry} / Log --> Run
      Idle -- {Go, Retry} / {Log, Beep} --> Run
      Idle -- Go / {Log, Beep} --> Run
      Idle -- Go[Ready] / Log --> Run
      Idle -- Go[!Ready, Fast] / {Log, Beep} --> Run
      Idle -- {Go, Retry}[!Ready, !Fast] / {Log}
      {Idle, Wait} -- Go / Log --> Run
      {Idle, Wait} -- Retry[Fast] / {Beep}
      entry(Idle) / Log
      Wait.entry / {Log, Beep}
      entry({Wait, Run}) / {Beep}
      exit(Idle) / {Log}
      exit({Wait, Run}) / Beep
      Run.exit / {Log}
    check diff(m, built) == newSeq[string]()

    m.add(initial Run / Beep)
    check:
      m.initial == Run
      m.startEffects == {Beep}

  test "a typed label takes `{}`, and an empty guard list stays an error":
    let label = Go / {}
    check:
      label.triggers == {Go}
      label.effects == {}
      not compiles(Go[])
      not compiles({Go}[])
      # A label with a guard or an effect of another machine is no label here.
      not compiles(Idle -- Go[Here] --> Run)
      not compiles(Idle -- Go / Ring --> Run)

  test "a module keeps its own routines with the names of the operators":
    check:
      entry(LampState.Off) == "into Off"
      LampState.On.exit == "out of On"
      !LampGuard.Wired == "no Wired"
      # The states of the other machine still have their marks.
      entry(Idle).states == {Idle}

const
  lampModule = """
import fefsm
machine door:
  initial Closed
  effects Creak, Slam
  Closed -- Open[Locked] / {Creak}
  Closed -- Open[!Locked] / {Creak} --> Ajar
  Ajar -- Shut / {Slam} --> Closed
  triggers Closed, Open
  triggers Ajar, Shut
machine plain:
  initial Up
  Up -- Flip --> Down
  Down -- Flip --> Up
  triggers Up, Flip
  triggers Down, Flip
"""
    ## Two machines for another module. Each has the `notation` of `machine`.

  moduleCases: seq[Case] = @[
    (
      "machine_declares_no_operators", 0, "a machine declares no operators in its own module (R02-04)",
      """
import fefsm
machine lamp:
  initial Off
  Off -- Flip --> On
  On -- Flip --> Off
  triggers Off, Flip
  triggers On, Flip
doAssert not compiles(Off -- Flip --> On)
useNotation(LampMachine)
doAssert $(Off -- Flip --> On)[0] == "Off -- Flip --> On"
""",
      "",
    ),
    (
      "imported_plain", 0, "machine does not export `--`, while build and addText work without notation",
      """
import fefsm, doors
doAssert not compiles(Up -- Flip --> Down)
let built = PlainMachine.build(initial = Up):
  Up -- Flip --> Down
  {Up, Down} -- {Flip} --> Up
doAssert built.transitions(Up).len == 2
""",
      "",
    ),
    (
      "imported_no_operators", 2, "the operators of a machine stay out of importers",
      """
import fefsm, doors
discard Closed -- Open / Creak --> Ajar
""",
      "undeclared identifier: '--'",
    ),
    (
      "imported_use", 0, "useNotation gives each operator to a module that imports the types",
      """
import fefsm, doors
useNotation(DoorState, DoorTrigger, DoorGuard, DoorEffect)
useNotation(PlainState, PlainTrigger, FsmNoGuard, FsmNoEffect)

var copy = DoorMachine.init(initial = Closed)
copy.add(Closed -- Open[Locked] / Creak)
copy.add({Closed} -- {Open}[!Locked] / {Creak} --> Ajar)
copy.add(Ajar -- Shut / {Slam} --> Closed)
copy.setTriggers(Closed, {Open})
copy.setTriggers(Ajar, {Shut})
doAssert diff(copy, door).len == 0
copy.add(Ajar.entry / Slam)
copy.add(exit({Closed, Ajar}) / {Creak})
copy.add(initial Ajar / {Slam})
doAssert copy.entryEffects(Ajar) == {Slam} and copy.exitEffects(Closed) == {Creak}
doAssert copy.initial == Ajar and copy.startEffects == {Slam}
doAssert $(Up -- Flip --> Down)[0] == "Up -- Flip --> Down"

type Other = enum Zero
doAssert not compiles(!Zero) and not compiles(Zero / Slam) and not compiles(Zero.entry)

# `build` and `addText` work with the types alone.
let built = DoorMachine.build(initial = Closed):
  Closed -- Open[!Locked] / Creak --> Ajar
var read = DoorMachine.init(initial = Ajar)
read.addText($door)
doAssert built.transitions(Closed).len == 1 and diff(read, door).len == 0
""".replace("read.addText($door)", "const text = $door\nread.addText(text)"),
      "",
    ),
    (
      "imported_twice", 0, "a module that uses the notation adds nothing to the ones that import it",
      """
import fefsm, doors, helper
useNotation(DoorState, DoorTrigger, DoorGuard, DoorEffect)
doAssert $(Closed -- Open[!Locked] --> Ajar)[0] == helperText()
doAssert not compiles(helper.`--`(Closed, Open))
""",
      "",
    ),
    (
      "imported_scope", 0, "useNotation works in the body of a proc of another module",
      """
import fefsm, doors
proc text(): string =
  useNotation(DoorState, DoorTrigger, DoorGuard, DoorEffect)
  $(Closed -- Open[!Locked] / Creak --> Ajar)[0]
doAssert text() == "Closed -- Open[!Locked] / {Creak} --> Ajar"
doAssert not compiles(Open[!Locked])
""",
      "",
    ),
    (
      "shares_enums", 0, "modules whose machines share enums do not collide",
      """
import fefsm, shared, first, second
useNotation(First, T, G, E)
useNotation(Second, T, G, E)
let arrows = @[
  (First.A -- Go[Ready, !Fast] / Log --> First.B)[0],
  (First.A -- {Go}[!Ready] / {Log} --> First.B)[0],
  (First.A -- Go / Log --> First.B)[0],
]
doAssert $arrows[0] == "A -- Go[Ready, !Fast] / {Log} --> B"
doAssert $arrows[1] == "A -- Go[!Ready] / {Log} --> B"
doAssert $arrows[2] == "A -- Go / {Log} --> B"
doAssert $(Second.P -- Go / Log --> Second.Q)[0] == "P -- Go / {Log} --> Q"
doAssert (First.A.entry / Log).states == {First.A}
notation(Third, T, G, E)
doAssert $(X -- Go[!Ready] / Log --> X)[0] == "X -- Go[!Ready] / {Log} --> X"
""",
      "",
    ),
    (
      "selective", 0, "the operators work with a selective import",
      """
from fefsm import useNotation, `-->`, `$`, FsmStateMark
import shared
useNotation(Third, T, G, E)
doAssert (!Ready).negated
doAssert $(X -- Go[Ready, !Fast] --> X)[0] == "X -- Go[Ready, !Fast] --> X"
doAssert $(X -- {Go, Stop}[!Fast] --> X)[0] == "X -- {Go, Stop}[!Fast] --> X"
doAssert $(X -- Go / Log --> X)[0] == "X -- Go / {Log} --> X"
doAssert entry(X).states == {X} and exit({X}).exit
""",
      "",
    ),
    (
      "one_arg_shorthand", 0, "1-arg notation and useNotation accept machine types and values",
      """
import fefsm, doors

# Machine type alias and const machine value (including FsmNoGuard / FsmNoEffect).
useNotation(DoorMachine)
useNotation(door)
useNotation(plain)

doAssert $(Closed -- Open[!Locked] / Creak --> Ajar)[0] == "Closed -- Open[!Locked] / {Creak} --> Ajar"
doAssert $(Up -- Flip --> Down)[0] == "Up -- Flip --> Down"
doAssert not compiles(!noGuard)

# Value overload does not evaluate its argument at run time.
var evals = 0
proc makeDoor(): DoorMachine =
  inc evals
  DoorMachine.init(initial = Closed)

proc scoped(): string =
  type
    Step = enum Start, Stop
    Act = enum Run
    LocalM = FsmMachine[Step, Act, FsmNoGuard, FsmNoEffect]
  useNotation(LocalM)
  useNotation(makeDoor())
  doAssert evals == 0
  $(Start -- Run --> Stop)[0]

doAssert scoped() == "Start -- Run --> Stop"

# 1-arg notation on a FsmMachine type alias at module top level.
type
  Deck = enum Top, Bottom
  Move = enum Draw
  DeckM = FsmMachine[Deck, Move, FsmNoGuard, FsmNoEffect]
notation(DeckM)
doAssert $(Top -- Draw --> Bottom)[0] == "Top -- Draw --> Bottom"
""",
      "",
    ),
    (
      "one_arg_selective", 0, "1-arg useNotation works with a selective import",
      """
from fefsm import useNotation, `-->`, `/`, `$`
import doors
useNotation(door)
doAssert $(Closed -- Open[!Locked] / {Creak} --> Ajar)[0] == "Closed -- Open[!Locked] / {Creak} --> Ajar"
useNotation(PlainMachine)
doAssert $(Up -- Flip --> Down)[0] == "Up -- Flip --> Down"
""",
      "",
    ),
  ]

checkMessages(
  "operator_modules", "Operators across modules", "", moduleCases,
  modules = {
    "doors": lampModule,
    "helper": """
import fefsm, doors
useNotation(DoorState, DoorTrigger, DoorGuard, DoorEffect)
proc helperText*(): string = $(Closed -- Open[!Locked] --> Ajar)[0]
""",
    "shared": """
type
  Third* = enum X
  T* = enum Go, Stop
  G* = enum Ready, Fast
  E* = enum Log
""",
    "first": """
import fefsm, shared
type First* {.pure.} = enum A, B
notation(First, T, G, E)
""",
    "second": """
import fefsm, shared
type Second* {.pure.} = enum P, Q
notation(Second, T, G, E)
""",
  },
)
