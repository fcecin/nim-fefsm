## Immutable, atomically reference-counted handle to a `FsmMachine` for
## zero-copy driver creation across threads (`FsmSharedMachine`).
##
## Exported by `fefsm/fsm_driver` only, keeping `fefsm/fsm_core` free of
## `std/atomics` and heap/refcount plumbing.
##
## Invariants:
## * The machine inside a box never mutates after `newFsmSharedMachine`, so threads
##   read it without locks; only the atomic reference count is mutated.
## * Each non-nil handle owns one reference; the handle dropping the last reference
##   frees the box after every prior read in other threads (release/acquire fence).
## * No box exists at compile time (`newFsmSharedMachine` raises `AssertionDefect`
##   in the Nim VM).

{.push raises: [].}

import std/atomics
import ../fsm_core

type
  FsmSharedBox[S, T, G, E] = object
    refs: Atomic[int]
    data: FsmMachine[S, T, G, E]

  FsmSharedMachine*[S, T, G, E] = object
    ## Immutable, atomically reference-counted shared handle to a `FsmMachine`.
    ## Safe to copy across drivers and threads without copying transition tables.
    box: ptr FsmSharedBox[S, T, G, E]

# The reference count of a shared machine. The machine does not change after
# `newFsmSharedMachine`, so the count is the only memory that threads write.

func initSharedRef(p: ptr Atomic[int]) {.inline.} =
  ## Relaxed: no other thread can see the box yet.
  {.cast(noSideEffect).}:
    p[].store(1, moRelaxed)

func incSharedRef(p: ptr Atomic[int]) {.inline.} =
  ## Relaxed: the caller holds a reference, so the box cannot go away, and
  ## nothing else depends on the order of this write.
  {.cast(noSideEffect).}:
    discard p[].fetchAdd(1, moRelaxed)

func decSharedRef(p: ptr Atomic[int]): int {.inline.} =
  ## The count before the decrement. Acquire and release: the thread that drops
  ## the last reference frees the box, and it must come after each use of the
  ## box in the other threads.
  {.cast(noSideEffect).}:
    p[].fetchSub(1, moAcquireRelease)

func `=destroy`*[S, T, G, E](x: FsmSharedMachine[S, T, G, E]) =
  when nimvm:
    discard
  else:
    if x.box != nil:
      if decSharedRef(addr x.box.refs) == 1:
        {.cast(noSideEffect).}:
          `=destroy`(x.box[].data)
          deallocShared(x.box)

func `=dup`*[S, T, G, E](
    src: FsmSharedMachine[S, T, G, E]
): FsmSharedMachine[S, T, G, E] =
  when nimvm:
    discard
  else:
    if src.box != nil:
      incSharedRef(addr src.box.refs)
    result.box = src.box

func `=copy`*[S, T, G, E](
    dest: var FsmSharedMachine[S, T, G, E], src: FsmSharedMachine[S, T, G, E]
) =
  when nimvm:
    discard
  else:
    if dest.box == src.box:
      return
    `=destroy`(dest)
    wasMoved(dest)
    if src.box != nil:
      incSharedRef(addr src.box.refs)
    dest.box = src.box

func isNil*[S, T, G, E](s: FsmSharedMachine[S, T, G, E]): bool {.inline.} =
  ## True when `s` is an uninitialized (default-valued) shared handle.
  s.box == nil

func newFsmSharedMachine*[S, T, G, E](
    m: FsmMachine[S, T, G, E]
): FsmSharedMachine[S, T, G, E] =
  ## Wraps `m` in an immutable, thread-safe shared handle for zero-copy driver creation.
  when nimvm:
    raiseAssert "FsmSharedMachine is a runtime shared handle; use FsmMachine at compile time"
  else:
    {.cast(noSideEffect).}:
      let box = cast[ptr FsmSharedBox[S, T, G, E]](
        allocShared0(sizeof(FsmSharedBox[S, T, G, E]))
      )
      initSharedRef(addr box.refs)
      box.data = m
      result = FsmSharedMachine[S, T, G, E](box: box)

func machineOf*[S, T, G, E](
    s: FsmSharedMachine[S, T, G, E]
): lent FsmMachine[S, T, G, E] {.inline.} =
  ## Read-only view of the underlying `FsmMachine`.
  if s.box == nil:
    raiseAssert "cannot read machineOf from an uninitialized FsmSharedMachine"
  s.box[].data
