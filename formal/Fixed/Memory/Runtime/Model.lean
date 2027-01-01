/- The heap as `compiler/src/main/resources/runtime/fixed_rt.c` implements it
   (spec/memory_management.md PR3.1, PR3.2, PR6.1.a, PR7.3, MM7.1, MM11). Each definition names the
   C function it mirrors, and `Conformance.lean` replays runs of this model against that file.

   A function returns `none` where the C code would touch a freed cell, read an unwritten slot, or
   stop with an internal error in a checked build. The runtime knows no owners, so neither does
   this file: `Invariant.lean` relates the counts to the references the program holds. -/
namespace Fixed.Memory.Runtime

abbrev Addr := Nat

/-- One payload slot, with its bit of the reference map. -/
inductive Slot where
  /-- Not marked: a scalar, an immediate, a code pointer. -/
  | word
  /-- Marked, a counted reference. -/
  | ref (p : Addr)
  /-- Marked, holding the marker of an unfilled hole (`fx_hole`, null), which a drop skips. -/
  | hole
  /-- Marked and not written: a hole whose marker was left out. It holds the old field of a reused
      cell, already released, or nothing defined. -/
  | junk
  deriving DecidableEq, Repr

/-- The count word: a count, or the immortal sentinel of a static or a frame cell. The runtime
    tells the last two apart from a counted cell only; the scope is what `fx_frame_reset` uses. -/
inductive Count where
  | counted (n : Nat)
  | static
  | frame (scope : Nat)
  deriving DecidableEq, Repr

structure Cell where
  count : Count
  slots : List Slot
  deriving DecidableEq, Repr

structure Heap where
  next : Addr
  cells : Addr → Option Cell

def Slot.target : Slot → Option Addr
  | .ref p => some p
  | _ => none

def targets (ss : List Slot) : List Addr := ss.filterMap Slot.target

def Heap.empty : Heap := ⟨0, fun _ => none⟩

def Heap.put (h : Heap) (p : Addr) (c : Option Cell) : Heap :=
  { h with cells := fun q => if q = p then c else h.cells q }

/-- `fx_alloc` (count `counted 1`), `fx_frame_alloc` and a static cell, with the stores that follow.
    The stores move the references in: no child is counted again. -/
def alloc (h : Heap) (count : Count) (slots : List Slot) : Heap :=
  ⟨h.next + 1, fun q => if q = h.next then some ⟨count, slots⟩ else h.cells q⟩

/-- `fx_dup`. -/
def dup (h : Heap) (p : Addr) : Option Heap :=
  match h.cells p with
  | none | some ⟨.counted 0, _⟩ => none
  | some ⟨.counted (n + 1), ss⟩ => some (h.put p (some ⟨.counted (n + 2), ss⟩))
  | some _ => some h

/-- `release`: one reference gone, and whether it was the last. -/
def release (h : Heap) (p : Addr) : Option (Heap × Bool) :=
  match h.cells p with
  | none | some ⟨.counted 0, _⟩ => none
  | some ⟨.counted (n + 1), ss⟩ => some (h.put p (some ⟨.counted n, ss⟩), n == 0)
  | some _ => some (h, false)

/-- `release_children_but_last` and the `release` of the last child in `free_cell`: each child whose
    count reaches zero waits on `pending`, and the last one is taken next, as the top of the stack. -/
def releaseSlots : Heap → List Slot → List Addr → Option (Heap × List Addr)
  | h, [], pending => some (h, pending)
  | h, .ref p :: ss, pending => do
    let (h', dead) ← release h p
    releaseSlots h' ss (if dead then p :: pending else pending)
  | _, .junk :: _, _ => none
  | h, _ :: ss, pending => releaseSlots h ss pending

/-- The loop of `free_cell`. The fuel bounds its iterations, each of which frees one cell. -/
def sweep : Nat → Heap → List Addr → Option Heap
  | _, h, [] => some h
  | 0, _, _ :: _ => none
  | fuel + 1, h, p :: pending =>
    match h.cells p with
    | none => none
    | some c => do
      let (h', pending') ← releaseSlots (h.put p none) c.slots pending
      sweep fuel h' pending'

/-- `fx_drop`. -/
def drop (h : Heap) (p : Addr) : Option Heap := do
  let (h', dead) ← release h p
  if dead then sweep h.next h' [p] else some h'

/-- The slots a mask of moved fields names, and the others. -/
def split : Nat → List Slot → List Slot × List Slot
  | _, [] => ([], [])
  | mask, s :: ss =>
    let (moved, rest) := split (mask / 2) ss
    if mask % 2 = 1 then (s :: moved, rest) else (moved, s :: rest)

/-- `drop_children_but`, given the slots that did not move. -/
def dropSlots : Heap → List Slot → Option Heap
  | h, [] => some h
  | h, .ref p :: ss => do dropSlots (← drop h p) ss
  | _, .junk :: _ => none
  | h, _ :: ss => dropSlots h ss

/-- `dup_moved`. -/
def dupSlots : Heap → List Slot → Option Heap
  | h, [] => some h
  | h, .ref p :: ss => do dupSlots (← dup h p) ss
  | _, _ :: _ => none

/-- `release_shared`: the count is not 1, so never the last reference. -/
def releaseShared (h : Heap) (p : Addr) : Option Heap := do
  let (h', dead) ← release h p
  if dead then none else some h'

/-- A reuse token's payload: the block, with an empty reference map. -/
def emptied (ss : List Slot) : List Slot := ss.map fun _ => .word

/-- `reclaim_but`: the cell of count 1 keeps its block and loses its children but the moved ones. -/
def reclaim (h : Heap) (p : Addr) (ss : List Slot) (mask : Nat) : Option Heap :=
  dropSlots (h.put p (some ⟨.counted 1, emptied ss⟩)) (split mask ss).2

/-- `fx_reuse_moved`, and `fx_reuse` with the empty mask: the token, or null. -/
def reuse (h : Heap) (p : Addr) (mask : Nat) : Option (Heap × Option Addr) :=
  match h.cells p with
  | none => none
  | some ⟨.counted 1, ss⟩ => do return (← reclaim h p ss mask, some p)
  | some ⟨_, ss⟩ => do return (← releaseShared (← dupSlots h (split mask ss).1) p, none)

/-- `fx_reuse_excl_moved`, and `fx_reuse_excl` with the empty mask: no test, so any other count is
    an error (`FX_CHECK_EXCL`). -/
def reuseExcl (h : Heap) (p : Addr) (mask : Nat) : Option Heap :=
  match h.cells p with
  | some ⟨.counted 1, ss⟩ => reclaim h p ss mask
  | _ => none

/-- `fx_drop_moved`: the end of a cell taken apart. For a static or frame cell the C code leaves out
    the `dup`s: no cell it may refer to as built has a count, so they change nothing. -/
def dropMoved (h : Heap) (p : Addr) (mask : Nat) : Option Heap := do
  let (h', token) ← reuse h p mask
  return if token.isSome then h'.put p none else h'

/-- `fx_alloc_at` with a token, and the stores. The block keeps its size (PR6.2). -/
def allocAt (h : Heap) (token : Addr) (slots : List Slot) : Option Heap :=
  match h.cells token with
  | some ⟨.counted 1, ss⟩ =>
    if ss = emptied ss ∧ ss.length = slots.length then some (h.put token (some ⟨.counted 1, slots⟩))
    else none
  | _ => none

/-- `fx_reuse_excl_moved` and then `fx_alloc_at` on a frame cell: another cell of the same size in its memory. No
    count is read or written, and what it held is uncounted. -/
def rebuild (h : Heap) (p : Addr) (slots : List Slot) : Option Heap :=
  match h.cells p with
  | some ⟨.frame s, ss⟩ => if ss.length = slots.length then some (h.put p (some ⟨.frame s, slots⟩)) else none
  | _ => none

/-- `fx_fill`, or the plain store where the marker was left out: in a heap cell or a frame cell. -/
def fill (h : Heap) (p : Addr) (i : Nat) (v : Addr) : Option Heap :=
  match h.cells p with
  | some ⟨k, ss⟩ =>
    if k ≠ .static ∧ (ss[i]? = some .hole ∨ ss[i]? = some .junk) then
      some (h.put p (some ⟨k, ss.set i (.ref v)⟩))
    else none
  | none => none

def inScope (s : Nat) : Option Cell → Bool
  | some ⟨.frame t, _⟩ => s ≤ t
  | _ => false

/-- `fx_frame_reset` to the mark of scope `s`: a bump reset, which drops nothing. -/
def reset (h : Heap) (s : Nat) : Heap :=
  { h with cells := fun q => if inScope s (h.cells q) then none else h.cells q }

end Fixed.Memory.Runtime
