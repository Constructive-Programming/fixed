import Fixed.Memory.Runtime.Results

/- A frame cell that borrows a counted reference (Rule MM4.2, case 1).

   Such a field is a *loan*: the cell holds the address, and the counts do not know of it. In `Model.lean` it is a `.word`,
   as every other thing that no count changes, and `Loans` says what address the word is. `shown` is the heap with the
   addresses in place, as the C runtime sees it, where the field is a reference like any other.

   `step_shown`: no legal call looks at a loan, whether what it refers to still lives or not. So all that `Machine.lean`
   proves holds on the real heap: the counts stay exact, and the reset of a frame gives up no loan.
   `loan_join`: nor do the lanes of a fork change what the parent lent before it, so the parent reads it after the join;
   `lane_refuses`: a lane owns no counted value of the parent, so it cannot give up, store or return what a loan names.
   `loan_live`: while the owner keeps its reference, what a loan refers to is there with the same fields, and a `dup`
   makes an owned reference of it. `Examples`: the owner dropped too early, and a cell or its part that escapes. -/
namespace Fixed.Memory.Runtime.Lent

open Borrow (Act Does Spared Reads Kept Outer Whole)

/-- For a cell and a slot of it, the address that is lent there. -/
abbrev Loans := Addr → Nat → Option Addr

variable {L : Loans} {h h' : Heap} {p q : Addr} {ss : List Slot} {st st' : State} {rest : List Addr} {mask : Nat}

/-- The slots as they are in memory, from slot `i` on. -/
def shownSlots (at' : Nat → Option Addr) : Nat → List Slot → List Slot
  | _, [] => []
  | i, .word :: ss => (at' i).elim .word .ref :: shownSlots at' (i + 1) ss
  | i, s :: ss => s :: shownSlots at' (i + 1) ss

/-- The heap as it is in memory. -/
def shown (L : Loans) (h : Heap) : Heap :=
  ⟨h.next, fun p => (h.cells p).map fun c => ⟨c.count, shownSlots (L p) 0 c.slots⟩⟩

/-- Only frame cells borrow, and an address that is not yet used lends nothing. -/
def OnFrames (L : Loans) (h : Heap) : Prop := ∀ p i q, L p i = some q →
  p < h.next ∧ ∀ c, h.cells p = some c → ∃ s, c.count = .frame s

theorem shown_none : ∀ (ss : List Slot) {at' : Nat → Option Addr} {i}, (∀ i, at' i = none) → shownSlots at' i ss = ss
  | [], _, _, _ => rfl
  | s :: ss, at', i, no => by cases s <;> simp [shownSlots, no, shown_none ss no]

theorem shown_length : ∀ (ss : List Slot) {at' : Nat → Option Addr} {i}, (shownSlots at' i ss).length = ss.length
  | [], _, _ => rfl
  | s :: ss, at', i => by cases s <;> simp [shownSlots, shown_length ss]

/-- A slot that is no word is the same in memory. -/
theorem shown_get : ∀ (ss : List Slot) {at' : Nat → Option Addr} {i j : Nat} {s : Slot}, ss[j]? = some s → s ≠ Slot.word →
    (shownSlots at' i ss)[j]? = some s
  | [], _, _, _, _, e, _ => by simp at e
  | t :: ss, at', i, 0, s, e, ne => by simp at e; subst e; cases t <;> simp_all [shownSlots]
  | t :: ss, at', i, j + 1, s, e, ne => by
    have := shown_get ss (at' := at') (i := i + 1) (by simpa using e) ne
    cases t <;> simpa [shownSlots] using this

/-- A word that is lent is a reference in memory. -/
theorem shown_loan : ∀ (ss : List Slot) {at' : Nat → Option Addr} {i j : Nat}, ss[j]? = some Slot.word → at' (i + j) = some q →
    (shownSlots at' i ss)[j]? = some (.ref q)
  | [], _, _, _, e, _ => by simp at e
  | t :: ss, at', i, 0, e, l => by simp at e; subst e; simp at l; simp [shownSlots, l]
  | t :: ss, at', i, j + 1, e, l => by
    have := shown_loan ss (at' := at') (i := i + 1) (j := j) (by simpa using e) (by rw [← l]; congr 1; omega)
    cases t <;> simpa [shownSlots] using this

theorem shown_set : ∀ (ss : List Slot) {at' : Nat → Option Addr} {i j : Nat}, ss[j]? = some Slot.hole →
    shownSlots at' i (ss.set j (.ref q)) = (shownSlots at' i ss).set j (.ref q)
  | [], _, _, _, e => by simp at e
  | t :: ss, at', i, 0, e => by simp at e; subst e; simp [shownSlots]
  | t :: ss, at', i, j + 1, e => by
    have := shown_set ss (at' := at') (i := i + 1) (j := j) (by simpa using e)
    cases t <;> simp [shownSlots, this]

/-- Fields that move out are references the cell owns, so none of them is a loan. -/
theorem shown_moved : ∀ (ss : List Slot) {at' : Nat → Option Addr} {i} (mask : Nat), Moved ss mask →
    (split mask (shownSlots at' i ss)).1 = (split mask ss).1
  | [], _, _, _, _ => rfl
  | s :: ss, at', i, mask, m => by
    have m' : Moved ss (mask / 2) := fun t ht => m t (by
      simp only [split]; split <;> simp [ht])
    have ih := shown_moved ss (at' := at') (i := i + 1) (mask / 2) m'
    by_cases odd : mask % 2 = 1
    · obtain ⟨t, ht⟩ := m s (by simp [split, odd])
      (cases s <;> simp_all [shownSlots, split])
    · cases s <;> simp_all [shownSlots, split]

/-- A cell that no count makes immortal borrows nothing. -/
theorem shown_cell (f : OnFrames L h) {c : Cell} (hp : h.cells p = some c) (ne : ∀ s, c.count ≠ .frame s) :
    (shown L h).cells p = some c := by
  have no : ∀ i, L p i = none := fun i => by
    cases e : L p i with
    | none => rfl
    | some q => obtain ⟨s, hs⟩ := (f p i q e).2 c hp; exact absurd hs (ne s)
  simp [shown, hp, shown_none c.slots no]

theorem shown_put {c : Option Cell} (no : c.isSome → ∀ i, L p i = none) :
    shown L (h.put p c) = (shown L h).put p c := by
  simp only [shown, Heap.put, Heap.mk.injEq, true_and]
  funext r
  by_cases e : r = p
  · subst e
    cases c with
    | none => simp
    | some c => simp [shown_none c.slots (no rfl)]
  · simp [e]

theorem OnFrames.not_counted (f : OnFrames L h) {n ss} (hp : h.cells p = some ⟨.counted n, ss⟩) : ∀ i, L p i = none := fun i => by
  cases e : L p i with
  | none => rfl
  | some q => obtain ⟨s, hs⟩ := (f p i q e).2 _ hp; cases hs

theorem OnFrames.put_counted (f : OnFrames L h) {n ss m ts} (hp : h.cells p = some ⟨.counted n, ss⟩) :
    OnFrames L (h.put p (some ⟨.counted m, ts⟩)) := fun r i q e => by
  refine ⟨(f r i q e).1, fun c hc => ?_⟩
  by_cases ne : r = p
  · subst ne; rw [f.not_counted hp i] at e; cases e
  · rw [put_other ne] at hc; exact (f r i q e).2 c hc

theorem OnFrames.put_none (f : OnFrames L h) : OnFrames L (h.put p Option.none) := fun r i q e => by
  refine ⟨(f r i q e).1, fun c hc => ?_⟩
  by_cases ne : r = p
  · subst ne; simp [put_same] at hc
  · rw [put_other ne] at hc; exact (f r i q e).2 c hc

/-! ## The runtime does not look at a loan -/

theorem dup_shown (f : OnFrames L h) : dup (shown L h) p = (dup h p).map (shown L) := by
  cases hp : h.cells p with
  | none => simp [dup, hp, shown]
  | some c =>
    obtain ⟨k, ss⟩ := c
    cases k with
    | counted n =>
      have hs := shown_cell f hp (by simp)
      cases n with
      | zero => simp [dup, hp, hs]
      | succ n => simp [dup, hp, hs, shown_put (L := L) fun _ => f.not_counted hp]
    | static => simp [dup, hp, shown_cell f hp (by simp)]
    | frame s => simp [dup, hp, shown]

theorem dup_frames (f : OnFrames L h) (r : dup h p = some h') : OnFrames L h' := by
  unfold dup at r
  split at r
  · cases r
  · cases r
  · next hp => cases r; exact f.put_counted hp
  · cases r; exact f

theorem release_shown (f : OnFrames L h) :
    release (shown L h) p = (release h p).map fun (h', d) => (shown L h', d) := by
  cases hp : h.cells p with
  | none => simp [release, hp, shown]
  | some c =>
    obtain ⟨k, ss⟩ := c
    cases k with
    | counted n =>
      have hs := shown_cell f hp (by simp)
      cases n with
      | zero => simp [release, hp, hs]
      | succ n => simp [release, hp, hs, shown_put (L := L) fun _ => f.not_counted hp]
    | static => simp [release, hp, shown_cell f hp (by simp)]
    | frame s => simp [release, hp, shown]

/-- A release leaves the loans on frames, and what it says is dead is counted. -/
theorem release_frames (f : OnFrames L h) {d} (r : release h p = some (h', d)) :
    OnFrames L h' ∧ (d = true → ∃ ss, h'.cells p = some ⟨.counted 0, ss⟩) := by
  unfold release at r
  split at r
  · cases r
  · cases r
  · next n ss hp =>
    cases r
    refine ⟨f.put_counted hp, fun e => ⟨ss, ?_⟩⟩
    have : n = 0 := by simpa using e
    subst this; exact put_same
  · cases r; exact ⟨f, by simp⟩

theorem releaseSlots_shown : ∀ (ss : List Slot) {h pending}, OnFrames L h →
    releaseSlots (shown L h) ss pending = (releaseSlots h ss pending).map fun (h', p) => (shown L h', p)
  | [], _, _, _ => rfl
  | .ref p :: ss, h, pending, f => by
    simp only [releaseSlots, release_shown f, Option.bind_eq_bind]
    cases r : release h p with
    | none => rfl
    | some x => obtain ⟨h1, d⟩ := x; simpa using releaseSlots_shown ss (release_frames f r).1
  | .junk :: _, _, _, _ => rfl
  | .word :: ss, _, _, f => by simpa [releaseSlots] using releaseSlots_shown ss f
  | .hole :: ss, _, _, f => by simpa [releaseSlots] using releaseSlots_shown ss f

/-- What waits to be freed has the count zero, so it is no frame cell, and its slots are as the model has them. -/
def Dead (h : Heap) (pending : List Addr) : Prop := ∀ p ∈ pending, ∀ c, h.cells p = some c → ∃ n, c.count = .counted n

theorem release_dead (r : release h p = some (h', d)) (w : Dead h pending) : Dead h' pending := fun q hq c hc => by
  obtain ⟨l, _⟩ := Borrow.release_less r
  obtain ⟨c0, h0, _, hk⟩ := l.cells q c hc
  obtain ⟨n, hn⟩ := w q hq c0 h0
  cases e : c.count with
  | counted n => exact ⟨n, rfl⟩
  | static => rw [hn, e] at hk; cases hk
  | frame s => rw [hn, e] at hk; cases hk

theorem releaseSlots_keep : ∀ (ss : List Slot) {h pending h' pending'}, OnFrames L h → Dead h pending →
    releaseSlots h ss pending = some (h', pending') → OnFrames L h' ∧ Dead h' pending'
  | [], _, _, _, _, f, w, r => by cases r; exact ⟨f, w⟩
  | .ref p :: ss, h, pending, _, _, f, w, r => by
    simp only [releaseSlots, Option.bind_eq_bind, Option.bind_eq_some_iff] at r
    obtain ⟨⟨h1, d⟩, r1, r2⟩ := r
    obtain ⟨f1, z⟩ := release_frames f r1
    have w1 := release_dead r1 w
    refine releaseSlots_keep ss f1 ?_ r2
    cases d with
    | false => exact w1
    | true =>
      intro q hq c hc
      rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨ts, ht⟩ := z rfl
        rw [ht] at hc; cases hc; exact ⟨0, rfl⟩
      · exact w1 q hq c hc
  | .junk :: _, _, _, _, _, _, _, r => by cases r
  | .word :: ss, _, _, _, _, f, w, r => releaseSlots_keep ss f w (by simpa [releaseSlots] using r)
  | .hole :: ss, _, _, _, _, f, w, r => releaseSlots_keep ss f w (by simpa [releaseSlots] using r)

theorem sweep_shown : ∀ (fuel : Nat) {h pending}, OnFrames L h → Dead h pending →
    sweep fuel (shown L h) pending = (sweep fuel h pending).map (shown L) ∧
      ∀ h', sweep fuel h pending = some h' → OnFrames L h'
  | fuel, h, [], f, _ => by cases fuel <;> exact ⟨rfl, fun _ r => by cases r; exact f⟩
  | 0, _, _ :: _, _, _ => ⟨rfl, fun _ r => by cases r⟩
  | fuel + 1, h, p :: pending, f, w => by
    cases hp : h.cells p with
    | none => simp [sweep, hp, shown]
    | some c =>
      obtain ⟨n, hn⟩ := w p (by simp) c hp
      have f1 := f.put_none (p := p)
      have w1 : Dead (h.put p none) pending := fun q hq c hc => by
        by_cases e : q = p
        · subst e; simp [put_same] at hc
        · rw [put_other e] at hc; exact w q (by simp [hq]) c hc
      have hs := shown_cell f hp (by simp [hn])
      have e1 : (shown L h).put p none = shown L (h.put p none) := (shown_put (by simp)).symm
      simp only [sweep, hp, hs, e1, releaseSlots_shown c.slots f1, Option.bind_eq_bind]
      cases r : releaseSlots (h.put p none) c.slots pending with
      | none => simp
      | some x =>
        obtain ⟨h1, ps⟩ := x
        obtain ⟨f2, w2⟩ := releaseSlots_keep _ f1 w1 r
        simpa using sweep_shown fuel f2 w2

theorem drop_shown (f : OnFrames L h) : drop (shown L h) p = (drop h p).map (shown L) ∧
    ∀ h', drop h p = some h' → OnFrames L h' := by
  simp only [drop, release_shown f, Option.bind_eq_bind]
  cases r : release h p with
  | none => simp
  | some x =>
    obtain ⟨h1, d⟩ := x
    obtain ⟨f1, z⟩ := release_frames f r
    cases d with
    | false => exact ⟨rfl, fun _ r => by cases r; exact f1⟩
    | true =>
      have w : Dead h1 [p] := fun q hq c hc => by
        simp at hq; subst hq
        obtain ⟨ts, ht⟩ := z rfl
        rw [ht] at hc; cases hc; exact ⟨0, rfl⟩
      simpa [shown] using sweep_shown h.next f1 w

theorem dropSlots_shown : ∀ (ss : List Slot) {h}, OnFrames L h →
    dropSlots (shown L h) ss = (dropSlots h ss).map (shown L) ∧ ∀ h', dropSlots h ss = some h' → OnFrames L h'
  | [], _, f => ⟨rfl, fun _ r => by cases r; exact f⟩
  | .ref p :: ss, h, f => by
    obtain ⟨e, k⟩ := drop_shown (p := p) f
    simp only [dropSlots, e, Option.bind_eq_bind]
    cases r : drop h p with
    | none => simp
    | some h1 => simpa using dropSlots_shown ss (k h1 r)
  | .junk :: _, _, _ => ⟨rfl, fun _ r => by cases r⟩
  | .word :: ss, _, f => by simpa [dropSlots] using dropSlots_shown ss f
  | .hole :: ss, _, f => by simpa [dropSlots] using dropSlots_shown ss f

theorem dupSlots_shown : ∀ (ss : List Slot) {h}, OnFrames L h →
    dupSlots (shown L h) ss = (dupSlots h ss).map (shown L) ∧ ∀ h', dupSlots h ss = some h' → OnFrames L h'
  | [], _, f => ⟨rfl, fun _ r => by cases r; exact f⟩
  | .ref p :: ss, h, f => by
    simp only [dupSlots, dup_shown f, Option.bind_eq_bind]
    cases r : dup h p with
    | none => simp
    | some h1 => simpa using dupSlots_shown ss (dup_frames f r)
  | .junk :: _, _, _ | .word :: _, _, _ | .hole :: _, _, _ => ⟨rfl, fun _ r => by cases r⟩

theorem reclaim_shown (f : OnFrames L h) {n ts} (hp : h.cells p = some ⟨.counted n, ts⟩) :
    reclaim (shown L h) p ss mask = (reclaim h p ss mask).map (shown L) := by
  have e : (shown L h).put p (some ⟨.counted 1, emptied ss⟩) = shown L (h.put p (some ⟨.counted 1, emptied ss⟩)) :=
    (shown_put fun _ => f.not_counted hp).symm
  simp only [reclaim, e]
  exact (dropSlots_shown _ (f.put_counted hp)).1

theorem releaseShared_shown (f : OnFrames L h) : releaseShared (shown L h) p = (releaseShared h p).map (shown L) := by
  simp only [releaseShared, release_shown f, Option.bind_eq_bind]
  cases r : release h p with
  | none => rfl
  | some x => obtain ⟨h1, d⟩ := x; cases d <;> simp

theorem reuse_shown (f : OnFrames L h) (m : Moved (slotsOf h p) mask) :
    reuse (shown L h) p mask = (reuse h p mask).map fun (h', t) => (shown L h', t) := by
  cases hp : h.cells p with
  | none => simp [reuse, hp, shown]
  | some c =>
    obtain ⟨k, ss⟩ := c
    have m : Moved ss mask := by simpa [slotsOf, hp] using m
    have hs : (shown L h).cells p = some ⟨k, shownSlots (L p) 0 ss⟩ := by simp [shown, hp]
    by_cases one : k = .counted 1
    · subst one
      rw [shown_cell f hp (by simp)] at hs
      have hs := shown_cell f hp (by simp)
      simp only [reuse, hp, hs, reclaim_shown f hp, Option.bind_eq_bind, Option.pure_def]
      cases reclaim h p ss mask <;> rfl
    · have other : ∀ (g : Heap) (ts : List Slot), g.cells p = some ⟨k, ts⟩ → reuse g p mask =
          ((dupSlots g (split mask ts).1).bind (releaseShared · p)).map fun h' => (h', none) := fun g ts hg => by
        unfold reuse; rw [hg]
        split
        · next e => cases e
        · next e => cases e; exact absurd rfl one
        · next e =>
          cases e
          simp only [Option.bind_eq_bind, Option.pure_def]
          cases dupSlots g (split mask ts).1 with
          | none => rfl
          | some g1 => simp only [Option.bind_some]; cases releaseShared g1 p <;> rfl
      obtain ⟨e, k'⟩ := dupSlots_shown (split mask ss).1 f
      rw [other _ _ hs, other _ _ hp, shown_moved ss mask m, e]
      cases r : dupSlots h (split mask ss).1 with
      | none => rfl
      | some h1 =>
        simp only [Option.map_some, Option.bind_some, releaseShared_shown (k' h1 r)]
        cases releaseShared h1 p <;> rfl

theorem dropMoved_shown (f : OnFrames L h) (m : Moved (slotsOf h p) mask) :
    dropMoved (shown L h) p mask = (dropMoved h p mask).map (shown L) := by
  simp only [dropMoved, reuse_shown f m, Option.bind_eq_bind, Option.pure_def]
  cases reuse h p mask with
  | none => rfl
  | some x => obtain ⟨h1, t⟩ := x; cases t <;> simp [shown_put]

theorem reuseExcl_shown (f : OnFrames L h) (hp : h.cells p = some ⟨.counted 1, ss⟩) :
    reuseExcl (shown L h) p mask = (reuseExcl h p mask).map (shown L) := by
  simp only [reuseExcl, hp, shown_cell f hp (by simp), reclaim_shown f hp]

theorem allocAt_shown (f : OnFrames L h) {ts} (hp : h.cells p = some ⟨.counted 1, ts⟩) :
    allocAt (shown L h) p ss = (allocAt h p ss).map (shown L) := by
  simp only [allocAt, hp, shown_cell f hp (by simp)]
  split
  · simp [shown_put (L := L) fun _ => f.not_counted hp]
  · rfl

theorem fill_shown {i : Nat} (hole : (slotsOf h p)[i]? = some .hole) : fill (shown L h) p i q = (fill h p i q).map (shown L) := by
  cases hp : h.cells p with
  | none => simp [slotsOf, hp] at hole
  | some c =>
    obtain ⟨k, ss⟩ := c
    have hi : ss[i]? = some .hole := by simpa [slotsOf, hp] using hole
    have hs : (shown L h).cells p = some ⟨k, shownSlots (L p) 0 ss⟩ := by simp [shown, hp]
    have hi' := shown_get ss (at' := L p) (i := 0) hi (by simp)
    simp only [fill, hp, hs, hi, hi', true_or, and_true]
    split
    · simp only [Option.map_some, Option.some.injEq]
      simp only [shown, Heap.put, Heap.mk.injEq, true_and]
      funext r
      by_cases e : r = p
      · subst e; simp [shown_set ss hi]
      · simp [e]
    · rfl

theorem reset_shown (s : Nat) : reset (shown L h) s = shown L (reset h s) := by
  refine congrArg (Heap.mk h.next) (funext fun r => ?_)
  have e : inScope s ((h.cells r).map fun c => ⟨c.count, shownSlots (L r) 0 c.slots⟩) = inScope s (h.cells r) := by
    rcases h.cells r with _ | ⟨k, ss⟩
    · rfl
    · cases k <;> rfl
  show (if inScope s ((h.cells r).map fun c => ⟨c.count, shownSlots (L r) 0 c.slots⟩) = true then none
    else (h.cells r).map _) = (if inScope s (h.cells r) = true then none else h.cells r).map _
  by_cases i : inScope s (h.cells r) = true <;> simp [e, i]

/-- A cell that is made in front of every address in use, with the loans `m`. -/
def Loans.lend (L : Loans) (p : Addr) (m : Nat → Option Addr) : Loans := fun r i => if r = p then m i else L r i

/-- The constructor stores the loans with the other fields. -/
theorem alloc_shown (L : Loans) (h : Heap) (m : Nat → Option Addr) (k : Count) :
    alloc (shown L h) k (shownSlots m 0 ss) = shown (Loans.lend L h.next m) (alloc h k ss) := by
  simp only [alloc, shown, Heap.mk.injEq, true_and]
  funext r
  by_cases e : r = h.next
  · subst e; simp [show Loans.lend L h.next m h.next = m from funext fun i => by simp [Loans.lend]]
  · simp [e, show Loans.lend L h.next m r = L r from funext fun i => by simp [Loans.lend, e]]

theorem lend_frames (f : OnFrames L h) (m : Nat → Option Addr) (s : Nat) :
    OnFrames (Loans.lend L h.next m) (alloc h (.frame s) ss) := fun r i q e => by
  by_cases ne : r = h.next
  · subst ne; exact ⟨Nat.lt_succ_self _, fun c hc => by simp [alloc] at hc; subst hc; exact ⟨s, rfl⟩⟩
  · simp only [Loans.lend, ne, ite_false] at e
    obtain ⟨lt, k⟩ := f r i q e
    exact ⟨Nat.lt_succ_of_lt lt, fun c hc => k c (by simpa [alloc, ne] using hc)⟩

/-- The state as it is in memory. What the program owns is the same: a loan is no reference of its own. -/
def State.shown (L : Loans) (st : State) : State := { st with heap := Lent.shown L st.heap }

/-- **No legal call looks at a loan.** On the real heap it does what it does in the model, also where what was lent is
    gone. So no count depends on a loan, and the reset of a frame gives none up. -/
theorem step_shown (f : OnFrames L st.heap) (o : Op) (hl : legal st o = true) :
    step (State.shown L st) o = (step st o).map (State.shown L) := by
  have slots : ∀ {p mask}, movable st.heap p mask = true →
      (split mask (slotsOf (shown L st.heap) p)).1 = (split mask (slotsOf st.heap p)).1 := fun {p mask} hm => by
    have m := movable_ok hm
    cases hp : st.heap.cells p with
    | none => simp [slotsOf, shown, hp]
    | some c =>
      have m : Moved c.slots mask := by simpa [slotsOf, hp] using m
      simpa [slotsOf, shown, hp] using shown_moved c.slots mask m
  have plain : ∀ (k : Count) (ss : List Slot), alloc (shown L st.heap) k ss = shown L (alloc st.heap k ss) := fun k ss => by
    have no : ∀ i, L st.heap.next i = none := fun i => by
      cases e : L st.heap.next i with
      | none => rfl
      | some q => exact absurd (f _ i q e).1 (Nat.lt_irrefl _)
    simp only [alloc, shown, Heap.mk.injEq, true_and]
    funext r
    by_cases e : r = st.heap.next
    · subst e; simp [shown_none ss no]
    · simp [e]
  cases o with
  | alloc ss | static ss | frame ss | result d ss =>
    simp only [step, State.shown, State.scope, plain, Option.map_some]; rfl
  | dup p => simp only [step, State.shown, dup_shown f, Option.bind_eq_bind, Option.pure_def]; cases dup st.heap p <;> rfl
  | drop p =>
    simp only [step, State.shown, (drop_shown f).1, Option.bind_eq_bind, Option.pure_def]; cases drop st.heap p <;> rfl
  | read p i =>
    simp only [legal, Bool.and_eq_true] at hl
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hl.2
    obtain ⟨s, hs, ht⟩ := Option.bind_eq_some_iff.mp hq
    have hs' : (slotsOf (shown L st.heap) p)[i]? = some s := by
      cases hp : st.heap.cells p with
      | none => simp [slotsOf, hp] at hs
      | some c =>
        have hs : c.slots[i]? = some s := by simpa [slotsOf, hp] using hs
        simpa [slotsOf, shown, hp] using shown_get c.slots (at' := L p) (i := 0) hs (by rintro rfl; cases ht)
    simp only [step, State.shown, hs, hs', Option.bind_some, ht, dup_shown f, Option.bind_eq_bind, Option.pure_def]
    cases dup st.heap q <;> rfl
  | dropMoved p mask =>
    simp only [legal, Bool.and_eq_true] at hl
    simp only [step, State.shown, dropMoved_shown f (movable_ok hl.2), slots hl.2, Option.bind_eq_bind, Option.pure_def]
    cases dropMoved st.heap p mask <;> rfl
  | reuse p mask =>
    simp only [legal, Bool.and_eq_true] at hl
    simp only [step, State.shown, reuse_shown f (movable_ok hl.2), slots hl.2, Option.bind_eq_bind, Option.pure_def]
    cases reuse st.heap p mask <;> rfl
  | reuseExcl p mask =>
    simp only [legal, Bool.and_eq_true] at hl
    simp only [step, State.shown, reuseExcl_shown f (unique_ok hl.2), slots hl.1.2, Option.bind_eq_bind, Option.pure_def]
    cases reuseExcl st.heap p mask <;> rfl
  | allocAt p ss =>
    simp only [legal, Bool.and_eq_true] at hl
    simp only [step, State.shown, allocAt_shown f (unique_ok hl.1.1.2), Option.bind_eq_bind, Option.pure_def]
    cases allocAt st.heap p ss <;> rfl
  | fill head path i v =>
    simp only [legal, Bool.and_eq_true, beq_iff_eq] at hl
    simp only [step, State.shown, fill_shown hl.1.1.2, Option.bind_eq_bind, Option.pure_def]
    cases fill st.heap (path.getLastD head) i v <;> rfl
  | enter ds => rfl
  | leave => simp [step, State.shown, reset_shown, State.scope]

theorem step_frames (g : Good st) (f : OnFrames L st.heap) {o : Op} (hl : legal st o = true) (r : step st o = some st') :
    OnFrames L st'.heap := fun p i q e => by
  obtain ⟨st1, h1, _, k⟩ := step_ok g o hl
  rw [r] at h1; cases h1
  obtain ⟨lt, c0⟩ := f p i q e
  refine ⟨Nat.lt_of_lt_of_le lt (k.next ▸ Nat.le_add_right _ _), fun c hc => ?_⟩
  rcases k.cells p c hc with ⟨d, hd, hk⟩ | ⟨rfl, _⟩
  · obtain ⟨s, hs⟩ := c0 d hd
    rw [hs] at hk
    cases e : c.count <;> rw [e] at hk <;> cases hk
    exact ⟨_, rfl⟩
  · exact absurd lt (Nat.lt_irrefl _)

/-! ## A program with loans -/

/-- A call of the runtime, or a constructor of a frame cell with the loans `m`, each in a slot that is a word in the
    model. -/
inductive Step where
  | op (o : Op)
  | lend (ss : List Slot) (m : Nat → Option Addr)

/-- The model and its loans after a program; `none` where a call is not legal. -/
def exec : Loans → State → List Step → Option (Loans × State)
  | L, st, [] => some (L, st)
  | L, st, .op o :: more => if legal st o then (step st o).bind (exec L · more) else none
  | L, st, .lend ss m :: more =>
    if legal st (.frame ss) then (step st (.frame ss)).bind (exec (L.lend st.heap.next m) · more) else none

/-- The same program on the real heap: nothing but the calls and the stores. -/
def real : State → List Step → Option State
  | st, [] => some st
  | st, .op o :: more => (step st o).bind (real · more)
  | st, .lend ss m :: more =>
    real { st with
      heap := alloc st.heap (.frame st.scope) (shownSlots m 0 ss), roots := st.heap.next :: without st.roots (targets ss) } more

/-- **Programs with loans are safe and leak nothing**: the runtime stops at no call, the real heap is the model's with
    the loans in place, and its counts are exact. That says nothing of a read of a loan, which is `loan_live`. -/
theorem exec_real : ∀ (ops : List Step) {L L' : Loans} {st st' : State}, exec L st ops = some (L', st') → Good st →
    OnFrames L st.heap → Good st' ∧ OnFrames L' st'.heap ∧ real (State.shown L st) ops = some (State.shown L' st')
  | [], _, _, _, _, r, g, f => by cases r; exact ⟨g, f, rfl⟩
  | .op o :: more, L, _, st, _, r, g, f => by
    simp only [exec] at r
    split at r
    · next hl =>
      obtain ⟨st1, h1, r⟩ := Option.bind_eq_some_iff.mp r
      obtain ⟨_, h2, g1, _⟩ := step_ok g o hl
      rw [h1] at h2; cases h2
      obtain ⟨g', f', e⟩ := exec_real more r g1 (step_frames g f hl h1)
      exact ⟨g', f', by simp only [real, step_shown f o hl, h1, Option.map_some, Option.bind_some, e]⟩
    · cases r
  | .lend ss m :: more, L, _, st, _, r, g, f => by
    simp only [exec] at r
    split at r
    · next hl =>
      obtain ⟨st1, h1, r⟩ := Option.bind_eq_some_iff.mp r
      obtain ⟨_, h2, g1, _⟩ := step_ok g _ hl
      rw [h1] at h2; cases h2
      cases h1
      obtain ⟨g', f', e⟩ := exec_real more r g1 (lend_frames f m _)
      refine ⟨g', f', ?_⟩
      rw [← e]
      simp only [real, State.shown, State.scope, alloc_shown]
      rfl
    · cases r

/-! ## The owner -/

theorem loan_at (s : Reads rest st.dests.length st.heap st')
    (hq : Held st.heap rest q) :
    (∃ c c', st.heap.cells q = some c ∧ st'.heap.cells q = some c' ∧ c'.slots = c.slots ∧
      c'.count.kind = c.count.kind) ∧
    ∃ h1, dup st'.heap q = some h1 ∧ Act rest st.dests.length st' ⟨h1, q :: st'.roots, st'.dests⟩ := by
  have hq' := s.kept.held hq
  obtain ⟨h1, r, _⟩ := dup_ok s.good.valid (held_live s.good.valid (hq'.mono fun _ => List.mem_append_right _))
  exact ⟨s.kept q hq, h1, r, .take hq' r⟩

/-- At the store the loan is as it is. -/
theorem loan_start (g : Good ⟨st.heap, st.roots ++ rest, st.dests⟩) : Reads rest st.dests.length st.heap st :=
  ⟨g, fun q hq => by
    obtain ⟨c, hc⟩ := held_live g.valid (hq.mono fun _ => List.mem_append_right _)
    exact ⟨c, c, hc, hc, rfl, rfl⟩, Nat.le_refl _⟩

/-- **A loan is good while its owner keeps its reference.** `rest` is what the owners hold at the store, none of it in a
    deeper scope, and nothing that runs until the use gives it up (`Does`: the code may take its own references to parts
    of it). Then what the cell borrows is there at the use with the fields it had, and a `dup` makes an owned reference
    of it with the counts exact.

    `rest` has the references of every caller, as the counts are exact only with all of them. A caller may be in the
    middle of building a list on the heap (`Whole`): no legal step reaches its hole. For a list on a caller's frame see
    `loan_live_spared`. -/
theorem loan_live (g : Good ⟨st.heap, st.roots ++ rest, st.dests⟩) (w : Whole st.heap rest)
    (out : Outer st.heap rest st.dests.length) (hq : Held st.heap rest q) (d : Does rest st.dests.length st st') :
    (∃ c c', st.heap.cells q = some c ∧ st'.heap.cells q = some c' ∧ c'.slots = c.slots ∧
      c'.count.kind = c.count.kind) ∧
    ∃ h1, dup st'.heap q = some h1 ∧ Does rest st.dests.length st ⟨h1, q :: st'.roots, st'.dests⟩ :=
  let ⟨k, h1, r, a⟩ := loan_at (Borrow.builds_ok w out (loan_start g) d) hq
  ⟨k, h1, r, .more d a⟩

/-- **The same while a caller builds a list on a frame**, if no step until the use fills a hole that the callers can
    reach (`Spared`). The counts do not say that, so it is asked.

    A call may be given a caller's cell to fill, with the address of its hole. During that call the reference to the cell
    is the callee's, in `st.roots`, and `rest` is what the callers hold without it. So the loan needs an owner other than
    that cell: what only that cell reaches is not `Held` by `rest`, and the theorem says nothing of it. -/
theorem loan_live_spared (g : Good ⟨st.heap, st.roots ++ rest, st.dests⟩)
    (out : Outer st.heap rest st.dests.length) (hq : Held st.heap rest q) (d : Spared rest st.dests.length st st') :
    (∃ c c', st.heap.cells q = some c ∧ st'.heap.cells q = some c' ∧ c'.slots = c.slots ∧
      c'.count.kind = c.count.kind) ∧
    ∃ h1, dup st'.heap q = some h1 ∧ Does rest st.dests.length st ⟨h1, q :: st'.roots, st'.dests⟩ :=
  let ⟨k, h1, r, a⟩ := loan_at (Borrow.spared_ok out (loan_start g) d) hq
  ⟨k, h1, r, .more d.does a⟩

/-- A part read out of what is lent is lent by the same owner. -/
theorem loan_part {c : Cell} (hq : Held st.heap rest q) (hc : st.heap.cells q = some c) (hp : p ∈ targets c.slots) :
    Held st.heap rest p := .field hq hc hp

/-- What a read of a loan gives in memory: the address lent. -/
theorem loan_read {c : Cell} {i : Nat} (hp : st.heap.cells p = some c) (hi : c.slots[i]? = some .word)
    (l : L p i = some q) : (slotsOf (shown L st.heap) p)[i]? = some (.ref q) := by
  simpa [slotsOf, shown, hp] using shown_loan c.slots (at' := L p) (i := 0) hi (by simpa using l)

/-! ## Lanes -/

variable {f : Fork}

/-- **A loan lives across a join.** The parent's owners, all it has but the array the lanes fill, keep their references
    while the lanes run. Then the cell that borrows and what it borrows are as they were before the fork, and the parent
    may go on reading the loan, or take a reference of its own. -/
theorem loan_join {ds : List (List Nat)} {c : Cell} (k : f.Ok) (hp : f.before.cells p = some c) (ne : p ≠ f.out)
    (hq : Held f.before (f.base.erase f.out) q) :
    (f.join ds).heap.cells p = some c ∧ (∃ d, f.before.cells q = some d ∧ (f.join ds).heap.cells q = some d) ∧
      ∃ h, dup (f.join ds).heap q = some h ∧ Good ⟨h, q :: (f.join ds).roots, ds⟩ := by
  have v := erase_valid k.was.valid k.mem
  obtain ⟨d, hd⟩ := held_live v (hq.mono fun _ => List.mem_cons_of_mem _)
  have neq : q ≠ f.out := by
    rintro rfl
    obtain ⟨ss, one⟩ := k.one
    exact Borrow.alone_unlent (own := [f.out]) v (by simp) one hq
  exact ⟨(k.kept p (v.toExact.fresh p c hp) ne).trans hp,
    ⟨d, hd, (k.kept q (v.toExact.fresh q d hd) neq).trans hd⟩,
    Results.join_take (ts := []) k (by simp) hq⟩

/-- **A loan does not escape into a lane.** What it refers to is counted and the parent's, and a lane may neither count,
    drop nor take it apart, nor put it into the result. -/
theorem lane_refuses {i n mask : Nat} {l : Lane} {ss : List Slot} (k : f.Ok) (hi : f.lanes[i]? = some l)
    (hq : f.before.cells q = some ⟨.counted n, ss⟩) :
    laneLegal f.depth f.heap l (.op (.dup q)) = false ∧ laneLegal f.depth f.heap l (.op (.drop q)) = false ∧
      laneLegal f.depth f.heap l (.op (.dropMoved q mask)) = false ∧ ∀ j, laneLegal f.depth f.heap l (.put j q) = false := by
  have no : q ∉ l.roots := fun hm => by
    have okl := k.lane i l hi
    rcases okl.roots q hm with h | ⟨c, hc, hk⟩
    · exact absurd (k.was.valid.fresh q _ hq) (Nat.not_lt.mpr (okl.own q h).1)
    · rw [hq] at hc; cases hc; exact hk rfl
  have none : l.roots.count q = 0 := List.count_eq_zero.mpr no
  simp [laneLegal, legal, Lane.state, no, fields, targets, Slot.target, none]

/-! ## What goes wrong otherwise -/

namespace Examples

/-- A counted cell 0 that is owned, and a frame cell 1 that borrows it. -/
def lent : List Step := [.op (.alloc [.word]), .op (.enter []), .lend [.word] fun i => if i = 0 then some 0 else none]

/-- The real cells after a program, and what it owns. -/
def outcome (ops : List Step) : Option (List (Addr × Cell) × List Addr) :=
  (exec (fun _ _ => none) .empty ops).bind fun (_, _) => (real .empty ops).map fun st =>
    ((List.range st.heap.next).filterMap fun p => (st.heap.cells p).map (p, ·), st.roots)

/- The count of the owner's cell stays 1, and the program owns both. -/
example : outcome lent = some ([(0, ⟨.counted 1, [.word]⟩), (1, ⟨.frame 1, [.ref 0]⟩)], [1, 0]) := by decide

/- The frame ends, and its reset gives up nothing. Then the owner frees the cell, once. -/
example : outcome (lent ++ [.op (.drop 1), .op .leave]) = some ([(0, ⟨.counted 1, [.word]⟩)], [0]) := by decide
example : outcome (lent ++ [.op (.drop 1), .op .leave, .op (.drop 0)]) = some ([], []) := by decide

/- **The owner dropped too early**: no call is refused, but the frame cell refers to a freed cell, and the next `dup` of
   what is read there stops. `loan_live` does not hold: the drop is of the owner's reference. -/
example : outcome (lent ++ [.op (.drop 0)]) = some ([(1, ⟨.frame 1, [.ref 0]⟩)], [1]) := by decide
example : ((real .empty (lent ++ [.op (.drop 0)])).bind fun st => dup st.heap 0).isNone := by decide

/- **The cell escapes**: with a reference to it the frame does not end, and no counted cell may hold it. -/
example : outcome (lent ++ [.op .leave]) = none := by decide
example : outcome (lent ++ [.op (.alloc [.ref 1])]) = none := by decide

/- **What is lent escapes** as if it were owned: it has one reference and the owner gives that up, so a cell that took
   it without a `dup` would refer to a freed one. -/
example : outcome (lent ++ [.op (.alloc [.ref 0]), .op (.drop 0)]) = none := by decide

/- **The cell taken apart**: its loan moves out as if the cell had owned it. That is not legal, as no count was made. -/
example : outcome (lent ++ [.op (.dropMoved 1 1)]) = none := by decide

/- A counted field that is no loan is still refused. -/
example : outcome [.op (.alloc [.word]), .op (.enter []), .op (.frame [.ref 0])] = none := by decide

end Examples

end Fixed.Memory.Runtime.Lent
