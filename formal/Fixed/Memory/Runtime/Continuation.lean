import Fixed.Memory.Runtime.Machine

/- Perceus reference-counting safety for multi-shot continuation cells on the runtime
   heap model (`Model.lean`, `Cells.lean`, `Machine.lean`, `Stacks.lean`).

   A continuation frame is an ordinary `Heap` cell (`alloc`) whose slot 0 holds
   `inner_k : Option Addr` (a reference to the outer continuation cell, or `.word` when
   there is none) and whose slots 1..m hold the live references of the yield point.
   Capturing moves those owned references into the cell; preparing another shot does one
   `dup` of the head cell only; resuming is `dropMoved` (Rule PR6.1.a) with a mask that
   selects every reference slot: uniquely held cells transfer their fields with no
   `dup`, shared cells duplicate each moved field and decrement the head count, and
   unresumed drops release the unshared chain and decrement a shared outer cell.

   The concrete counterexamples show the two unsafe compile-time choices:
   `excl_reuse_unsound` reuses a live-across-yield variable exclusively when its count is
   2, and `frame_across_yield_unsound` keeps a `Frame` cell live across a reset, where a
   promoted `Heap` cell stays valid. -/
namespace Fixed.Memory.Runtime

/-- Safety invariant used in this file: exact counts, no dangling reference, no cycle,
    and no unwritten field. -/
abbrev Ok (st : State) : Prop := Good st

/-- Move every `.ref` slot of `ss` (the mask used for `dropMoved` of a continuation cell). -/
def refMask : List Slot → Nat
  | [] => 0
  | .ref _ :: ss => 1 + 2 * refMask ss
  | _ :: ss => 2 * refMask ss

theorem split_refMask_fst : ∀ ss : List Slot,
    (split (refMask ss) ss).1 = ss.filter (fun s => s.target.isSome) := by
  intro ss
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | ref q =>
      have hdiv : (1 + 2 * refMask ss) / 2 = refMask ss := by omega
      have hmod : (1 + 2 * refMask ss) % 2 = 1 := by omega
      simp only [refMask, split, hdiv, hmod, List.filter_cons]
      simp only [show (1 = 1) = True from propext (Iff.intro (fun _ => trivial) (fun _ => rfl)),
        ite_true]
      rw [ih]
      simp [Slot.target]
    | word =>
      have hdiv : (2 * refMask ss) / 2 = refMask ss := by omega
      have hmod : (2 * refMask ss) % 2 = 0 := by omega
      simp only [refMask, split, hdiv, hmod, List.filter_cons]
      simp only [show (0 = 1) = False from propext
        (Iff.intro (fun h => absurd h (by decide)) (fun h => absurd h (by decide))), ite_false]
      rw [ih]
      simp [Slot.target]
    | hole =>
      have hdiv : (2 * refMask ss) / 2 = refMask ss := by omega
      have hmod : (2 * refMask ss) % 2 = 0 := by omega
      simp only [refMask, split, hdiv, hmod, List.filter_cons]
      simp only [show (0 = 1) = False from propext
        (Iff.intro (fun h => absurd h (by decide)) (fun h => absurd h (by decide))), ite_false]
      rw [ih]
      simp [Slot.target]
    | junk =>
      have hdiv : (2 * refMask ss) / 2 = refMask ss := by omega
      have hmod : (2 * refMask ss) % 2 = 0 := by omega
      simp only [refMask, split, hdiv, hmod, List.filter_cons]
      simp only [show (0 = 1) = False from propext
        (Iff.intro (fun h => absurd h (by decide)) (fun h => absurd h (by decide))), ite_false]
      rw [ih]
      simp [Slot.target]

theorem targets_filter_some (v : List Slot) :
    targets (v.filter fun s => s.target.isSome) = targets v := by
  simp only [targets, List.filterMap_filter]
  congr 1
  funext s
  cases s <;> rfl

theorem refMask_targets (ss : List Slot) :
    targets (split (refMask ss) ss).1 = targets ss := by
  rw [split_refMask_fst, targets_filter_some]

theorem refMask_moved : ∀ ss : List Slot, Moved ss (refMask ss) := by
  intro ss s hs
  rw [split_refMask_fst] at hs
  have hsome : s.target.isSome = true := by
    induction ss with
    | nil => simp at hs
    | cons t ts ih =>
      simp only [List.filter_cons] at hs
      split at hs
      · next ht =>
        rcases List.mem_cons.mp hs with rfl | hts
        · exact ht
        · exact ih hts
      · next ht =>
        exact ih hs
  cases s with
  | ref q => exact ⟨q, rfl⟩
  | word => simp [Slot.target] at hsome
  | hole => simp [Slot.target] at hsome
  | junk => simp [Slot.target] at hsome

theorem movable_of_moved {h : Heap} {p : Addr} {mask : Nat} {ss : List Slot}
    (hp : h.cells p = some ⟨.counted 1, ss⟩) (moved : Moved ss mask) :
    movable h p mask = true := by
  simp only [movable, slotsOf, hp, Option.map_some, Option.getD_some, List.all_eq_true]
  intro s hs
  obtain ⟨q, rfl⟩ := moved s hs
  rfl

theorem movable_of_moved_cell {h : Heap} {p : Addr} {mask : Nat} {c : Cell}
    (hp : h.cells p = some c) (moved : Moved c.slots mask) :
    movable h p mask = true := by
  simp only [movable, slotsOf, hp, Option.map_some, Option.getD_some, List.all_eq_true]
  intro s hs
  obtain ⟨q, rfl⟩ := moved s hs
  rfl

/-- Slot 0 of a continuation frame: `inner_k` if present, a scalar placeholder otherwise. -/
def innerSlot : Option Addr → Slot
  | some p => .ref p
  | none => .word

/-- The slots of a continuation cell: slot 0 is the optional inner continuation, slots
    1..m are the live references across the yield point. -/
def contSlots (inner : Option Addr) (live : List Addr) : List Slot :=
  innerSlot inner :: live.map Slot.ref

def optList : Option Addr → List Addr
  | none => []
  | some p => [p]

theorem targets_map_ref : ∀ live : List Addr, targets (live.map Slot.ref) = live := by
  intro live
  induction live with
  | nil => rfl
  | cons a t ih =>
    change List.filterMap Slot.target (Slot.ref a :: List.map Slot.ref t) = a :: t
    simp only [List.filterMap_cons, Slot.target]
    rw [← targets, ih]

theorem contSlots_targets (inner : Option Addr) (live : List Addr) :
    targets (contSlots inner live) = optList inner ++ live := by
  cases inner with
  | none =>
    simp only [contSlots, innerSlot, optList, List.nil_append]
    change List.filterMap Slot.target (Slot.word :: List.map Slot.ref live) = live
    simp only [List.filterMap_cons, Slot.target]
    exact targets_map_ref live
  | some p =>
    simp only [contSlots, innerSlot, optList, List.singleton_append]
    change List.filterMap Slot.target (Slot.ref p :: List.map Slot.ref live) = p :: live
    simp only [List.filterMap_cons, Slot.target]
    exact congrArg (List.cons p) (targets_map_ref live)

theorem contSlots_moved (inner : Option Addr) (live : List Addr) :
    Moved (contSlots inner live) (refMask (contSlots inner live)) :=
  refMask_moved _

theorem contSlots_split_targets (inner : Option Addr) (live : List Addr) :
    targets (split (refMask (contSlots inner live)) (contSlots inner live)).1 =
      optList inner ++ live := by
  rw [refMask_targets, contSlots_targets]

/-! ## Capture, duplication and resumption of continuation cells -/

/-- **Capturing a yield frame.**  Allocating a continuation cell moves `inner_k` and all
    live references into a fresh counted cell; exact counts, no dangling references and
    no cycles are preserved (`Ok`). -/
theorem capture_ok {st : State} (g : Ok st) (inner : Option Addr) (live : List Addr)
    (hl : legal st (.alloc (contSlots inner live)) = true) :
    ∃ st', step st (.alloc (contSlots inner live)) = some st' ∧ Ok st' ∧
      st'.heap.next = st.heap.next + 1 ∧
      st'.heap.cells st.heap.next = some ⟨.counted 1, contSlots inner live⟩ ∧
      st'.roots = st.heap.next :: without st.roots (targets (contSlots inner live)) := by
  obtain ⟨st', hs, hg, _⟩ := step_ok g _ hl
  have hstep : step st (.alloc (contSlots inner live)) =
      some ({ heap := alloc st.heap (.counted 1) (contSlots inner live),
              roots := st.heap.next :: without st.roots (targets (contSlots inner live)),
              dests := st.dests } : State) := rfl
  rw [hstep] at hs
  cases hs
  refine ⟨_, hstep, hg, ?_, ?_, rfl⟩
  · simp [alloc]
  · simp [alloc]

/-- **Preparing another shot.**  A `dup` of the head continuation cell is one reference
    count increment on that cell only; every other cell is untouched and `Ok` holds. -/
theorem dup_shot_ok {st : State} (g : Ok st) {p : Addr} (hp : p ∈ st.roots)
    {k : Nat} {ss : List Slot}
    (hc : st.heap.cells p = some ⟨.counted (k + 1), ss⟩) :
    ∃ st', step st (.dup p) = some st' ∧ Ok st' ∧
      st'.roots = p :: st.roots ∧
      st'.heap.cells p = some ⟨.counted (k + 2), ss⟩ ∧
      (∀ q, q ≠ p → st'.heap.cells q = st.heap.cells q) := by
  have hl : legal st (.dup p) = true := by simp [legal, hp]
  obtain ⟨st', hs, hg, _⟩ := step_ok g _ hl
  have hstep : step st (.dup p) =
      some ({ heap := st.heap.put p (some ⟨.counted (k + 2), ss⟩),
              roots := p :: st.roots, dests := st.dests } : State) := by
    simp [step, dup, hc]
  rw [hstep] at hs
  cases hs
  refine ⟨_, hstep, hg, rfl, ?_, ?_⟩
  · simp [Heap.put]
  · intro q hq
    simp [Heap.put, hq]

theorem split_targets_subset (mask : Nat) (ss : List Slot) {q : Addr}
    (hq : q ∈ targets (split mask ss).1) : q ∈ targets ss := by
  have hc := split_count (q := q) mask ss
  have pos : 0 < (targets (split mask ss).1).count q := List.count_pos_iff.mpr hq
  have : 0 < (targets ss).count q := by omega
  exact List.count_pos_iff.mp this

theorem acyclic_not_target {h : Heap} (a : Acyclic h) {p : Addr} {c : Cell}
    (hp : h.cells p = some c) : p ∉ targets c.slots := by
  obtain ⟨rank, hr⟩ := a
  intro hm
  have := hr p c hp p hm
  omega

theorem dup_other {h : Heap} {q p : Addr} {h' : Heap} (hne : q ≠ p)
    (hd : dup h q = some h') : h'.cells p = h.cells p := by
  cases hq : h.cells q with
  | none => simp [dup, hq] at hd
  | some c =>
    obtain ⟨k, ss⟩ := c
    cases k with
    | counted n =>
      cases n with
      | zero => simp [dup, hq] at hd
      | succ n =>
        simp [dup, hq] at hd
        subst hd
        simp [Heap.put, Ne.symm hne]
    | static =>
      simp [dup, hq] at hd
      subst hd
      rfl
    | frame s =>
      simp [dup, hq] at hd
      subst hd
      rfl

theorem mem_targets_cons {s : Slot} {ss : List Slot} {p : Addr}
    (hm : p ∈ targets ss) : p ∈ targets (s :: ss) := by
  rcases List.mem_filterMap.mp hm with ⟨t, ht, hts⟩
  exact List.mem_filterMap.mpr ⟨t, List.mem_cons_of_mem _ ht, hts⟩

theorem dupSlots_other {h h' : Heap} {p : Addr} : ∀ (ss : List Slot),
    p ∉ targets ss → dupSlots h ss = some h' → h'.cells p = h.cells p
  | [], _, hd => by cases hd; rfl
  | .word :: ss, _, hd => by simp [dupSlots] at hd
  | .hole :: ss, _, hd => by simp [dupSlots] at hd
  | .junk :: ss, _, hd => by simp [dupSlots] at hd
  | .ref q :: ss, hp, hd => by
      have hqp : q ≠ p := by
        intro e
        subst e
        exact hp (List.mem_filterMap.mpr ⟨Slot.ref q, List.mem_cons_self .., rfl⟩)
      have hp' : p ∉ targets ss := fun hm => hp (mem_targets_cons hm)
      simp only [dupSlots] at hd
      cases hdq : dup h q with
      | none => simp [hdq] at hd
      | some h1 =>
        simp only [hdq, Option.bind_eq_bind, Option.bind_some] at hd
        rw [dupSlots_other ss hp' hd, dup_other hqp hdq]

theorem releaseShared_counted {h h' : Heap} {p : Addr} {m : Nat} {ss : List Slot}
    (hc : h.cells p = some ⟨.counted (m + 2), ss⟩)
    (hr : releaseShared h p = some h') : h'.cells p = some ⟨.counted (m + 1), ss⟩ := by
  have hrel : release h p = some (h.put p (some ⟨.counted (m + 1), ss⟩), false) := by
    simp [release, hc]
  unfold releaseShared at hr
  simp only [hrel, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ite_false,
    Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hr
  cases hr
  simp [Heap.put]

theorem reuse_unique_token {h h1 : Heap} {p : Addr} {mask : Nat} {ss : List Slot} {t : Option Addr}
    (hc : h.cells p = some ⟨.counted 1, ss⟩)
    (hr : reuse h p mask = some (h1, t)) : t = some p := by
  cases hrec : reclaim h p ss mask with
  | none => simp [reuse, hc, hrec] at hr
  | some h0 =>
    simp only [reuse, hc, hrec, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hr
    exact hr.2.symm

theorem dropMoved_unique_cell_none {h h' : Heap} {p : Addr} {mask : Nat} {ss : List Slot}
    (hc : h.cells p = some ⟨.counted 1, ss⟩)
    (hdm : dropMoved h p mask = some h') : h'.cells p = none := by
  cases hr : reuse h p mask with
  | none => simp [dropMoved, hr] at hdm
  | some ht =>
    obtain ⟨h1, t⟩ := ht
    have ht' : t = some p := reuse_unique_token hc hr
    simp only [dropMoved, hr, ht', Option.isSome_some, ite_true, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, Option.some.injEq] at hdm
    subst hdm
    simp [Heap.put]

theorem dropMoved_shared_cell {h h' : Heap} {p : Addr} {mask : Nat} {m : Nat} {ss : List Slot}
    (hc : h.cells p = some ⟨.counted (m + 2), ss⟩)
    (hnot : p ∉ targets (split mask ss).1)
    (hdm : dropMoved h p mask = some h') :
    h'.cells p = some ⟨.counted (m + 1), ss⟩ := by
  unfold dropMoved reuse at hdm
  simp only [hc] at hdm
  cases hd : dupSlots h (split mask ss).1 with
  | none => simp [hd] at hdm
  | some h1 =>
    simp only [hd, Option.bind_eq_bind, Option.bind_some] at hdm
    cases hrel : releaseShared h1 p with
    | none => simp [hrel] at hdm
    | some h2 =>
      simp only [hrel, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at hdm
      have hp1 : h1.cells p = h.cells p := dupSlots_other (split mask ss).1 hnot hd
      have hp2 : h2.cells p = some ⟨.counted (m + 1), ss⟩ :=
        releaseShared_counted (hp1.trans hc) hrel
      subst hdm
      exact hp2

theorem dropMoved_unique_reclaim {h h' : Heap} {p : Addr} {mask : Nat} {ss : List Slot}
    (hc : h.cells p = some ⟨.counted 1, ss⟩)
    (hdm : dropMoved h p mask = some h') :
    ∃ h0, reclaim h p ss mask = some h0 ∧ h' = h0.put p none := by
  cases hrec : reclaim h p ss mask with
  | none => simp [dropMoved, reuse, hc, hrec] at hdm
  | some h0 =>
    simp only [dropMoved, reuse, hc, hrec, Option.bind_eq_bind, Option.bind_some,
      Option.isSome_some, ite_true, Option.pure_def, Option.some.injEq] at hdm
    exact ⟨h0, rfl, hdm.symm⟩

theorem dropMoved_shared_path {h h' : Heap} {p : Addr} {mask : Nat} {m : Nat} {ss : List Slot}
    (hc : h.cells p = some ⟨.counted (m + 2), ss⟩)
    (hdm : dropMoved h p mask = some h') :
    ∃ h1 h2, dupSlots h (split mask ss).1 = some h1 ∧
      releaseShared h1 p = some h2 ∧ h' = h2 := by
  unfold dropMoved reuse at hdm
  simp only [hc] at hdm
  cases hd : dupSlots h (split mask ss).1 with
  | none => simp [hd] at hdm
  | some h1 =>
    simp only [hd, Option.bind_eq_bind, Option.bind_some] at hdm
    cases hrel : releaseShared h1 p with
    | none => simp [hrel] at hdm
    | some h2 =>
      simp only [hrel, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at hdm
      exact ⟨h1, h2, rfl, hrel, hdm.symm⟩

theorem no_leak_of_ok_empty_roots {st : State} (g : Ok st) (hr : st.roots = []) :
    ∀ p n ss, st.heap.cells p ≠ some ⟨.counted n, ss⟩ :=
  no_leak g.valid g.acyclic (by intro p hp; simp [hr] at hp)

theorem releaseShared_other {h h' : Heap} {p q : Addr} (hne : q ≠ p)
    (hr : releaseShared h p = some h') : h'.cells q = h.cells q := by
  unfold releaseShared at hr
  cases hrel : release h p with
  | none => simp [hrel] at hr
  | some x =>
    obtain ⟨h0, dead⟩ := x
    simp only [hrel, Option.bind_eq_bind, Option.bind_some] at hr
    split at hr
    · cases hr
    · cases hr
      cases hcp : h.cells p with
      | none => simp [release, hcp] at hrel
      | some c =>
        obtain ⟨k, ss⟩ := c
        cases k with
        | counted n =>
          cases n with
          | zero => simp [release, hcp] at hrel
          | succ n =>
            simp only [release, hcp, Option.some.injEq, Prod.mk.injEq] at hrel
            obtain ⟨rfl, _⟩ := hrel
            simp [Heap.put, hne]
        | static =>
          simp only [release, hcp, Option.some.injEq, Prod.mk.injEq] at hrel
          obtain ⟨rfl, _⟩ := hrel
          rfl
        | frame s =>
          simp only [release, hcp, Option.some.injEq, Prod.mk.injEq] at hrel
          obtain ⟨rfl, _⟩ := hrel
          rfl

/-- **Resuming a uniquely held continuation cell.**  `rc == 1`: the cell is taken
    apart with `dropMoved` over all reference slots, every moved reference (including
    `inner_k`) becomes owned with zero `dup`s, the cell is freed, exact counts and
    acyclicity are preserved, and when the chain finishes no counted cell leaks. -/
theorem resume_unique_ok {st : State} (g : Ok st) {p : Addr} (hp : p ∈ st.roots)
    (inner : Option Addr) (live : List Addr)
    (hc : st.heap.cells p = some ⟨.counted 1, contSlots inner live⟩) :
    ∃ st', step st (.dropMoved p (refMask (contSlots inner live))) = some st' ∧
      Ok st' ∧
      st'.roots =
        (targets (split (refMask (contSlots inner live)) (contSlots inner live)).1) ++
          st.roots.erase p ∧
      st'.heap.cells p = none ∧
      (∀ q ∈ optList inner ++ live, ∃ c, st'.heap.cells q = some c) ∧
      (∃ htok,
        reclaim st.heap p (contSlots inner live) (refMask (contSlots inner live)) = some htok) ∧
      (st'.roots = [] → ∀ q n ss, st'.heap.cells q ≠ some ⟨.counted n, ss⟩) := by
  have moved : Moved (contSlots inner live) (refMask (contSlots inner live)) :=
    contSlots_moved inner live
  have v0 : Valid st.heap (p :: st.roots.erase p) := erase_valid g.valid hp
  obtain ⟨h', hdm, thins, v'⟩ :=
    dropMoved_ok (rs := st.roots.erase p) (kept := []) v0 g.written (by simp) hc moved
  let st' : State :=
    ⟨h', targets (split (refMask (contSlots inner live)) (contSlots inner live)).1 ++
      st.roots.erase p, st.dests⟩
  have hgood : Ok st' := ⟨v', thins.written g.written, thins.acyclic g.acyclic⟩
  have hstep : step st (.dropMoved p (refMask (contSlots inner live))) = some st' := by
    simp only [step, hdm, slotsOf, hc, Option.map_some, Option.getD_some,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rfl
  refine ⟨st', hstep, hgood, rfl, dropMoved_unique_cell_none hc hdm, ?_, ?_, ?_⟩
  · intro q hq
    apply v'.live q
    have hq' : q ∈ targets (split (refMask (contSlots inner live))
        (contSlots inner live)).1 := by
      rw [contSlots_split_targets]
      exact hq
    exact List.mem_append_left _ hq'
  · obtain ⟨h0, hrec, _⟩ := dropMoved_unique_reclaim hc hdm
    exact ⟨h0, hrec⟩
  · intro hr
    exact no_leak_of_ok_empty_roots hgood hr

theorem count_after_dup {h h1 : Heap} {rs rs1 : List Addr} {q : Addr} {n : Nat} {sl : List Slot}
    {dupTargets : List Addr} (v : Valid h rs) (v1 : Valid h1 rs1)
    (same : SameShape h h1)
    (roots : ∀ r, rs1.count r = dupTargets.count r + rs.count r)
    (hq : h.cells q = some ⟨.counted n, sl⟩) :
    ∃ c1 : Cell, h1.cells q = some c1 ∧ c1.count = .counted (n + dupTargets.count q) := by
  obtain ⟨c1, hc1, hslots, hkind⟩ := same.get hq
  cases c1 with
  | mk k1 ss1 =>
    cases k1 with
    | counted m =>
      refine ⟨⟨.counted m, ss1⟩, hc1, ?_⟩
      have vc := v.counts q n sl hq
      have vc1 := v1.counts q m ss1 hc1
      have edgesEq := same.edges (q := q)
      have rootsEq := roots q
      simp only [references] at vc vc1
      rw [edgesEq, rootsEq] at vc1
      have hm : m = n + List.count q dupTargets := by omega
      change Count.counted m = Count.counted (n + List.count q dupTargets)
      rw [hm]
    | static => simp [Count.kind] at hkind
    | frame s => simp [Count.kind] at hkind

/-- **Resuming a shared continuation cell.**  `rc > 1`: `dropMoved` duplicates every
    moved reference (including `inner_k`), decrements the head cell's count by one, and
    leaves the cell live and valid for the remaining shots; the next final shot is then
    the unique case. -/
theorem resume_shared_ok {st : State} (g : Ok st) {p : Addr} (hp : p ∈ st.roots)
    (inner : Option Addr) (live : List Addr) (m : Nat)
    (hc : st.heap.cells p = some ⟨.counted (m + 2), contSlots inner live⟩) :
    ∃ st', step st (.dropMoved p (refMask (contSlots inner live))) = some st' ∧
      Ok st' ∧
      st'.roots = (optList inner ++ live) ++ st.roots.erase p ∧
      st'.heap.cells p = some ⟨.counted (m + 1), contSlots inner live⟩ ∧
      (∀ q ∈ optList inner ++ live, ∃ c, st'.heap.cells q = some c) ∧
      (∃ h1,
        dupSlots st.heap
          (split (refMask (contSlots inner live)) (contSlots inner live)).1 = some h1) ∧
      (∀ q ∈ optList inner ++ live, ∀ n sl,
        st.heap.cells q = some ⟨.counted n, sl⟩ →
          ∃ sl', st'.heap.cells q =
            some ⟨.counted (n + (optList inner ++ live).count q), sl'⟩) := by
  let mask := refMask (contSlots inner live)
  have moved : Moved (contSlots inner live) mask := contSlots_moved inner live
  have hnot_ss : p ∉ targets (contSlots inner live) := acyclic_not_target g.acyclic hc
  have hnot : p ∉ targets (split mask (contSlots inner live)).1 :=
    fun hm => hnot_ss (split_targets_subset mask (contSlots inner live) hm)
  have v0 : Valid st.heap (p :: st.roots.erase p) := erase_valid g.valid hp
  obtain ⟨h', hdm, thins, v'⟩ :=
    dropMoved_ok (rs := st.roots.erase p) (kept := []) v0 g.written (by simp) hc moved
  let st' : State :=
    ⟨h', targets (split mask (contSlots inner live)).1 ++ st.roots.erase p, st.dests⟩
  have hgood : Ok st' := ⟨v', thins.written g.written, thins.acyclic g.acyclic⟩
  have hstep : step st (.dropMoved p mask) = some st' := by
    simp only [step, hdm, slotsOf, hc, Option.map_some, Option.getD_some,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rfl
  have hproots : st'.roots = (optList inner ++ live) ++ st.roots.erase p := by
    simp only [st', mask, contSlots_split_targets]
  have hpshared : h'.cells p = some ⟨.counted (m + 1), contSlots inner live⟩ :=
    dropMoved_shared_cell (mask := mask) hc hnot hdm
  obtain ⟨h10, h20, hdup, hrel, h2eq⟩ := dropMoved_shared_path (mask := mask) hc hdm
  rw [← h2eq] at hrel
  have hlive : ∀ s ∈ (split mask (contSlots inner live)).1,
      ∃ q c, s = .ref q ∧ st.heap.cells q = some c := by
    intro s hs
    obtain ⟨q, rfl⟩ := moved s hs
    have qmem : q ∈ targets (split mask (contSlots inner live)).1 :=
      List.mem_filterMap.mpr ⟨Slot.ref q, hs, rfl⟩
    have qss : q ∈ targets (contSlots inner live) :=
      split_targets_subset mask (contSlots inner live) qmem
    obtain ⟨d, hd, _⟩ := g.valid.points p _ hc q qss
    exact ⟨q, d, rfl, hd⟩
  obtain ⟨h1x, hdx, v1x, samex⟩ :=
    dupSlots_ok (rs := p :: st.roots.erase p) (split mask (contSlots inner live)).1 v0 hlive
  rw [hdup] at hdx
  cases hdx
  refine ⟨st', hstep, hgood, hproots, hpshared, ?_, ⟨h10, hdup⟩, ?_⟩
  · intro q hq
    apply v'.live q
    have hq' : q ∈ targets (split mask (contSlots inner live)).1 := by
      rw [contSlots_split_targets]
      exact hq
    exact List.mem_append_left _ hq'
  · intro q hq n sl hqc
    have hqmem : q ∈ targets (split mask (contSlots inner live)).1 := by
      rw [contSlots_split_targets]
      exact hq
    have hqp : q ≠ p := by
      intro e; subst e; exact hnot hqmem
    have rootsRel : ∀ r,
        (targets (split mask (contSlots inner live)).1 ++ (p :: st.roots.erase p)).count r =
          (targets (split mask (contSlots inner live)).1).count r +
            (p :: st.roots.erase p).count r :=
      fun r => List.count_append
    obtain ⟨c1, hc1, hcnt⟩ :=
      count_after_dup (dupTargets := targets (split mask (contSlots inner live)).1)
        v0 v1x samex rootsRel hqc
    cases c1 with
    | mk k1 ss1 =>
      have hk : k1 = .counted (n + (targets (split mask (contSlots inner live)).1).count q) := by
        simpa using hcnt
      have hq2 : h'.cells q = some ⟨.counted (n + (optList inner ++ live).count q), ss1⟩ := by
        rw [releaseShared_other hqp hrel]
        rw [hk] at hc1
        have hcountEq : (targets (split mask (contSlots inner live)).1).count q =
            (optList inner ++ live).count q := by
          rw [contSlots_split_targets]
        rw [hcountEq] at hc1
        exact hc1
      exact ⟨ss1, by rw [hq2]⟩

theorem drop_unique_cell_none {h h' : Heap} {p : Addr} {ss : List Slot} {rs : List Addr}
    (v : Valid h (p :: rs)) (j : JunkHeld h []) (hc : h.cells p = some ⟨.counted 1, ss⟩)
    (hd : drop h p = some h') : h'.cells p = none := by
  obtain ⟨h0, hd0, v0, _, s0⟩ := drop_ok (kept := []) (rs := rs) v j (by simp)
  rw [hd0] at hd
  cases hd
  cases hc' : h'.cells p with
  | none => rfl
  | some c' =>
    exfalso
    obtain ⟨c, hc_old, _, hkind⟩ := s0.cells p c' hc'
    rw [hc] at hc_old
    cases hc_old
    have cnt1 := v.counts p 1 ss hc
    simp only [references, List.count_cons_self] at cnt1
    have excl := (exclusive_iff v hc).mp rfl
    have hroots : rs.count p = 0 := List.count_eq_zero.mpr excl.1
    have edges0 : edges h p = 0 := by omega
    have le := s0.edges (q := p)
    have edges'0 : edges h' p = 0 := by omega
    cases c' with
    | mk k' ss' =>
      cases k' with
      | counted n =>
        have vcnt := v0.counts p n ss' hc'
        simp only [references] at vcnt
        have hn : n = 0 := by omega
        subst hn
        exact v0.positive p ss' hc'
      | static => simp [Count.kind] at hkind
      | frame s => simp [Count.kind] at hkind

/-- **Dropping an unresumed continuation.**  A 0-shot handler or an early abort drops
    its continuation cell: `Ok` is preserved, the cell is freed, unshared frames in the
    chain are released by the recursive drop, shared outer cells are left live with their
    count decremented by the `release` of their incoming reference, and the heap has no
    counted leak once the program owns nothing. -/
theorem drop_unresumed_ok {st : State} (g : Ok st) {p : Addr} (hp : p ∈ st.roots)
    (inner : Option Addr) (live : List Addr)
    (hc : st.heap.cells p = some ⟨.counted 1, contSlots inner live⟩) :
    ∃ st', step st (.drop p) = some st' ∧ Ok st' ∧
      st'.roots = st.roots.erase p ∧
      st'.heap.cells p = none ∧
      (st'.roots = [] → ∀ q n ss, st'.heap.cells q ≠ some ⟨.counted n, ss⟩) := by
  have v0 : Valid st.heap (p :: st.roots.erase p) := erase_valid g.valid hp
  obtain ⟨h', hdrop, v', j', shrinks⟩ :=
    drop_ok (rs := st.roots.erase p) (kept := []) v0 g.written (by simp)
  let st' : State := ⟨h', st.roots.erase p, st.dests⟩
  have hgood : Ok st' := ⟨v', j', shrinks.thins.acyclic g.acyclic⟩
  have hstep : step st (.drop p) = some st' := by
    simp only [step, hdrop, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rfl
  refine ⟨st', hstep, hgood, rfl, drop_unique_cell_none v0 g.written hc hdrop, ?_⟩
  intro hr
  exact no_leak_of_ok_empty_roots hgood hr

/-! ## Concrete multi-shot reuse scenarios -/

/-- A variable `x` at address 0 held twice (one reference in the current shot, one in
    the captured continuation for another shot): `rc == 2`. -/
def twoShotState : State :=
  ⟨alloc .empty (.counted 2) [.word], [0, 0], []⟩

theorem twoShotState_ok : Ok twoShotState := by
  have hcell : twoShotState.heap.cells 0 = some ⟨.counted 2, [.word]⟩ := by
    simp [twoShotState, alloc, Heap.empty]
  have hnone : ∀ q, q ≠ 0 → twoShotState.heap.cells q = none := by
    intro q hq
    simp [twoShotState, alloc, Heap.empty, hq]
  refine ⟨⟨⟨?fresh, ?counts, ?live, ?points⟩, ?positive⟩, ?junk, ?acyclic⟩
  · intro p c hp
    by_cases e : p = 0
    · subst e; simp [twoShotState, alloc, Heap.empty] at hp ⊢
    · simp [hnone p e] at hp
  · intro p n ss hp
    by_cases e : p = 0
    · subst e
      rw [hcell] at hp
      cases hp
      simp [twoShotState, references, edges, out, sumTo, targets, alloc, Heap.empty]
      decide
    · simp [hnone p e] at hp
  · intro p hp
    simp only [twoShotState, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨_, hcell⟩
  · intro p c hp q hq
    by_cases e : p = 0
    · subst e
      rw [hcell] at hp
      cases hp
      simp [targets, Slot.target] at hq
    · simp [hnone p e] at hp
  · intro p ss hp
    by_cases e : p = 0
    · subst e; rw [hcell] at hp; cases hp
    · simp [hnone p e] at hp
  · intro p c hp hm
    by_cases e : p = 0
    · subst e; rw [hcell] at hp; cases hp; simp at hm
    · simp [hnone p e] at hp
  · refine ⟨fun _ => 0, ?_⟩
    intro p c hp q hq
    by_cases e : p = 0
    · subst e; rw [hcell] at hp; cases hp; simp [targets, Slot.target] at hq
    · simp [hnone p e] at hp

/-- After shot 1 of guarded reuse: `x` has count 1 and one owner. -/
def shot1State : State :=
  ⟨alloc .empty (.counted 1) [.word], [0], []⟩

theorem legal_twoShot_reuse : legal twoShotState (.reuse 0 0) = true := by decide

theorem legal_twoShot_reuseExcl : legal twoShotState (.reuseExcl 0 0) = false := by decide

theorem step_twoShot_reuse : step twoShotState (.reuse 0 0) = some shot1State := by
  simp [step, reuse, twoShotState, shot1State, alloc, Heap.empty, split, dupSlots,
    releaseShared, release, Heap.put, slotsOf, targets]
  funext q
  by_cases h : q = 0 <;> simp [h, Heap.put]

theorem shot1State_ok : Ok shot1State := by
  obtain ⟨st1, hs1, hg1, _⟩ := step_ok twoShotState_ok _ legal_twoShot_reuse
  rw [step_twoShot_reuse] at hs1
  cases hs1
  exact hg1

theorem shot1State_cell : shot1State.heap.cells 0 = some ⟨.counted 1, [.word]⟩ := by
  simp [shot1State, alloc, Heap.empty]

/-- **Exclusive reuse is unsound across a yield.**  The live-across-yield variable `x`
    has `rc == 2` (one shot plus the captured continuation).  Unconditional exclusive
    reuse is rejected (`legal` is false, the runtime returns `none`), as required: the
    backend must downgrade live-across-yield variables from `exclusive` to `own`. -/
theorem excl_reuse_unsound :
    Ok twoShotState ∧
    twoShotState.heap.cells 0 = some ⟨.counted 2, [.word]⟩ ∧
    unique twoShotState.heap 0 = false ∧
    legal twoShotState (.reuseExcl 0 0) = false ∧
    reuseExcl twoShotState.heap 0 0 = none ∧
    exec twoShotState [.reuseExcl 0 0] = none := by
  refine ⟨twoShotState_ok, ?_, ?_, legal_twoShot_reuseExcl, ?_, ?_⟩
  · simp [twoShotState, alloc, Heap.empty]
  · simp [unique, twoShotState, alloc, Heap.empty]
  · simp [reuseExcl, twoShotState, alloc, Heap.empty]
  · simp [exec, legal_twoShot_reuseExcl]

theorem legal_shot1_reuse : legal shot1State (.reuse 0 0) = true := by decide

theorem legal_shot1_reuseExcl : legal shot1State (.reuseExcl 0 0) = true := by decide

theorem step_shot1_reuse : step shot1State (.reuse 0 0) = some shot1State := by
  simp [step, reuse, shot1State, alloc, Heap.empty, split, reclaim, dropSlots, emptied,
    Heap.put, slotsOf, targets]
  funext q
  by_cases h : q = 0 <;> simp [h, Heap.put]

theorem legal_shot1_allocAt : legal shot1State (.allocAt 0 [.word]) = true := by decide

theorem step_shot1_allocAt : step shot1State (.allocAt 0 [.word]) = some shot1State := by
  simp [step, allocAt, emptied, shot1State, alloc, Heap.empty, Heap.put, without, targets, Slot.target]
  constructor
  · funext q
    by_cases h : q = 0 <;> simp [h, Heap.put]
  · decide

theorem legal_shot1_drop : legal shot1State (.drop 0) = true := by decide

theorem step_shot1_drop :
    step shot1State (.drop 0) =
      some ⟨⟨1, fun _ => none⟩, [], []⟩ := by
  simp [step, drop, release, shot1State, alloc, Heap.empty, sweep, releaseSlots, Heap.put]
  congr 1
  funext q
  by_cases h : q = 0 <;> simp [h, Heap.put]

/-- **Guarded reuse is safe on both shots.**  On shot 1 `rc > 1`: `reuse` copies
    (decrements without a token), leaving `x` at `rc == 1`; on shot 2 `rc == 1`: `reuse`
    returns the token and `allocAt` reuses the cell in place.  `Ok` holds after both
    shots, and dropping the result leaves no counted cell. -/
theorem guarded_reuse_ok :
    (∃ st1, step twoShotState (.reuse 0 0) = some st1 ∧ Ok st1 ∧
      st1.heap.cells 0 = some ⟨.counted 1, [.word]⟩ ∧
      ∃ st2, step st1 (.reuse 0 0) = some st2 ∧ Ok st2 ∧
        st2.heap.cells 0 = some ⟨.counted 1, [.word]⟩ ∧
        ∃ st3, step st2 (.allocAt 0 [.word]) = some st3 ∧ Ok st3 ∧
          st3.heap.cells 0 = some ⟨.counted 1, [.word]⟩ ∧
          ∃ st4, step st3 (.drop 0) = some st4 ∧ Ok st4 ∧ st4.roots = [] ∧
            ∀ q n ss, st4.heap.cells q ≠ some ⟨.counted n, ss⟩) := by
  obtain ⟨st2, hs2, hg2, _⟩ := step_ok shot1State_ok _ legal_shot1_reuse
  have hs2' : st2 = shot1State := by
    rw [step_shot1_reuse] at hs2
    exact Option.some.inj hs2.symm
  subst hs2'
  obtain ⟨st3, hs3, hg3, _⟩ := step_ok shot1State_ok _ legal_shot1_allocAt
  have hs3' : st3 = shot1State := by
    rw [step_shot1_allocAt] at hs3
    exact Option.some.inj hs3.symm
  subst hs3'
  obtain ⟨st4, hs4, hg4, _⟩ := step_ok shot1State_ok _ legal_shot1_drop
  have hs4' : step shot1State (.drop 0) =
      some ⟨⟨1, fun _ => none⟩, [], []⟩ := step_shot1_drop
  rw [hs4'] at hs4
  have hst4 : st4 = ⟨⟨1, fun _ => none⟩, [], []⟩ := Option.some.inj hs4.symm
  subst hst4
  have hno : ∀ q n ss, (⟨⟨1, fun _ => none⟩, [], []⟩ : State).heap.cells q ≠
      some ⟨.counted n, ss⟩ := by
    intro q n ss hq
    simp [Heap.empty] at hq
  refine ⟨shot1State, step_twoShot_reuse, shot1State_ok, shot1State_cell,
    shot1State, step_shot1_reuse, shot1State_ok, shot1State_cell,
    shot1State, step_shot1_allocAt, shot1State_ok, shot1State_cell,
    ⟨⟨1, fun _ => none⟩, [], []⟩, hs4', hg4, rfl, hno⟩

/-- Two continuation frames: inner `1` (unique) whose `inner_k` slot points to outer
    `0` (shared, count 2: one from the inner frame and one live owner). -/
def chainState : State :=
  ⟨alloc (alloc .empty (.counted 2) [.word]) (.counted 1) [.ref 0], [1, 0], []⟩

/-- After dropping the unique inner frame, the shared outer cell survives with count 1. -/
def outerLiveState : State :=
  ⟨⟨2, fun q => if q = 0 then some ⟨.counted 1, [.word]⟩ else none⟩, [0], []⟩

def finalEmptyState : State :=
  ⟨⟨2, fun _ => none⟩, [], []⟩

theorem legal_empty_alloc : legal .empty (.alloc [.word]) = true := by decide
theorem legal_shot1_dup : legal shot1State (.dup 0) = true := by decide
theorem legal_twoShot_alloc : legal twoShotState (.alloc [.ref 0]) = true := by decide
theorem legal_chain_drop : legal chainState (.drop 1) = true := by decide

theorem step_empty_alloc : step .empty (.alloc [.word]) = some shot1State := by
  simp [step, shot1State, State.empty, alloc, Heap.empty]
  constructor
  · funext q
    by_cases h : q = 0 <;> simp [h]
  · decide

theorem step_shot1_dup : step shot1State (.dup 0) = some twoShotState := by
  simp [step, dup, shot1State, twoShotState, alloc, Heap.empty, Heap.put, without, targets]
  funext q
  by_cases h : q = 0 <;> simp [h, Heap.put]

theorem step_twoShot_alloc : step twoShotState (.alloc [.ref 0]) = some chainState := by
  simp [step, twoShotState, chainState, alloc, Heap.empty, without, targets, Slot.target]

theorem chainState_cell1 :
    chainState.heap.cells 1 = some ⟨.counted 1, contSlots (some 0) []⟩ := by
  simp [chainState, contSlots, innerSlot, alloc, Heap.empty]

theorem chainState_cell0 :
    chainState.heap.cells 0 = some ⟨.counted 2, [.word]⟩ := by
  simp [chainState, alloc, Heap.empty]

theorem chainState_ok : Ok chainState := by
  obtain ⟨st1, hs1, hg1, _⟩ := step_ok twoShotState_ok _ legal_twoShot_alloc
  rw [step_twoShot_alloc] at hs1
  cases hs1
  exact hg1

theorem legal_chainState_reuse : legal chainState (.reuse 0 0) = true := by decide

theorem step_chain_drop :
    step chainState (.drop 1) = some outerLiveState := by
  simp [step, drop, release, releaseSlots, sweep, chainState, outerLiveState, alloc, Heap.empty,
    Heap.put, contSlots, targets]
  funext q
  by_cases h0 : q = 0
  · simp [h0, Heap.put, alloc]
  · by_cases h1 : q = 1 <;> simp [h0, h1, Heap.put, alloc]

theorem legal_outer_drop : legal outerLiveState (.drop 0) = true := by decide

theorem step_outer_drop :
    step outerLiveState (.drop 0) = some finalEmptyState := by
  simp [step, drop, release, releaseSlots, sweep, outerLiveState, finalEmptyState, Heap.put]
  congr 1
  funext q
  by_cases h : q = 0 <;> simp [h, Heap.put]

/-- The concrete chain drop: the unique inner frame is freed, the shared outer frame
    stays alive with its count decremented from 2 to 1, and the final drop leaks no
    counted cell (`exec_no_leak`). -/
theorem drop_unresumed_chain :
    Ok chainState ∧
    chainState.heap.cells 1 = some ⟨.counted 1, contSlots (some 0) []⟩ ∧
    chainState.heap.cells 0 = some ⟨.counted 2, [.word]⟩ ∧
    (∃ st1, step chainState (.drop 1) = some st1 ∧ Ok st1 ∧
      st1 = outerLiveState ∧ st1.heap.cells 1 = none ∧
      st1.heap.cells 0 = some ⟨.counted 1, [.word]⟩) ∧
    (∃ stf, exec .empty
        [.alloc [.word], .dup 0, .alloc [.ref 0], .drop 1, .drop 0] = some stf ∧
      stf.roots = [] ∧ ∀ q n ss, stf.heap.cells q ≠ some ⟨.counted n, ss⟩) := by
  have hdrop_ok : Ok outerLiveState := by
    obtain ⟨st1, hs1, hg1, _⟩ := step_ok chainState_ok _ legal_chain_drop
    rw [step_chain_drop] at hs1
    cases hs1
    exact hg1
  have hfinal : Ok finalEmptyState := by
    obtain ⟨stf, hsf, hgf, _⟩ := step_ok hdrop_ok _ legal_outer_drop
    rw [step_outer_drop] at hsf
    cases hsf
    exact hgf
  -- Chain the concrete program from the empty heap, so `exec_no_leak` applies.
  have hExec : exec .empty
      [.alloc [.word], .dup 0, .alloc [.ref 0], .drop 1, .drop 0] =
      some finalEmptyState := by
    simp only [exec, legal_empty_alloc, ite_true, step_empty_alloc,
      Option.bind_eq_bind, Option.bind_some]
    simp only [exec, legal_shot1_dup, ite_true, step_shot1_dup,
      Option.bind_eq_bind, Option.bind_some]
    simp only [exec, legal_twoShot_alloc, ite_true, step_twoShot_alloc,
      Option.bind_eq_bind, Option.bind_some]
    simp only [exec, legal_chain_drop, ite_true, step_chain_drop,
      Option.bind_eq_bind, Option.bind_some]
    simp only [exec, legal_outer_drop, ite_true, step_outer_drop,
      Option.bind_eq_bind, Option.bind_some]
  refine ⟨chainState_ok, chainState_cell1, chainState_cell0, ?_, ?_⟩
  · refine ⟨outerLiveState, step_chain_drop, hdrop_ok, rfl, ?_, ?_⟩
    · simp [outerLiveState]
    · simp [outerLiveState]
  · refine ⟨finalEmptyState, hExec, rfl, ?_⟩
    exact exec_no_leak hExec rfl

/-! ## Frame cells live across a reset -/

/-- A frame cell of scope 1 (outer scope active in `dests = [[]]`). -/
def frameState : State :=
  ⟨alloc .empty (.frame 1) [.word], [0], [[]]⟩

theorem frameState_cell : frameState.heap.cells 0 = some ⟨.frame 1, [.word]⟩ := by
  simp [frameState, alloc, Heap.empty]

theorem legal_frameState_leave : legal frameState .leave = false := by decide

theorem frameState_ok : Ok frameState := by
  have hcell : frameState.heap.cells 0 = some ⟨.frame 1, [.word]⟩ := frameState_cell
  have hnone : ∀ q, q ≠ 0 → frameState.heap.cells q = none := by
    intro q hq; simp [frameState, alloc, Heap.empty, hq]
  refine ⟨⟨⟨?fresh, ?counts, ?live, ?points⟩, ?positive⟩, ?junk, ?acyclic⟩
  · intro p c hp
    by_cases e : p = 0
    · subst e; simp [frameState, alloc, Heap.empty] at hp ⊢
    · simp [hnone p e] at hp
  · intro p n ss hp
    by_cases e : p = 0
    · subst e; rw [hcell] at hp; cases hp
    · simp [hnone p e] at hp
  · intro p hp
    simp only [frameState, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨_, hcell⟩
  · intro p c hp q hq
    by_cases e : p = 0
    · subst e; rw [hcell] at hp; cases hp; simp [targets, Slot.target] at hq
    · simp [hnone p e] at hp
  · intro p ss hp
    by_cases e : p = 0
    · subst e; rw [hcell] at hp; cases hp
    · simp [hnone p e] at hp
  · intro p c hp hm
    by_cases e : p = 0
    · subst e; rw [hcell] at hp; cases hp; simp at hm
    · simp [hnone p e] at hp
  · refine ⟨fun _ => 0, ?_⟩
    intro p c hp q hq
    by_cases e : p = 0
    · subst e; rw [hcell] at hp; cases hp; simp [targets, Slot.target] at hq
    · simp [hnone p e] at hp

def Dangling (h : Heap) (roots : List Addr) : Prop :=
  (∃ q ∈ roots, h.cells q = none) ∨
    ∃ p c, h.cells p = some c ∧ ∃ q ∈ targets c.slots, h.cells q = none

/-- The promoted cell: same shape but `Heap` (counted) instead of `Frame (1)`. -/
def promotedState : State :=
  ⟨alloc .empty (.counted 1) [.word], [0], [[]]⟩

theorem promotedState_ok : Ok promotedState := by
  obtain ⟨v, w, a⟩ := shot1State_ok
  exact ⟨v, w, a⟩

theorem legal_promoted_leave : legal promotedState .leave = true := by decide

theorem reset_promoted_eq : reset promotedState.heap 1 = promotedState.heap := by
  simp only [reset]
  congr 1
  funext q
  by_cases h : q = 0 <;> simp [promotedState, alloc, Heap.empty, inScope, h]

theorem step_promoted_leave : step promotedState .leave = some shot1State := by
  simp only [step, State.scope, promotedState]
  change some ({ heap := reset promotedState.heap 1, roots := [0], dests := [] } : State) =
    some shot1State
  rw [reset_promoted_eq]
  rfl

/-- **Storing a `Frame` cell live across a reset dangles.**  The frame cell is live
    across the yield in scope 1; leaving that scope is rejected (`legal` is false), and
    forcing `reset` removes the cell while the root still points to it (a dangling
    reference and no `Valid`).  Promoting the live-across-yield cell to `Heap` makes the
    scope reset legal and preserves `Ok`. -/
theorem frame_across_yield_unsound :
    Ok frameState ∧
    frameState.heap.cells 0 = some ⟨.frame 1, [.word]⟩ ∧
    legal frameState .leave = false ∧
    Dangling (reset frameState.heap 1) frameState.roots ∧
    ¬ Valid (reset frameState.heap 1) frameState.roots ∧
    Ok promotedState ∧
    legal promotedState .leave = true ∧
    (∃ st', step promotedState .leave = some st' ∧ Ok st' ∧
      st'.heap.cells 0 = some ⟨.counted 1, [.word]⟩ ∧ st'.roots = [0]) := by
  have hdang : Dangling (reset frameState.heap 1) frameState.roots := by
    left
    refine ⟨0, by simp [frameState], ?_⟩
    simp [reset, inScope, frameState, alloc, Heap.empty]
  have hnotvalid : ¬ Valid (reset frameState.heap 1) frameState.roots := by
    intro v
    obtain ⟨c, hc⟩ := v.live 0 (by simp [frameState])
    simp [reset, inScope, frameState, alloc, Heap.empty] at hc
  refine ⟨frameState_ok, frameState_cell, legal_frameState_leave, hdang, hnotvalid,
    promotedState_ok, legal_promoted_leave, ?_⟩
  refine ⟨shot1State, step_promoted_leave, shot1State_ok, shot1State_cell, rfl⟩


/-! ## LIFO local continuation frames (`fx_kframe`) -/

/-- The slots of a local continuation frame: scalars, or references to static cells or frame
    cells of the same or an outer scope.  A counted `Heap` reference is never admitted. -/
def KFrameSlots (h : Heap) (s : Nat) : List Slot → Prop
  | [] => True
  | .word :: ss => KFrameSlots h s ss
  | .ref q :: ss =>
      (∃ d, h.cells q = some d ∧
        (d.count.kind = .static ∨ ∃ t, d.count.kind = .frame t ∧ t ≤ s)) ∧
        KFrameSlots h s ss
  | .hole :: _ => False
  | .junk :: _ => False

/-- A local continuation frame cell of scope `s` carrying only local slots. -/
def KFrameLocal (h : Heap) (s p : Addr) : Prop :=
  ∃ ss, h.cells p = some ⟨.frame s, ss⟩ ∧ KFrameSlots h s ss

theorem inScope_frame_true {s t : Nat} {ss : List Slot} (h : s ≤ t) :
    inScope s (some ⟨.frame t, ss⟩) = true := by
  simp [inScope, h]

theorem inScope_frame_false {s t : Nat} {ss : List Slot} (h : ¬ s ≤ t) :
    inScope s (some ⟨.frame t, ss⟩) = false := by
  simp [inScope, h]

theorem reset_cells_of_not_inScope {h : Heap} {s p : Addr} {c : Cell}
    (hp : h.cells p = some c) (hin : inScope s (some c) = false) :
    (reset h s).cells p = some c := by
  simp [reset, hp, hin]

theorem reset_cells_frame_lt {h : Heap} {s t p : Addr} {ss : List Slot}
    (hp : h.cells p = some ⟨.frame t, ss⟩) (ht : t < s) :
    (reset h s).cells p = some ⟨.frame t, ss⟩ :=
  reset_cells_of_not_inScope hp (inScope_frame_false (Nat.not_le.mpr ht))

theorem reset_cells_frame_ge {h : Heap} {s t p : Addr} {ss : List Slot}
    (hp : h.cells p = some ⟨.frame t, ss⟩) (ht : s ≤ t) :
    (reset h s).cells p = none := by
  have hin : inScope s (h.cells p) = true := by
    rw [hp]; exact inScope_frame_true ht
  simp [reset, hin]

theorem reset_cells_counted {h : Heap} {s p : Addr} {n : Nat} {ss : List Slot}
    (hp : h.cells p = some ⟨.counted n, ss⟩) :
    (reset h s).cells p = some ⟨.counted n, ss⟩ := by
  apply reset_cells_of_not_inScope hp
  simp [inScope]

theorem reset_cells_of_not_frame {h : Heap} {s p : Addr} {c : Cell}
    (hp : h.cells p = some c) (hk : ∀ t, c.count.kind ≠ .frame t) :
    (reset h s).cells p = some c := by
  obtain ⟨cnt, ss⟩ := c
  cases cnt with
  | counted n => exact reset_cells_counted hp
  | static =>
    apply reset_cells_of_not_inScope hp
    simp [inScope]
  | frame t => exact absurd rfl (hk t)

/-- A surviving cell after a reset may be a frame cell only of a strictly older scope. -/
theorem reset_no_frame_ge {h : Heap} {s p : Addr} {c : Cell}
    (hp : (reset h s).cells p = some c) {t : Nat} (ht : c.count = .frame t) : t < s := by
  obtain ⟨hc, hfalse⟩ := reset_get hp
  rw [hc] at hfalse
  obtain ⟨cnt, ss⟩ := c
  have hcnt : cnt = .frame t := ht
  subst hcnt
  by_cases h : t < s
  · exact h
  · have hle : s ≤ t := Nat.le_of_not_lt h
    rw [inScope_frame_true hle] at hfalse
    cases hfalse

theorem reset_cells_of_kind_static_or_frame {h : Heap} {s2 q : Addr} {d : Cell}
    (hd : h.cells q = some d)
    (hk : d.count.kind = .static ∨ ∃ t, d.count.kind = .frame t ∧ t < s2) :
    (reset h s2).cells q = some d := by
  obtain ⟨cnt, dss⟩ := d
  rcases hk with hstatic | ⟨t, hf, hlt⟩
  · have hcnt : cnt = .static := by
      cases cnt <;> simp_all [Count.kind]
    subst hcnt
    exact reset_cells_of_not_inScope hd (by simp [inScope])
  · have hcnt : cnt = .frame t := by
      cases cnt <;> simp_all [Count.kind]
    subst hcnt
    exact reset_cells_frame_lt hd hlt

theorem KFrameSlots.bind_target {h : Heap} {s : Nat} {ss : List Slot}
    (hl : KFrameSlots h s ss) {i : Nat} {q : Addr}
    (hb : (ss[i]?.bind Slot.target) = some q) :
    ∃ d, h.cells q = some d ∧
      (d.count.kind = .static ∨ ∃ t, d.count.kind = .frame t ∧ t ≤ s) := by
  induction ss generalizing i with
  | nil => simp at hb
  | cons a rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.bind_some] at hb
      cases a with
      | word => simp [Slot.target] at hb
      | hole => simp [Slot.target] at hb
      | junk => simp [Slot.target] at hb
      | ref q' =>
        simp only [Slot.target, Option.some.injEq] at hb
        subst hb
        simp only [KFrameSlots] at hl
        exact hl.1
    | succ i =>
      simp only [List.getElem?_cons_succ] at hb
      have hrest : KFrameSlots h s rest := by
        cases a <;> simp_all [KFrameSlots]
      exact ih hrest hb

theorem dup_of_kind_static_or_frame {h : Heap} {q : Addr} {d : Cell}
    (hd : h.cells q = some d)
    (hk : d.count.kind = .static ∨ ∃ t, d.count.kind = .frame t) :
    dup h q = some h := by
  obtain ⟨cnt, dss⟩ := d
  cases cnt with
  | counted n => simp [Count.kind] at hk
  | static => simp [dup, hd]
  | frame t => simp [dup, hd]

theorem dup_frame_eq {h : Heap} {p s : Addr} {ss : List Slot}
    (hp : h.cells p = some ⟨.frame s, ss⟩) : dup h p = some h := by
  simp [dup, hp]

theorem drop_frame_eq {h : Heap} {p s : Addr} {ss : List Slot}
    (hp : h.cells p = some ⟨.frame s, ss⟩) : drop h p = some h := by
  simp [drop, release, hp]

theorem alloc_cells_ne {h : Heap} {k : Count} {ss : List Slot} {p : Addr}
    (hp : p ≠ h.next) : (alloc h k ss).cells p = h.cells p := by
  simp [alloc, hp]

/-- Resetting a deeper scope leaves a local frame cell, and everything it points to, untouched. -/
theorem kframe_reset_deeper {h : Heap} {s s2 p : Addr} (hs : s < s2)
    (hk : KFrameLocal h s p) :
    (reset h s2).cells p = h.cells p ∧ KFrameLocal (reset h s2) s p := by
  obtain ⟨ss, hp, hsl⟩ := hk
  have hpkeep : (reset h s2).cells p = some ⟨.frame s, ss⟩ :=
    reset_cells_frame_lt hp hs
  have slots : ∀ ss, KFrameSlots h s ss → KFrameSlots (reset h s2) s ss := by
    intro ss
    induction ss with
    | nil => intro _; exact trivial
    | cons a rest ih =>
      intro hm
      cases a with
      | word => exact ih (by simpa [KFrameSlots] using hm)
      | hole => simp [KFrameSlots] at hm
      | junk => simp [KFrameSlots] at hm
      | ref q =>
        simp only [KFrameSlots] at hm
        obtain ⟨⟨d, hd, hkind⟩, hrest⟩ := hm
        refine ⟨?_, ih hrest⟩
        have hq : (reset h s2).cells q = some d := by
          apply reset_cells_of_kind_static_or_frame hd
          rcases hkind with hstatic | ⟨t, hf, hle⟩
          · exact .inl hstatic
          · exact .inr ⟨t, hf, Nat.lt_of_le_of_lt hle hs⟩
        exact ⟨d, hq, hkind⟩
  exact ⟨hpkeep.trans hp.symm, ss, hpkeep, slots ss hsl⟩

theorem kframe_enter_ok {st : State} {ds : List Nat} {s p : Addr}
    (g : Ok st) (hk : KFrameLocal st.heap s p) (hl : legal st (.enter ds) = true) :
    ∃ st', step st (.enter ds) = some st' ∧ Ok st' ∧
      KFrameLocal st'.heap s p ∧ st'.heap = st.heap := by
  have hstep : step st (.enter ds) = some { st with dests := ds :: st.dests } := rfl
  have hg : Ok { st with dests := ds :: st.dests } := by
    obtain ⟨st', hs', hg', _⟩ := step_ok g _ hl
    rw [hstep] at hs'
    cases hs'
    exact hg'
  exact ⟨_, hstep, hg, hk, rfl⟩

/-- Reading a local frame slot duplicates only an immortal frame/static cell, so the heap is
    unchanged and the local frame cell stays intact. -/
theorem kframe_read_ok {st : State} {p s : Addr} {i : Nat} {q : Addr}
    (g : Ok st) (hk : KFrameLocal st.heap s p) (hp : p ∈ st.roots)
    (hslot : ((slotsOf st.heap p)[i]?).bind Slot.target = some q) :
    ∃ st', step st (.read p i) = some st' ∧ Ok st' ∧
      st'.heap = st.heap ∧ st'.roots = q :: st.roots ∧
      KFrameLocal st'.heap s p := by
  obtain ⟨ss, hpcell, hslots⟩ := hk
  have hsof : slotsOf st.heap p = ss := by simp [slotsOf, hpcell]
  have hb : (ss[i]?.bind Slot.target) = some q := by simpa [hsof] using hslot
  obtain ⟨d, hd, hkind⟩ := KFrameSlots.bind_target hslots hb
  have hdup : dup st.heap q = some st.heap := by
    apply dup_of_kind_static_or_frame hd
    rcases hkind with hstatic | ⟨t, hf, _⟩
    · exact .inl hstatic
    · exact .inr ⟨t, hf⟩
  have hl : legal st (.read p i) = true := by simp [legal, hp, hslot]
  have hstep : step st (.read p i) =
      some { st with heap := st.heap, roots := q :: st.roots } := by
    simp only [step, hslot, Option.bind_eq_bind, Option.bind_some, hdup]
    rfl
  have hg : Ok { st with heap := st.heap, roots := q :: st.roots } := by
    obtain ⟨st', hs', hg', _⟩ := step_ok g _ hl
    rw [hstep] at hs'
    cases hs'
    exact hg'
  exact ⟨_, hstep, hg, rfl, rfl, ⟨ss, hpcell, hslots⟩⟩

theorem kframe_leave_deeper_ok {st : State} {s p : Addr}
    (g : Ok st) (hk : KFrameLocal st.heap s p)
    (hs : s < st.scope) (hl : legal st .leave = true) :
    ∃ st', step st .leave = some st' ∧ Ok st' ∧
      st'.heap.cells p = st.heap.cells p ∧ KFrameLocal st'.heap s p := by
  have hstep : step st .leave =
      some { st with heap := reset st.heap st.scope, dests := st.dests.tail } := rfl
  have hg : Ok { st with heap := reset st.heap st.scope, dests := st.dests.tail } := by
    obtain ⟨st', hs', hg', _⟩ := step_ok g _ hl
    rw [hstep] at hs'
    cases hs'
    exact hg'
  obtain ⟨hcell, hloc⟩ := kframe_reset_deeper (h := st.heap) (s := s) (s2 := st.scope) hs hk
  exact ⟨_, hstep, hg, hcell, hloc⟩

/-- Leaving the frame's own scope frees the local frame cell without touching any counted cell:
    the frame cell is not counted, and no heap reference was stored in it to drop. -/
theorem kframe_leave_reclaim_ok {st : State} {s p : Addr}
    (g : Ok st) (hk : KFrameLocal st.heap s p)
    (hscope : st.scope = s) (hl : legal st .leave = true) :
    ∃ st', step st .leave = some st' ∧ Ok st' ∧
      st'.heap.cells p = none ∧ st'.heap.next = st.heap.next ∧
      (∀ q c, st.heap.cells q = some c → (∀ t, c.count.kind ≠ .frame t) →
        st'.heap.cells q = some c) := by
  obtain ⟨ss, hp, _⟩ := hk
  have hstep : step st .leave =
      some { st with heap := reset st.heap st.scope, dests := st.dests.tail } := rfl
  have hg : Ok { st with heap := reset st.heap st.scope, dests := st.dests.tail } := by
    obtain ⟨st', hs', hg', _⟩ := step_ok g _ hl
    rw [hstep] at hs'
    cases hs'
    exact hg'
  have hpnone : (reset st.heap st.scope).cells p = none :=
    reset_cells_frame_ge hp (by rw [hscope]; exact Nat.le_refl s)
  exact ⟨_, hstep, hg, hpnone, rfl,
    fun q c hqc hkq => reset_cells_of_not_frame hqc hkq⟩

/-! ### Concrete two-shot `CapturingLocal` handler on local frame scopes -/

def kframePrologueOps : List Op :=
  [.enter [], .frame [.word], .frame [.word, .ref 0]]

def kframeShot1Ops : List Op :=
  [.enter [], .read 1 1, .frame [.word, .ref 0], .drop 2, .leave]

def kframeShot2Ops : List Op :=
  [.enter [], .read 1 1, .frame [.word, .ref 0], .drop 3, .leave]

def kframeExitOps : List Op := [.drop 1, .leave]

def kframeTop : State := ⟨.empty, [], [[]]⟩

def kframeBase : State :=
  ⟨alloc .empty (.frame 1) [.word], [0], [[]]⟩

/-- After the handler opens scope 1: base frame cell `0` and subject frame cell `k = 1`
    holding a scalar and a reference to the outer frame cell `0`. -/
def kframeSubject : State :=
  ⟨alloc (alloc .empty (.frame 1) [.word]) (.frame 1) [.word, .ref 0], [1], [[]]⟩

def kframeShot1Enter : State := ⟨kframeSubject.heap, [1], [[], []]⟩
def kframeShot1Read : State := ⟨kframeSubject.heap, [0, 1], [[], []]⟩

def kframeShot1Child : State :=
  ⟨alloc kframeSubject.heap (.frame 2) [.word, .ref 0], [2, 1], [[], []]⟩

def kframeShot1Dropped : State := ⟨kframeShot1Child.heap, [1], [[], []]⟩

/-- After shot 1: child scope 2 is reset, `k = 1` is still live in scope 1. -/
def kframeShot1 : State := ⟨reset kframeShot1Child.heap 2, [1], [[]]⟩

def kframeShot2Enter : State := ⟨kframeShot1.heap, [1], [[], []]⟩
def kframeShot2Read : State := ⟨kframeShot1.heap, [0, 1], [[], []]⟩

def kframeShot2Child : State :=
  ⟨alloc kframeShot1.heap (.frame 2) [.word, .ref 0], [3, 1], [[], []]⟩

def kframeShot2Dropped : State := ⟨kframeShot2Child.heap, [1], [[], []]⟩

/-- After shot 2: the fresh child scope 2 is reset again, `k = 1` is still live. -/
def kframeShot2 : State := ⟨reset kframeShot2Child.heap 2, [1], [[]]⟩

def kframeExitDrop : State := ⟨kframeShot2.heap, [], [[]]⟩

/-- After the handler resets scope 1: `k` and the base cell are freed. -/
def kframeDone : State := ⟨reset kframeShot2.heap 1, [], []⟩

theorem kframeSubject_cell0 :
    kframeSubject.heap.cells 0 = some ⟨.frame 1, [.word]⟩ := by
  simp [kframeSubject, alloc, Heap.empty]

theorem kframeSubject_cell1 :
    kframeSubject.heap.cells 1 = some ⟨.frame 1, [.word, .ref 0]⟩ := by
  simp [kframeSubject, alloc, Heap.empty]

theorem kframeShot1Child_cell1 :
    kframeShot1Child.heap.cells 1 = some ⟨.frame 1, [.word, .ref 0]⟩ := by
  have hn : (1 : Addr) ≠ kframeSubject.heap.next := by
    simp [kframeSubject, alloc]
  simpa [kframeShot1Child, alloc, hn] using kframeSubject_cell1

theorem kframeShot1_cell1 :
    kframeShot1.heap.cells 1 = some ⟨.frame 1, [.word, .ref 0]⟩ := by
  exact reset_cells_frame_lt kframeShot1Child_cell1 (by decide)

theorem kframeShot2Child_cell1 :
    kframeShot2Child.heap.cells 1 = some ⟨.frame 1, [.word, .ref 0]⟩ := by
  have hn : (1 : Addr) ≠ kframeShot1.heap.next := by
    simp [kframeShot1, kframeShot1Child, kframeSubject, reset, alloc]
  simpa [kframeShot2Child, alloc, hn] using kframeShot1_cell1

theorem kframeShot2_cell1 :
    kframeShot2.heap.cells 1 = some ⟨.frame 1, [.word, .ref 0]⟩ := by
  exact reset_cells_frame_lt kframeShot2Child_cell1 (by decide)

theorem kframeSubject_local : KFrameLocal kframeSubject.heap 1 1 := by
  refine ⟨[.word, .ref 0], kframeSubject_cell1, ?_⟩
  simp only [KFrameSlots]
  constructor
  · refine ⟨⟨.frame 1, [.word]⟩, kframeSubject_cell0, ?_⟩
    exact .inr ⟨1, rfl, Nat.le_refl 1⟩
  · trivial

theorem kframe_legal_top_enter : legal .empty (.enter []) = true := by decide
theorem kframe_legal_top_frame : legal kframeTop (.frame [.word]) = true := by decide
theorem kframe_legal_base_frame : legal kframeBase (.frame [.word, .ref 0]) = true := by decide
theorem kframe_legal_subject_enter : legal kframeSubject (.enter []) = true := by decide
theorem kframe_legal_shot1_read : legal kframeShot1Enter (.read 1 1) = true := by decide
theorem kframe_legal_shot1_frame : legal kframeShot1Read (.frame [.word, .ref 0]) = true := by decide
theorem kframe_legal_shot1_drop : legal kframeShot1Child (.drop 2) = true := by decide
theorem kframe_legal_shot1_leave : legal kframeShot1Dropped .leave = true := by decide
theorem kframe_legal_shot2_enter : legal kframeShot1 (.enter []) = true := by decide
theorem kframe_legal_shot2_read : legal kframeShot2Enter (.read 1 1) = true := by decide
theorem kframe_legal_shot2_frame : legal kframeShot2Read (.frame [.word, .ref 0]) = true := by decide
theorem kframe_legal_shot2_drop : legal kframeShot2Child (.drop 3) = true := by decide
theorem kframe_legal_shot2_leave : legal kframeShot2Dropped .leave = true := by decide
theorem kframe_legal_exit_drop : legal kframeShot2 (.drop 1) = true := by decide
theorem kframe_legal_exit_leave : legal kframeExitDrop .leave = true := by decide

theorem kframe_step_top_enter : step .empty (.enter []) = some kframeTop := rfl

theorem kframe_step_top_frame :
    step kframeTop (.frame [.word]) = some kframeBase := rfl

theorem kframe_step_base_frame :
    step kframeBase (.frame [.word, .ref 0]) = some kframeSubject := rfl

theorem kframe_step_subject_enter :
    step kframeSubject (.enter []) = some kframeShot1Enter := rfl

theorem kframe_step_shot1_read :
    step kframeShot1Enter (.read 1 1) = some kframeShot1Read := rfl

theorem kframe_step_shot1_frame :
    step kframeShot1Read (.frame [.word, .ref 0]) = some kframeShot1Child := rfl

theorem kframe_step_shot1_drop :
    step kframeShot1Child (.drop 2) = some kframeShot1Dropped := rfl

theorem kframe_step_shot1_leave :
    step kframeShot1Dropped .leave = some kframeShot1 := rfl

theorem kframe_step_shot2_enter :
    step kframeShot1 (.enter []) = some kframeShot2Enter := rfl

theorem kframe_step_shot2_read :
    step kframeShot2Enter (.read 1 1) = some kframeShot2Read := rfl

theorem kframe_step_shot2_frame :
    step kframeShot2Read (.frame [.word, .ref 0]) = some kframeShot2Child := rfl

theorem kframe_step_shot2_drop :
    step kframeShot2Child (.drop 3) = some kframeShot2Dropped := rfl

theorem kframe_step_shot2_leave :
    step kframeShot2Dropped .leave = some kframeShot2 := rfl

theorem kframe_step_exit_drop :
    step kframeShot2 (.drop 1) = some kframeExitDrop := by
  have hdrop := drop_frame_eq (h := kframeShot2.heap) (p := 1) (s := 1)
    (ss := [.word, .ref 0]) kframeShot2_cell1
  simp only [step, kframeShot2, kframeExitDrop, hdrop, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def]
  rfl

theorem kframe_step_exit_leave :
    step kframeExitDrop .leave = some kframeDone := rfl

theorem kframe_exec_prologue :
    exec .empty kframePrologueOps = some kframeSubject := by
  simp only [kframePrologueOps, exec, kframe_legal_top_enter, ite_true,
    kframe_step_top_enter, Option.bind_eq_bind, Option.bind_some,
    kframe_legal_top_frame, kframe_step_top_frame,
    kframe_legal_base_frame, kframe_step_base_frame]

theorem kframe_exec_shot1 :
    exec kframeSubject kframeShot1Ops = some kframeShot1 := by
  simp only [kframeShot1Ops, exec, kframe_legal_subject_enter, ite_true,
    kframe_step_subject_enter, Option.bind_eq_bind, Option.bind_some,
    kframe_legal_shot1_read, kframe_step_shot1_read,
    kframe_legal_shot1_frame, kframe_step_shot1_frame,
    kframe_legal_shot1_drop, kframe_step_shot1_drop,
    kframe_legal_shot1_leave, kframe_step_shot1_leave]

theorem kframe_exec_shot2 :
    exec kframeShot1 kframeShot2Ops = some kframeShot2 := by
  simp only [kframeShot2Ops, exec, kframe_legal_shot2_enter, ite_true,
    kframe_step_shot2_enter, Option.bind_eq_bind, Option.bind_some,
    kframe_legal_shot2_read, kframe_step_shot2_read,
    kframe_legal_shot2_frame, kframe_step_shot2_frame,
    kframe_legal_shot2_drop, kframe_step_shot2_drop,
    kframe_legal_shot2_leave, kframe_step_shot2_leave]

theorem kframe_exec_exit :
    exec kframeShot2 kframeExitOps = some kframeDone := by
  simp only [kframeExitOps, exec, kframe_legal_exit_drop, ite_true,
    kframe_step_exit_drop, Option.bind_eq_bind, Option.bind_some,
    kframe_legal_exit_leave, kframe_step_exit_leave]

/-- **Local continuation frames reset safely across two shots.**  A `CapturingLocal`
    scalar-only handler's frame cell `k` in scope 1 stays live and intact across both
    nested shots (scopes 2, each reset without touching `k`), and the final scope-1 reset
    frees `k` with no counted heap allocation or leak. -/
theorem local_kframe_reset_ok :
    exec .empty kframePrologueOps = some kframeSubject ∧
    Ok kframeSubject ∧
    kframeSubject.scope = 1 ∧
    kframeSubject.roots = [1] ∧
    kframeSubject.heap.cells 1 = some ⟨.frame 1, [.word, .ref 0]⟩ ∧
    KFrameLocal kframeSubject.heap 1 1 ∧
    exec kframeSubject kframeShot1Ops = some kframeShot1 ∧
    Ok kframeShot1 ∧
    kframeShot1.scope = 1 ∧
    kframeShot1.heap.cells 1 = some ⟨.frame 1, [.word, .ref 0]⟩ ∧
    (∀ p c, kframeShot1.heap.cells p = some c → ∀ t, c.count = .frame t → t < 2) ∧
    exec kframeShot1 kframeShot2Ops = some kframeShot2 ∧
    Ok kframeShot2 ∧
    kframeShot2.scope = 1 ∧
    kframeShot2.heap.cells 1 = some ⟨.frame 1, [.word, .ref 0]⟩ ∧
    (∀ p c, kframeShot2.heap.cells p = some c → ∀ t, c.count = .frame t → t < 2) ∧
    exec kframeShot2 kframeExitOps = some kframeDone ∧
    Ok kframeDone ∧
    kframeDone.scope = 0 ∧
    kframeDone.roots = [] ∧
    kframeDone.heap.cells 1 = none ∧
    (∀ p n ss, kframeDone.heap.cells p ≠ some ⟨.counted n, ss⟩) := by
  have hExecP := kframe_exec_prologue
  have hExecS1 := kframe_exec_shot1
  have hExecS2 := kframe_exec_shot2
  have hExecE := kframe_exec_exit
  have hOkSubject : Ok kframeSubject := exec_good kframePrologueOps hExecP empty_good
  have hOkS1 : Ok kframeShot1 := exec_good kframeShot1Ops hExecS1 hOkSubject
  have hOkS2 : Ok kframeShot2 := exec_good kframeShot2Ops hExecS2 hOkS1
  have hOkDone : Ok kframeDone := exec_good kframeExitOps hExecE hOkS2
  have hNoScope1 : ∀ p c, kframeShot1.heap.cells p = some c → ∀ t,
      c.count = .frame t → t < 2 := by
    intro p c hp t ht
    exact reset_no_frame_ge (h := kframeShot1Child.heap) (s := 2) hp ht
  have hNoScope2 : ∀ p c, kframeShot2.heap.cells p = some c → ∀ t,
      c.count = .frame t → t < 2 := by
    intro p c hp t ht
    exact reset_no_frame_ge (h := kframeShot2Child.heap) (s := 2) hp ht
  have hKnone : kframeDone.heap.cells 1 = none := by
    unfold kframeDone kframeShot2
    apply reset_cells_frame_ge (s := 1) (t := 1) (ss := [.word, .ref 0])
    · exact kframeShot2_cell1
    · decide
  have hNoCounted := no_leak_of_ok_empty_roots hOkDone (by simp [kframeDone])
  refine ⟨hExecP, hOkSubject, rfl, rfl, kframeSubject_cell1, kframeSubject_local,
    hExecS1, hOkS1, rfl, kframeShot1_cell1, hNoScope1,
    hExecS2, hOkS2, rfl, kframeShot2_cell1, hNoScope2,
    hExecE, hOkDone, rfl, rfl, hKnone, hNoCounted⟩

/-! ### A counted `Heap` reference needs a counted continuation cell -/

/-- Any `Valid` state forbids a frame cell from pointing to a counted heap cell: this is
    condition (4) of the `fx_kframe` qualification, enforced by `Kind.mayPoint`. -/
theorem valid_frame_not_heap_ref {h : Heap} {rs : List Addr} (v : Valid h rs)
    {p s : Addr} {ss : List Slot} (hp : h.cells p = some ⟨.frame s, ss⟩)
    {q : Addr} (hq : q ∈ targets ss) {n : Nat} {ds : List Slot}
    (hqc : h.cells q = some ⟨.counted n, ds⟩) : False := by
  obtain ⟨d, hd, hk⟩ := v.points p _ hp q hq
  rw [hqc] at hd
  cases hd
  simp [Count.kind, Kind.mayPoint] at hk

theorem ok_frame_not_heap_ref {st : State} (g : Ok st) {p s : Addr} {ss : List Slot}
    (hp : st.heap.cells p = some ⟨.frame s, ss⟩) {q : Addr} (hq : q ∈ targets ss)
    {n : Nat} {ds : List Slot} (hqc : st.heap.cells q = some ⟨.counted n, ds⟩) : False :=
  valid_frame_not_heap_ref g.valid hp hq hqc

/-- A frame cell in scope 1 that violates condition (4) by holding a counted heap reference:
    `q = 0` has count 1 (its owner was moved into the frame cell), while the frame cell is
    rooted (the handler's frame value). -/
def heapRefFrameState : State :=
  ⟨alloc (alloc .empty (.counted 1) [.word]) (.frame 1) [.ref 0], [1], [[]]⟩

/-- The same continuation cell placed on the `Heap` as a counted cell instead. -/
def heapRefPromotedState : State :=
  ⟨alloc (alloc .empty (.counted 1) [.word]) (.counted 1) [.ref 0], [1], [[]]⟩

theorem heapRefFrameState_cells :
    heapRefFrameState.heap.cells 0 = some ⟨.counted 1, [.word]⟩ ∧
    heapRefFrameState.heap.cells 1 = some ⟨.frame 1, [.ref 0]⟩ := by
  constructor <;> simp [heapRefFrameState, alloc, Heap.empty]

theorem heapRefPromotedState_cells :
    heapRefPromotedState.heap.cells 0 = some ⟨.counted 1, [.word]⟩ ∧
    heapRefPromotedState.heap.cells 1 = some ⟨.counted 1, [.ref 0]⟩ := by
  constructor <;> simp [heapRefPromotedState, alloc, Heap.empty]

theorem heapRefFrameState_not_ok : ¬ Ok heapRefFrameState := by
  intro g
  obtain ⟨hc0, hc1⟩ := heapRefFrameState_cells
  exact ok_frame_not_heap_ref g hc1 (by simp [targets, Slot.target]) hc0

theorem heapRefPromotedState_ok : Ok heapRefPromotedState := by
  have hcells := heapRefPromotedState_cells
  refine ⟨⟨⟨?fresh, ?counts, ?live, ?points⟩, ?positive⟩, ?junk, ?acyclic⟩
  · intro p c hp
    by_cases e0 : p = 0
    · subst e0; simp [heapRefPromotedState, alloc, Heap.empty] at hp ⊢
    · by_cases e1 : p = 1
      · subst e1; simp [heapRefPromotedState, alloc, Heap.empty] at hp ⊢
      · have hnone : heapRefPromotedState.heap.cells p = none := by
          simp [heapRefPromotedState, alloc, Heap.empty, e0, e1]
        rw [hnone] at hp; cases hp
  · intro p n ss hp
    by_cases e0 : p = 0
    · subst e0
      rw [hcells.1] at hp
      cases hp
      simp [references, edges, sumTo, out, targets, Slot.target,
        heapRefPromotedState, alloc, Heap.empty]
      decide
    · by_cases e1 : p = 1
      · subst e1
        rw [hcells.2] at hp
        cases hp
        simp [references, edges, sumTo, out, targets, Slot.target,
          heapRefPromotedState, alloc, Heap.empty]
        decide
      · have hnone : heapRefPromotedState.heap.cells p = none := by
          simp [heapRefPromotedState, alloc, Heap.empty, e0, e1]
        rw [hnone] at hp; cases hp
  · intro p hp
    simp only [heapRefPromotedState, List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst p
    exact ⟨_, hcells.2⟩
  · intro p c hp q hq
    by_cases e0 : p = 0
    · subst e0
      rw [hcells.1] at hp; cases hp
      simp [targets, Slot.target] at hq
    · by_cases e1 : p = 1
      · subst e1
        rw [hcells.2] at hp; cases hp
        simp [targets, Slot.target] at hq
        subst hq
        exact ⟨_, hcells.1, by simp [Count.kind, Kind.mayPoint]⟩
      · have hnone : heapRefPromotedState.heap.cells p = none := by
          simp [heapRefPromotedState, alloc, Heap.empty, e0, e1]
        rw [hnone] at hp; cases hp
  · intro p ss hp
    by_cases e0 : p = 0
    · subst e0; rw [hcells.1] at hp; cases hp
    · by_cases e1 : p = 1
      · subst e1; rw [hcells.2] at hp; cases hp
      · have hnone : heapRefPromotedState.heap.cells p = none := by
          simp [heapRefPromotedState, alloc, Heap.empty, e0, e1]
        rw [hnone] at hp; cases hp
  · intro p c hp hm
    by_cases e0 : p = 0
    · subst e0; rw [hcells.1] at hp; cases hp; simp at hm
    · by_cases e1 : p = 1
      · subst e1; rw [hcells.2] at hp; cases hp; simp at hm
      · have hnone : heapRefPromotedState.heap.cells p = none := by
          simp [heapRefPromotedState, alloc, Heap.empty, e0, e1]
        rw [hnone] at hp; cases hp
  · refine ⟨fun p => p, ?_⟩
    intro p c hp q hq
    by_cases e0 : p = 0
    · subst e0; rw [hcells.1] at hp; cases hp; simp [targets, Slot.target] at hq
    · by_cases e1 : p = 1
      · subst e1; rw [hcells.2] at hp; cases hp; simp [targets, Slot.target] at hq
        subst hq
        decide
      · have hnone : heapRefPromotedState.heap.cells p = none := by
          simp [heapRefPromotedState, alloc, Heap.empty, e0, e1]
        rw [hnone] at hp; cases hp

/-- Dropping the frame root leaves the heap ready for the scope reset; the reset then
    removes the frame cell while `q`'s count is still 1, so the reset state is invalid
    (a counted leak). -/
theorem heapRefFrameState_reset_invalid :
    (reset heapRefFrameState.heap 1).cells 1 = none ∧
    (reset heapRefFrameState.heap 1).cells 0 = some ⟨.counted 1, [.word]⟩ ∧
    references (reset heapRefFrameState.heap 1) heapRefFrameState.roots 0 = 0 ∧
    references (reset heapRefFrameState.heap 1) [] 0 = 0 ∧
    ¬ Valid (reset heapRefFrameState.heap 1) heapRefFrameState.roots ∧
    ¬ Valid (reset heapRefFrameState.heap 1) [] := by
  have hcells := heapRefFrameState_cells
  have hreset1 : (reset heapRefFrameState.heap 1).cells 1 = none :=
    reset_cells_frame_ge hcells.2 (Nat.le_refl 1)
  have hreset0 : (reset heapRefFrameState.heap 1).cells 0 = some ⟨.counted 1, [.word]⟩ :=
    reset_cells_counted hcells.1
  have hnext : (reset heapRefFrameState.heap 1).next = 2 := by
    simp [reset, heapRefFrameState, alloc, Heap.empty]
  have htword : targets [.word] = [] := rfl
  have hedges0 : edges (reset heapRefFrameState.heap 1) 0 = 0 := by
    simp [edges, sumTo, hnext, out, hreset0, hreset1, htword]
  have hrefs : references (reset heapRefFrameState.heap 1) heapRefFrameState.roots 0 = 0 := by
    rw [references, hedges0]
    rfl
  have hrefs0 : references (reset heapRefFrameState.heap 1) [] 0 = 0 := by
    rw [references, hedges0]
    rfl
  have hnotvalid_root : ¬ Valid (reset heapRefFrameState.heap 1) heapRefFrameState.roots := by
    intro v
    have hcnt := v.counts 0 1 [.word] hreset0
    rw [hrefs] at hcnt
    omega
  have hnotvalid_empty : ¬ Valid (reset heapRefFrameState.heap 1) [] := by
    intro v
    have hcnt := v.counts 0 1 [.word] hreset0
    rw [hrefs0] at hcnt
    omega
  exact ⟨hreset1, hreset0, hrefs, hrefs0, hnotvalid_root, hnotvalid_empty⟩

theorem heapRefPromotedState_legal_leave :
    legal heapRefPromotedState .leave = true := by decide

/-- **A counted `Heap` reference requires a counted continuation cell.**  If a `frame s`
    cell held `.ref q` to a counted heap cell `q`, resetting scope `s` removes the frame
    cell without decrementing `q`, leaving a count mismatch (`¬ Valid`): a counted leak.
    Promoting the continuation cell to a counted heap cell (`alloc .counted`) makes leaving
    legal and keeps `Ok`. -/
theorem kframe_heap_ref_requires_heap :
    (∃ s, heapRefFrameState.heap.cells 1 = some ⟨.frame s, [.ref 0]⟩) ∧
    heapRefFrameState.heap.cells 0 = some ⟨.counted 1, [.word]⟩ ∧
    ¬ Ok heapRefFrameState ∧
    ¬ Valid heapRefFrameState.heap heapRefFrameState.roots ∧
    (reset heapRefFrameState.heap 1).cells 1 = none ∧
    (reset heapRefFrameState.heap 1).cells 0 = some ⟨.counted 1, [.word]⟩ ∧
    references (reset heapRefFrameState.heap 1) [] 0 = 0 ∧
    ¬ Valid (reset heapRefFrameState.heap 1) [] ∧
    ¬ Valid (reset heapRefFrameState.heap 1) heapRefFrameState.roots ∧
    Ok heapRefPromotedState ∧
    legal heapRefPromotedState .leave = true ∧
    (∃ st', step heapRefPromotedState .leave = some st' ∧ Ok st' ∧
      st'.heap.cells 0 = some ⟨.counted 1, [.word]⟩ ∧
      st'.heap.cells 1 = some ⟨.counted 1, [.ref 0]⟩ ∧
      st'.roots = [1]) := by
  have hframeCells := heapRefFrameState_cells
  have hreset := heapRefFrameState_reset_invalid
  obtain ⟨h1, h0, hRefRoots, hRefEmpty, hNVroots, hNVempty⟩ := hreset
  have hNotValidPre : ¬ Valid heapRefFrameState.heap heapRefFrameState.roots := by
    intro v
    exact valid_frame_not_heap_ref v hframeCells.2
      (by simp [targets, Slot.target]) hframeCells.1
  have hPromOk := heapRefPromotedState_ok
  have hPromLegal := heapRefPromotedState_legal_leave
  have hStep : step heapRefPromotedState .leave = some
      ⟨reset heapRefPromotedState.heap 1, [1], []⟩ := by
    simp [step, State.scope, heapRefPromotedState]
  have hPromOk' : Ok ⟨reset heapRefPromotedState.heap 1, [1], []⟩ := by
    obtain ⟨st', hs', hg', _⟩ := step_ok hPromOk .leave hPromLegal
    rw [hStep] at hs'
    cases hs'
    exact hg'
  have hPromCell0 : (reset heapRefPromotedState.heap 1).cells 0 =
      some ⟨.counted 1, [.word]⟩ :=
    reset_cells_counted heapRefPromotedState_cells.1
  have hPromCell1 : (reset heapRefPromotedState.heap 1).cells 1 =
      some ⟨.counted 1, [.ref 0]⟩ :=
    reset_cells_counted heapRefPromotedState_cells.2
  refine ⟨⟨1, hframeCells.2⟩, hframeCells.1, heapRefFrameState_not_ok,
    hNotValidPre, h1, h0, hRefEmpty, hNVempty, hNVroots,
    hPromOk, hPromLegal, ?_⟩
  exact ⟨_, hStep, hPromOk', hPromCell0, hPromCell1, rfl⟩

/-- The frame cell's own pre-reset invalidity is `not Ok` (condition (4)); its fields fail
    `mayPoint` before any reset. -/
theorem heapRefFrameState_leave_after_drop_leaks :
    legal heapRefFrameState (.drop 1) = true ∧
    (∃ st', step heapRefFrameState (.drop 1) = some st' ∧ st'.roots = [] ∧
      st'.heap = heapRefFrameState.heap) ∧
    ¬ Ok heapRefFrameState := by
  have hdrop : step heapRefFrameState (.drop 1) = some
      { heapRefFrameState with roots := [] } := by
    have hd := drop_frame_eq (h := heapRefFrameState.heap) (p := 1) (s := 1)
      (ss := [.ref 0]) heapRefFrameState_cells.2
    simp only [step, hd, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    simp [heapRefFrameState, List.erase]
  have hlegal : legal heapRefFrameState (.drop 1) = true := by decide
  exact ⟨hlegal, ⟨_, hdrop, rfl, rfl⟩, heapRefFrameState_not_ok⟩

end Fixed.Memory.Runtime
