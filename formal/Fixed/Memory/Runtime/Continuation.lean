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

end Fixed.Memory.Runtime
