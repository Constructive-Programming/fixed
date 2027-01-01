import Fixed.Memory.Runtime.Drop

/- Building, taking apart and reusing cells: `fx_alloc`, `fx_drop_moved`, the `fx_reuse` family,
   `fx_alloc_at`, `fx_fill` and `fx_frame_reset`. Each theorem says which owned references go in and
   which come out. A constructor takes its fields over: no child is counted again. -/
namespace Fixed.Memory.Runtime

variable {h h' g : Heap} {p q v : Addr} {rs rs' kept : List Addr} {ss : List Slot} {k : Count}

/-- What a new cell of class `k` may hold: live cells it may point to (Rule MM4.1). -/
def Fits (h : Heap) (k : Kind) (ss : List Slot) : Prop :=
  ∀ q ∈ targets ss, ∃ d, h.cells q = some d ∧ k.mayPoint d.count.kind

theorem alloc_old (e : Exact h rs) (hp : h.cells p = some c) : (alloc h k ss).cells p = some c := by
  simp [alloc, Nat.ne_of_lt (e.fresh p c hp), hp]

theorem alloc_get (hp : (alloc h k ss).cells p = some c) :
    (p = h.next ∧ c = ⟨k, ss⟩) ∨ (p ≠ h.next ∧ h.cells p = some c) := by
  by_cases e : p = h.next
  · exact .inl ⟨e, by simpa [alloc, e, eq_comm] using hp⟩
  · exact .inr ⟨e, by simpa [alloc, e] using hp⟩

theorem alloc_edges : edges (alloc h k ss) q = edges h q + (targets ss).count q := by
  simp only [edges, alloc, sumTo, ite_true]
  rw [sumTo_congr (g := fun p => out (h.cells p) q) fun i hi => by
    simp only [ite_eq_right (Nat.ne_of_lt hi)]]
  rfl

theorem Exact.next_unreferenced (e : Exact h rs) : references h rs h.next = 0 := by
  have none : h.cells h.next = none := by
    cases hc : h.cells h.next with
    | none => rfl
    | some c => exact absurd (e.fresh _ c hc) (Nat.lt_irrefl _)
  have hr : rs.count h.next = 0 := List.count_eq_zero.mpr fun hm => by
    obtain ⟨c, hc⟩ := e.live _ hm; simp [none] at hc
  have he : edges h h.next = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨r, _, hr⟩ := sumTo_pos pos
    cases hc : h.cells r with
    | none => simp [out, hc] at hr
    | some c =>
      simp only [out, hc, Option.elim_some] at hr
      obtain ⟨d, hd, _⟩ := e.points r c hc _ (List.count_pos_iff.mp hr)
      simp [none] at hd
  simp [references, hr, he]

/-- `fx_alloc` and `fx_frame_alloc`: the fields' references move into the new cell. -/
theorem alloc_ok (val : Valid h (targets ss ++ rs)) (hk : k = .counted 1 ∨ k.kind ≠ .heap)
    (fits : Fits h k.kind ss) : Valid (alloc h k ss) (h.next :: rs) := by
  have zero := val.next_unreferenced
  simp only [references, List.count_append] at zero
  refine ⟨⟨fun p c hp => ?_, fun p n ss' hp => ?_, fun p hp => ?_, fun p c hp q hq => ?_⟩,
    fun p ss' hp => ?_⟩
  · rcases alloc_get hp with ⟨rfl, _⟩ | ⟨_, hp⟩
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (val.fresh p c hp)
  · simp only [references, alloc_edges]
    rcases alloc_get hp with ⟨rfl, hc⟩ | ⟨ne, hp⟩
    · cases hc
      rcases hk with hk | hk
      · cases hk; simp only [List.count_cons_self]; omega
      · exact absurd rfl hk
    · have := val.counts p n ss' hp
      simp only [references, List.count_append] at this
      rw [List.count_cons_of_ne (Ne.symm ne)]; omega
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨⟨k, ss⟩, by simp [alloc]⟩
    · obtain ⟨c, hc⟩ := val.live p (List.mem_append_right _ hp)
      exact ⟨c, alloc_old val.toExact hc⟩
  · rcases alloc_get hp with ⟨_, rfl⟩ | ⟨_, hp⟩
    · obtain ⟨d, hd, hm⟩ := fits q hq
      exact ⟨d, alloc_old val.toExact hd, hm⟩
    · obtain ⟨d, hd, hm⟩ := val.points p c hp q hq
      exact ⟨d, alloc_old val.toExact hd, hm⟩
  · rcases alloc_get hp with ⟨_, hc⟩ | ⟨_, hp⟩
    · cases hc; rcases hk with hk | hk
      · cases hk
      · exact absurd rfl hk
    · exact val.positive p ss' hp

/-- Replacing the fields of one cell, in place. -/
theorem put_ok (val : Valid h rs) (hp : h.cells p = some ⟨k, ss⟩)
    (bal : ∀ q, rs'.count q + (targets ss').count q = rs.count q + (targets ss).count q)
    (live : ∀ q ∈ rs', ∃ c, h.cells q = some c) (fits : Fits h k.kind ss') :
    Valid (h.put p (some ⟨k, ss'⟩)) rs' := by
  have lt := val.fresh p _ hp
  have refs : ∀ q, references (h.put p (some ⟨k, ss'⟩)) rs' q = references h rs q := by
    intro q
    have := edges_put (c := some ⟨k, ss'⟩) (q := q) lt
    simp only [hp, out, Option.elim_some] at this
    have := bal q
    simp only [references]; omega
  have old : ∀ q d, h.cells q = some d → ∃ d', (h.put p (some ⟨k, ss'⟩)).cells q = some d' ∧
      d'.count.kind = d.count.kind := by
    intro q d hq
    by_cases e : q = p
    · subst e; rw [hp] at hq; cases hq; exact ⟨_, put_same, rfl⟩
    · exact ⟨d, by rw [put_other e]; exact hq, rfl⟩
  refine ⟨⟨fun q c hq => ?_, fun q m s hq => ?_, fun q hq => ?_, fun q c hq r hr => ?_⟩,
    fun q s hq => ?_⟩
  · by_cases e : q = p
    · subst e; exact lt
    · rw [put_other e] at hq; exact val.fresh q c hq
  · rw [refs]
    by_cases e : q = p
    · subst e; rw [put_same] at hq; cases hq; exact val.counts q _ ss hp
    · rw [put_other e] at hq; exact val.counts q m s hq
  · obtain ⟨d, hd⟩ := live q hq
    obtain ⟨d', hd', _⟩ := old q d hd
    exact ⟨d', hd'⟩
  · have : ∃ d, h.cells r = some d ∧ c.count.kind.mayPoint d.count.kind := by
      by_cases e : q = p
      · subst e; rw [put_same] at hq; cases hq; exact fits r hr
      · rw [put_other e] at hq; exact val.points q c hq r hr
    obtain ⟨d, hd, hm⟩ := this
    obtain ⟨d', hd', hk⟩ := old r d hd
    exact ⟨d', hd', hk ▸ hm⟩
  · by_cases e : q = p
    · subst e; rw [put_same] at hq; cases hq; exact val.positive q ss hp
    · rw [put_other e] at hq; exact val.positive q s hq

theorem emptied_targets : targets (emptied ss) = [] := by
  induction ss with
  | nil => rfl
  | cons s ss _ => simp [targets, emptied, Slot.target]

theorem emptied_junk : .junk ∉ emptied ss := by simp [emptied]

theorem split_count {q : Addr} : ∀ (mask : Nat) (ss : List Slot),
    (targets (split mask ss).1).count q + (targets (split mask ss).2).count q = (targets ss).count q
  | _, [] => rfl
  | mask, s :: ss => by
    have ih := split_count (q := q) (mask / 2) ss
    simp only [split]
    split <;> cases s <;>
      simp only [targets, List.filterMap_cons, Slot.target, List.count_cons] at * <;> omega

theorem split_mem : ∀ (mask : Nat) (ss : List Slot), ∀ s,
    s ∈ (split mask ss).1 ∨ s ∈ (split mask ss).2 → s ∈ ss
  | _, [], _, h => by simp [split] at h
  | mask, t :: ss, s, h => by
    simp only [split] at h
    have ih := split_mem (mask / 2) ss s
    split at h <;> simp only [List.mem_cons] at * <;> grind

/-- Cells may be gone and fields may be gone, and nothing else is new; a cell keeps its class. -/
structure Thins (h h' : Heap) : Prop where
  next : h'.next = h.next
  cells : ∀ p c', h'.cells p = some c' → ∃ c, h.cells p = some c ∧
    (∀ q ∈ targets c'.slots, q ∈ targets c.slots) ∧ (.junk ∈ c'.slots → .junk ∈ c.slots) ∧
      c'.count.kind = c.count.kind

theorem Shrinks.thins (s : Shrinks h h') : Thins h h' := ⟨s.next, fun p c' hp =>
  have ⟨c, hc, hs, hk⟩ := s.cells p c' hp; ⟨c, hc, fun _ hq => hs ▸ hq, fun hq => hs ▸ hq, hk⟩⟩

theorem Thins.trans (a : Thins h g) (b : Thins g h') : Thins h h' :=
  ⟨b.next.trans a.next, fun p c' hp =>
    have ⟨d, hd, hs, js, ks⟩ := b.cells p c' hp
    have ⟨c, hc, ht, jt, kt⟩ := a.cells p d hd
    ⟨c, hc, fun q hq => ht q (hs q hq), jt ∘ js, ks.trans kt⟩⟩

/-- A reuse token: a cell of count 1 without children, which its owner fills or drops (PR6.1). -/
def Token (h : Heap) (p : Addr) (size : Nat) : Prop :=
  ∃ ss, h.cells p = some ⟨.counted 1, ss⟩ ∧ ss = emptied ss ∧ ss.length = size

/-- The fields a mask names are references: the code read each one (PR6.1.a). -/
def Moved (ss : List Slot) (mask : Nat) : Prop := ∀ s ∈ (split mask ss).1, ∃ q, s = .ref q

/-- A cell held with a count of 1 has no unwritten slot outside the builder's own. -/
theorem JunkHeld.exclusive (val : Exact h (p :: rs)) (j : JunkHeld h kept)
    (sub : ∀ p ∈ kept, p ∈ rs) (hp : h.cells p = some ⟨.counted 1, ss⟩) : .junk ∉ ss := by
  intro hm
  have one := val.counts p 1 ss hp
  simp only [references, List.count_cons_self] at one
  have : references h rs p = 0 := by simp only [references]; omega
  have noRoot : p ∉ rs := List.count_eq_zero.mp (by simp only [references] at this; omega)
  cases j p _ hp hm with
  | root hk => exact noRoot (sub _ hk)
  | @field r _ c _ hc hq =>
    have h1 := out_pos hc hq
    have h2 := le_sumTo (f := fun r => out (h.cells r) p) (val.fresh r c hc)
    simp only [references, edges] at this
    omega

/-- Other fields for a cell held with a count of 1: what the builder reaches is as it was. -/
theorem JunkHeld.put (val : Exact h (p :: rs)) (j : JunkHeld h kept) (sub : ∀ p ∈ kept, p ∈ rs)
    (hp : h.cells p = some ⟨.counted 1, ss⟩) (whole : .junk ∉ ss') :
    JunkHeld (h.put p (some ⟨.counted 1, ss'⟩)) kept := by
  have one := val.counts p 1 ss hp
  simp only [references, List.count_cons_self] at one
  intro q c hq hm
  by_cases e : q = p
  · subst e; rw [put_same] at hq; cases hq; exact absurd hm whole
  · rw [put_other e] at hq
    have held := j q c hq hm
    clear hq hm e
    induction held with
    | root hk => exact .root hk
    | @field r t d hr hc hq ih =>
      refine .field ih ?_ hq
      rw [put_other]; exact hc
      rintro rfl
      have noRoot : r ∉ rs := List.count_eq_zero.mp (by omega)
      cases hr with
      | root hk => exact noRoot (sub _ hk)
      | @field u _ c' _ hc' hq' =>
        have h1 := out_pos hc' hq'
        have h2 := le_sumTo (f := fun r' => out (h.cells r') r) (val.fresh u c' hc')
        simp only [edges] at one
        omega

/-- `reclaim_but`: the token, the moved fields, and everything else as it was. -/
theorem reclaim_ok (val : Valid h (p :: rs)) (j : JunkHeld h kept) (sub : ∀ p ∈ kept, p ∈ rs)
    (hp : h.cells p = some ⟨.counted 1, ss⟩) :
    ∃ h', reclaim h p ss mask = some h' ∧ Valid h' (p :: (targets (split mask ss).1 ++ rs)) ∧
      Token h' p ss.length ∧ JunkHeld h' kept ∧ Thins h h' := by
  have nj := j.exclusive val.toExact sub hp
  have one := val.counts p 1 ss hp
  simp only [references, List.count_cons_self] at one
  let h1 := h.put p (some ⟨.counted 1, emptied ss⟩)
  have v1 : Valid h1 (targets (split mask ss).2 ++ (p :: (targets (split mask ss).1 ++ rs))) := by
    refine put_ok (k := .counted 1) val hp (fun q => ?_) (fun q hq => ?_) (fun q hq => by simp [emptied_targets] at hq)
    · have := split_count (q := q) mask ss
      simp only [emptied_targets, List.count_append, List.count_cons, List.count_nil]; omega
    · have child : ∀ q, q ∈ targets ss → ∃ c, h.cells q = some c := fun q hq =>
        have ⟨d, hd, _⟩ := val.points p _ hp q hq; ⟨d, hd⟩
      have part : ∀ q, q ∈ targets (split mask ss).1 ∨ q ∈ targets (split mask ss).2 → q ∈ targets ss := by
        intro q hq
        have := split_count (q := q) mask ss
        have : 0 < (targets ss).count q := by
          rcases hq with hq | hq <;> have := List.count_pos_iff.mpr hq <;> omega
        exact List.count_pos_iff.mp this
      simp only [List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq | hq
      · exact child q (part q (.inr hq))
      · exact ⟨_, hp⟩
      · exact child q (part q (.inl hq))
      · exact val.live q (by simp [hq])
  have j1 : JunkHeld h1 kept := j.put val.toExact sub hp emptied_junk
  obtain ⟨h2, hd, v2, j2, s2⟩ := dropSlots_ok (kept := kept)
    (fun q hq => by simp [sub q hq]) (split mask ss).2 v1 j1
    fun hm => nj (split_mem mask ss _ (.inr hm))
  have t1 : Thins h h1 := ⟨rfl, fun q c hq => by
    by_cases e : q = p
    · subst e; rw [put_same] at hq; cases hq
      exact ⟨_, hp, by simp [emptied_targets], fun hm => absurd hm emptied_junk, rfl⟩
    · rw [put_other e] at hq; exact ⟨c, hq, fun _ hr => hr, id, rfl⟩⟩
  refine ⟨h2, hd, v2, ?_, j2, t1.trans s2.thins⟩
  obtain ⟨⟨k', s'⟩, hc⟩ := v2.live p (by simp)
  obtain ⟨d, hd', hs, hk⟩ := s2.cells p _ hc
  simp only [h1, put_same, Option.some.injEq] at hd'
  subst hd'
  simp only at hs; subst hs
  match k', hk, hc with
  | .counted m, _, hc =>
    have h1c := v2.counts p m _ hc
    have h2c := s2.edges (q := p)
    have h3c := edges_put (h := h) (c := some ⟨.counted 1, emptied ss⟩) (q := p) (val.fresh p _ hp)
    simp only [hp, out, Option.elim_some, emptied_targets, List.count_nil] at h3c
    have : (targets (split mask ss).1).count p = 0 := by
      have := split_count (q := p) mask ss
      have h4 := le_sumTo (f := fun r => out (h.cells r) p) (val.fresh p _ hp)
      simp only [hp, out, Option.elim_some] at h4
      simp only [edges, out] at one
      omega
    simp only [references, List.count_cons_self, List.count_append, this] at h1c
    have : m = 1 := by simp only [h1] at h2c; omega
    subst this
    exact ⟨emptied ss, hc, by simp [emptied], by simp [emptied]⟩

/-- `fx_reuse_moved`: the token where the count is 1; else the moved fields are duplicated and the
    cell released, and the constructor allocates. -/
theorem reuse_ok (val : Valid h (p :: rs)) (j : JunkHeld h kept) (sub : ∀ p ∈ kept, p ∈ rs)
    (hp : h.cells p = some ⟨k, ss⟩) (moved : Moved ss mask) :
    ∃ h' t, reuse h p mask = some (h', t) ∧ JunkHeld h' kept ∧ Thins h h' ∧
      match t with
      | some q => q = p ∧ k = .counted 1 ∧ Token h' p ss.length ∧
          Valid h' (p :: (targets (split mask ss).1 ++ rs))
      | none => k ≠ .counted 1 ∧ Valid h' (targets (split mask ss).1 ++ rs) := by
  by_cases one : k = .counted 1
  · subst one
    obtain ⟨h1, hr, v1, t1, j1, th⟩ := reclaim_ok (mask := mask) val j sub hp
    exact ⟨h1, some p, by simp [reuse, hp, hr], j1, th, rfl, rfl, t1, v1⟩
  · obtain ⟨h1, hd, v1, s1⟩ := dupSlots_ok (split mask ss).1 val fun s hs => by
      obtain ⟨q, rfl⟩ := moved s hs
      obtain ⟨d, hd, _⟩ := val.points p _ hp q
        (List.mem_filterMap.mpr ⟨_, split_mem mask ss _ (.inl hs), rfl⟩)
      exact ⟨q, d, rfl, hd⟩
    have v1' : Valid h1 (p :: (targets (split mask ss).1 ++ rs)) := v1.congr fun q => by
      simp only [List.count_append, List.count_cons]; omega
    obtain ⟨h2, dead, hr, e2, s2, other, pos, hz⟩ := release_ok v1'.toExact
    have alive : dead = false := by
      cases dead with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨s, hs⟩ := hz.mp rfl
        have h0 := e2.counts p 0 s hs
        have h1c := s2.edges (q := p)
        have h2c := s1.edges (q := p)
        match k, one, hp with
        | .counted n, one, hp =>
          have := val.counts p n ss hp
          simp only [references, List.count_cons_self, List.count_append] at *
          exact one (by congr; omega)
        | .static, _, hp =>
          obtain ⟨c1, hc1, _, k1⟩ := s1.get hp
          obtain ⟨c2, hc2, _, k2⟩ := s2.get hc1
          rw [hs] at hc2; cases hc2; rw [k1] at k2; cases k2
        | .frame _, _, hp =>
          obtain ⟨c1, hc1, _, k1⟩ := s1.get hp
          obtain ⟨c2, hc2, _, k2⟩ := s2.get hc1
          rw [hs] at hc2; cases hc2; rw [k1] at k2; cases k2
    subst alive
    refine ⟨h2, none, ?_, j.shape (s1.trans s2), (s1.trans s2).shrinks.thins, one, e2, fun q s hq => ?_⟩
    · have : reuse h p mask = (do return (← releaseShared (← dupSlots h (split mask ss).1) p, none)) := by
        simp only [reuse, hp]
      simp [this, hd, releaseShared, hr]
    · by_cases e : q = p
      · subst e; exact absurd (hz.mpr ⟨s, hq⟩) (by simp)
      · rw [other q e] at hq; exact v1'.positive q s hq

/-- `fx_reuse_excl_moved`: on a cell its caller holds alone, always the token. -/
theorem reuseExcl_ok (val : Valid h (p :: rs)) (j : JunkHeld h kept) (sub : ∀ p ∈ kept, p ∈ rs)
    (hp : h.cells p = some ⟨.counted 1, ss⟩) :
    ∃ h', reuseExcl h p mask = some h' ∧ Token h' p ss.length ∧ JunkHeld h' kept ∧ Thins h h' ∧
      Valid h' (p :: (targets (split mask ss).1 ++ rs)) := by
  obtain ⟨h1, hr, v1, t1, j1, th⟩ := reclaim_ok (mask := mask) val j sub hp
  exact ⟨h1, by simp [reuseExcl, hp, hr], t1, j1, th, v1⟩

/-- Giving up a token frees its block and nothing else. -/
theorem Token.free (val : Valid h (p :: rs)) (t : Token h p n) : Valid (h.put p none) rs := by
  obtain ⟨ss, hp, he, _⟩ := t
  have one := val.counts p 1 ss hp
  simp only [references, List.count_cons_self] at one
  have lt := val.fresh p _ hp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun q c hq => val.fresh q c (by
      by_cases eq : q = p
      · subst eq; simp [put_same] at hq
      · rwa [put_other eq] at hq)
  · intro q m s hq
    by_cases eq : q = p
    · subst eq; simp [put_same] at hq
    · rw [put_other eq] at hq
      have := val.counts q m s hq
      have h2 := edges_put (h := h) (c := none) (q := q) lt
      simp only [hp, out, Option.elim_some, Option.elim_none,
        show targets ss = [] by rw [he]; exact emptied_targets, List.count_nil] at h2
      simp only [references, List.count_cons_of_ne (Ne.symm eq)] at *; omega
  · intro q hq
    obtain ⟨c, hc⟩ := val.live q (by simp [hq])
    refine ⟨c, ?_⟩
    rw [put_other]; exact hc
    rintro rfl
    have := List.count_pos_iff.mpr hq; omega
  · intro q c hq r hr
    by_cases eq : q = p
    · subst eq; simp [put_same] at hq
    · rw [put_other eq] at hq
      obtain ⟨d, hd, hm⟩ := val.points q c hq r hr
      refine ⟨d, ?_, hm⟩
      rw [put_other]; exact hd
      rintro rfl
      have h1 := out_pos hq hr
      have h2 := le_sumTo (f := fun u => out (h.cells u) r) (val.fresh q c hq)
      simp only [edges] at one
      omega
  · intro q s hq
    by_cases eq : q = p
    · subst eq; simp [put_same] at hq
    · rw [put_other eq] at hq; exact val.positive q s hq

/-- `fx_drop_moved` (PR6.1.a): whatever the count, the moved fields are owned afterwards and the
    cell's own reference is gone. -/
theorem dropMoved_ok (val : Valid h (p :: rs)) (j : JunkHeld h kept) (sub : ∀ p ∈ kept, p ∈ rs)
    (hp : h.cells p = some ⟨k, ss⟩) (moved : Moved ss mask) :
    ∃ h', dropMoved h p mask = some h' ∧ Thins h h' ∧ Valid h' (targets (split mask ss).1 ++ rs) := by
  obtain ⟨h1, t, hr, _, th, post⟩ := reuse_ok val j sub hp moved
  match t, post with
  | none, ⟨_, v1⟩ => exact ⟨h1, by simp [dropMoved, hr], th, v1⟩
  | some q, ⟨eq, _, t1, v1⟩ =>
    exact ⟨h1.put p none, by simp [dropMoved, hr], th.trans put_none_shrinks.thins, t1.free v1⟩

/-- `fx_alloc_at` with a token: the constructor's references move into the block. -/
theorem allocAt_ok (val : Valid h (p :: (targets ss ++ rs))) (t : Token h p ss.length)
    (fits : Fits h .heap ss) : ∃ h', allocAt h p ss = some h' ∧ Valid h' (p :: rs) := by
  obtain ⟨old, hp, he, hl⟩ := t
  refine ⟨h.put p (some ⟨.counted 1, ss⟩), by simp only [allocAt, hp]; rw [ite_eq_left ⟨he, hl⟩], ?_⟩
  refine put_ok (k := .counted 1) val hp (fun q => ?_) (fun q hq => ?_) fits
  · rw [he, emptied_targets]
    simp only [List.count_cons, List.count_append, List.count_nil]; omega
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨_, hp⟩
    · exact val.live q (by simp [hq])

/-- A frame cell built again in place, of cells of its own scope and static ones (Rule MM11.4): every count stays
    exact, and no count shows what it held. -/
theorem rebuild_ok {s : Nat} {old : List Slot} (val : Valid h (targets ss ++ rs)) (hp : h.cells p = some ⟨.frame s, old⟩)
    (len : old.length = ss.length)
    (near : ∀ q ∈ targets ss, ∃ d, h.cells q = some d ∧ (d.count = .static ∨ d.count = .frame s)) :
    (∃ h', rebuild h p ss = some h' ∧ Valid h' (targets old ++ rs)) ∧
      ∀ q ∈ targets old, ∀ n s', h.cells q ≠ some ⟨.counted n, s'⟩ := by
  refine ⟨⟨h.put p (some ⟨.frame s, ss⟩), by simp only [rebuild, hp]; rw [ite_eq_left len], ?_⟩, fun q hq n s' e => ?_⟩
  · refine put_ok val hp (fun q => ?_) (fun q hq => ?_) fun q hq => ?_
    · simp only [List.count_append]; omega
    · rcases List.mem_append.mp hq with hq | hq
      · exact (val.points p _ hp q hq).imp fun _ h => h.1
      · exact val.live q (List.mem_append_right _ hq)
    · obtain ⟨d, hd, e | e⟩ := near q hq <;> exact ⟨d, hd, by simp [e, Count.kind, Kind.mayPoint]⟩
  · obtain ⟨d, hd, m⟩ := val.points p _ hp q hq
    rw [e] at hd; cases hd; exact m

theorem set_targets_count : ∀ (ss : List Slot) (i : Nat), (∃ s, ss[i]? = some s ∧ s.target = none) →
    (targets (ss.set i (.ref v))).count q = (targets ss).count q + if v = q then 1 else 0
  | [], _, ⟨_, hs, _⟩ => by simp at hs
  | s :: ss, 0, ⟨_, hs, ht⟩ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hs; subst hs
    have : targets (s :: ss) = targets ss := by simp [targets, ht]
    rw [this]; simp [targets, Slot.target, List.count_cons]
  | s :: ss, i + 1, ⟨t, hs, ht⟩ => by
    have ih := set_targets_count ss i ⟨t, by simpa using hs, ht⟩
    simp only [targets] at ih
    cases s <;> simp only [targets, List.set_cons_succ, List.filterMap_cons, Slot.target, List.count_cons, ih]
    omega

/-- `fx_fill`: the value's reference moves into the hole, in a heap cell or a frame cell, if the cell
    may point to it. Once: a filled slot is refused. -/
theorem fill_ok (val : Valid h (v :: rs)) (hp : h.cells p = some ⟨k, ss⟩) (hk : k ≠ .static)
    (hole : ss[i]? = some .hole ∨ ss[i]? = some .junk)
    (fits : ∃ d, h.cells v = some d ∧ k.kind.mayPoint d.count.kind) :
    ∃ h', fill h p i v = some h' ∧ Valid h' rs := by
  have cnt : ∀ q, _ := fun q => set_targets_count (v := v) (q := q) ss i
    (hole.elim (fun e => ⟨_, e, rfl⟩) fun e => ⟨_, e, rfl⟩)
  refine ⟨_, by simp only [fill, hp]; rw [ite_eq_left ⟨hk, hole⟩], put_ok val hp (fun q => ?_)
    (fun q hq => val.live q (by simp [hq])) fun q hq => ?_⟩
  · rw [cnt q]; simp only [List.count_cons, beq_iff_eq]; omega
  · by_cases e : v = q
    · subst e; exact fits
    · have := cnt q
      rw [ite_eq_right e] at this
      have : 0 < (targets ss).count q := by have := List.count_pos_iff.mpr hq; omega
      exact val.points p _ hp q (List.count_pos_iff.mp this)

/-- `reset` of the cells in `own` only: a lane moves its own stacks back, and no other lane's. -/
def resetIn (own : Addr → Bool) (h : Heap) (s : Nat) : Heap :=
  { h with cells := fun q => if own q && inScope s (h.cells q) then none else h.cells q }

theorem reset_eq : reset h s = resetIn (fun _ => true) h s := by simp [reset, resetIn]

variable {own : Addr → Bool}

theorem resetIn_get (hp : (resetIn own h s).cells p = some c) :
    h.cells p = some c ∧ (own p && inScope s (h.cells p)) = false := by
  simp only [resetIn] at hp
  split at hp
  · cases hp
  · next hn => exact ⟨hp, by simpa using hn⟩

theorem resetIn_shrinks : Shrinks h (resetIn own h s) :=
  ⟨rfl, fun _ c hp => ⟨c, (resetIn_get hp).1, rfl, rfl⟩⟩

theorem reset_get (hp : (reset h s).cells p = some c) : h.cells p = some c ∧ inScope s (h.cells p) = false := by
  rw [reset_eq] at hp; simpa using resetIn_get hp

theorem reset_shrinks : Shrinks h (reset h s) := reset_eq ▸ resetIn_shrinks

/-- `fx_frame_reset` owes nothing: a frame cell holds no counted reference (Rule MM4.2), so every
    count stays exact once no owned reference points into the scope, nor a cell that stays. -/
theorem resetIn_ok (val : Valid h rs) (s : Nat) (gone : ∀ p ∈ rs, (own p && inScope s (h.cells p)) = false)
    (closed : ∀ p c, h.cells p = some c → ∀ q ∈ targets c.slots, own q = true →
      inScope s (h.cells q) = true → own p = true) : Valid (resetIn own h s) rs := by
  have stays : ∀ p c, h.cells p = some c → (own p && inScope s (h.cells p)) = false →
      (resetIn own h s).cells p = some c := by
    intro p c hp hn; simp only [resetIn, hn]; exact hp
  refine ⟨⟨fun p c hp => val.fresh p c (resetIn_get hp).1, fun p n ss hp => ?_, fun p hp => ?_,
    fun p c hp q hq => ?_⟩, fun p ss hp => val.positive p ss (resetIn_get hp).1⟩
  · have hp := (resetIn_get hp).1
    rw [val.counts p n ss hp]
    suffices edges (resetIn own h s) p = edges h p by simp [references, this]
    refine sumTo_congr fun r _ => ?_
    by_cases hin : (own r && inScope s (h.cells r)) = true
    · simp only [resetIn, hin, ite_true]
      cases hr : h.cells r with
      | none => simp [hr, inScope] at hin
      | some c =>
        simp only [out, Option.elim_none, Option.elim_some]
        symm
        refine List.count_eq_zero.mpr fun hm => ?_
        obtain ⟨d, hd, hk⟩ := val.points r c hr p hm
        rw [hp] at hd; cases hd
        obtain ⟨k, ss'⟩ := c
        rw [hr] at hin
        cases k <;> simp [inScope, Count.kind, Kind.mayPoint] at hin hk
    · simp only [resetIn, hin, Bool.false_eq_true, ite_false]
  · obtain ⟨c, hc⟩ := val.live p hp
    exact ⟨c, stays p c hc (gone p hp)⟩
  · obtain ⟨hp, hn⟩ := resetIn_get hp
    obtain ⟨d, hd, hk⟩ := val.points p c hp q hq
    refine ⟨d, stays q d hd ?_, hk⟩
    have cl := closed p c hp q hq
    obtain ⟨k, _⟩ := c; obtain ⟨k', _⟩ := d
    rw [hp] at hn; rw [hd] at cl ⊢
    cases ho : own q with
    | false => rfl
    | true =>
      cases k <;> cases k' <;> simp only [inScope, Count.kind, Kind.mayPoint] at * <;>
        first | contradiction | rfl | skip
      simp only [Bool.true_and, decide_eq_false_iff_not, Bool.and_eq_false_iff, decide_eq_true_eq] at *
      intro hs
      rcases hn with hn | hn
      · simp [cl ho hs] at hn
      · omega

theorem reset_ok (val : Valid h rs) (s : Nat) (gone : ∀ p ∈ rs, inScope s (h.cells p) = false) :
    Valid (reset h s) rs :=
  reset_eq ▸ resetIn_ok val s (by simpa using gone) fun _ _ _ _ _ _ _ => rfl

/-- A count of 1 is what exclusive ownership means at run time (Q4.1.b, PR6.3): the reference in
    hand is the only one. -/
theorem exclusive_iff (val : Valid h (p :: rs)) (hp : h.cells p = some ⟨.counted n, ss⟩) :
    n = 1 ↔ p ∉ rs ∧ ∀ q c, h.cells q = some c → p ∉ targets c.slots := by
  have cnt := val.counts p n ss hp
  simp only [references, List.count_cons_self] at cnt
  constructor
  · rintro rfl
    refine ⟨List.count_eq_zero.mp (by omega), fun q c hq hm => ?_⟩
    have h1 := out_pos hq hm
    have h2 := le_sumTo (f := fun r => out (h.cells r) p) (val.fresh q c hq)
    simp only [edges] at cnt; omega
  · rintro ⟨noRoot, noEdge⟩
    have : edges h p = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro pos
      obtain ⟨r, _, hr⟩ := sumTo_pos pos
      cases hc : h.cells r with
      | none => simp [out, hc] at hr
      | some c =>
        simp only [out, hc, Option.elim_some] at hr
        exact noEdge r c hc (List.count_pos_iff.mp hr)
    have := List.count_eq_zero.mpr noRoot
    omega

end Fixed.Memory.Runtime
