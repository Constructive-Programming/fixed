import Fixed.Memory.Runtime.Invariant

/- `fx_drop` and its work list (PR7.3). A drop of an owned reference never reaches a freed cell and
   never runs out of cells to free: each iteration of `free_cell` frees one. No order on
   addresses is needed. A cell with an unwritten slot (`junk`) must stay held by a reference the drop
   does not take, which is what `Holes.lean` establishes for a builder. -/
namespace Fixed.Memory.Runtime

/-- What the references `kept` reach. -/
inductive Held (h : Heap) (kept : List Addr) : Addr → Prop where
  | root {p} : p ∈ kept → Held h kept p
  | field {p q c} : Held h kept p → h.cells p = some c → q ∈ targets c.slots → Held h kept q

variable {h h' g : Heap} {p q : Addr} {rs rs' kept pending : List Addr}

/-- Every cell with an unwritten slot is held by `kept`. -/
def JunkHeld (h : Heap) (kept : List Addr) : Prop :=
  ∀ p c, h.cells p = some c → .junk ∈ c.slots → Held h kept p

theorem Held.mono (sub : ∀ p ∈ rs, p ∈ rs') (hq : Held h rs q) : Held h rs' q := by
  induction hq with
  | root hp => exact .root (sub _ hp)
  | field _ hc hm ih => exact .field ih hc hm

theorem Held.shape (s : SameShape h h') (hq : Held h kept q) : Held h' kept q := by
  induction hq with
  | root hp => exact .root hp
  | field _ hc hm ih =>
    obtain ⟨c', hc', hs, _⟩ := s.get hc
    exact .field ih hc' (hs ▸ hm)

theorem Held.referenced (e : Exact h rs) (sub : ∀ p ∈ kept, p ∈ rs) (hq : Held h kept q) :
    references h rs q ≠ 0 := by
  intro zero
  obtain ⟨noRoot, noEdge⟩ := e.unreferenced zero
  cases hq with
  | root hp => exact noRoot (sub _ hp)
  | field _ hc hm => exact noEdge _ _ hc hm

/-- Freeing a cell nothing refers to breaks no path from `kept`. -/
theorem Held.unlink (e : Exact h rs) (sub : ∀ p ∈ kept, p ∈ rs) (zero : references h rs p = 0)
    (hq : Held h kept q) : Held (h.put p none) kept q := by
  induction hq with
  | root hp => exact .root hp
  | field held hc hm ih =>
    refine .field ih ?_ hm
    rw [put_other]; exact hc
    rintro rfl; exact held.referenced e sub zero

theorem JunkHeld.shape (s : SameShape h h') (j : JunkHeld h kept) : JunkHeld h' kept := by
  intro p c hp hm
  obtain ⟨d, hd, hs, _⟩ := s.symm.get hp
  exact (j p d hd (hs ▸ hm)).shape s

/-- What a drop leaves: some of the cells, each with its slots and class. -/
structure Shrinks (h h' : Heap) : Prop where
  next : h'.next = h.next
  cells : ∀ p c', h'.cells p = some c' →
    ∃ c, h.cells p = some c ∧ c'.slots = c.slots ∧ c'.count.kind = c.count.kind

theorem Shrinks.refl (h : Heap) : Shrinks h h := ⟨rfl, fun _ c hc => ⟨c, hc, rfl, rfl⟩⟩

theorem Shrinks.trans (a : Shrinks h g) (b : Shrinks g h') : Shrinks h h' := by
  refine ⟨b.next.trans a.next, fun p c hp => ?_⟩
  obtain ⟨d, hd, s1, k1⟩ := b.cells p c hp
  obtain ⟨e, he, s2, k2⟩ := a.cells p d hd
  exact ⟨e, he, s1.trans s2, k1.trans k2⟩

theorem SameShape.shrinks (s : SameShape h h') : Shrinks h h' :=
  ⟨s.next, fun _ _ hp => by
    obtain ⟨d, hd, hs, hk⟩ := s.symm.get hp; exact ⟨d, hd, hs.symm, hk.symm⟩⟩

theorem put_none_shrinks : Shrinks h (h.put p none) := by
  refine ⟨rfl, fun q c hq => ?_⟩
  by_cases e : q = p
  · subst e; simp [put_same] at hq
  · rw [put_other e] at hq; exact ⟨c, hq, rfl, rfl⟩

theorem Shrinks.out (s : Shrinks h h') : out (h'.cells p) q ≤ out (h.cells p) q := by
  cases hp : h'.cells p with
  | none => simp [Runtime.out]
  | some c =>
    obtain ⟨d, hd, hs, _⟩ := s.cells p c hp
    simp [Runtime.out, hd, hs]

theorem Shrinks.edges (s : Shrinks h h') : edges h' q ≤ edges h q := by
  simp only [Runtime.edges, s.next]
  exact sumTo_mono fun i _ => s.out

/-- What a surviving owner reaches is untouched: same cells, same slots, same class. -/
theorem Shrinks.held (s : Shrinks h h') (v : Exact h' rs) (hq : Held h rs q) :
    Held h' rs q ∧ ∃ c c', h.cells q = some c ∧ h'.cells q = some c' ∧ c'.slots = c.slots ∧
      c'.count.kind = c.count.kind := by
  have step : ∀ {q}, Held h' rs q → ∃ c c', h.cells q = some c ∧ h'.cells q = some c' ∧
      c'.slots = c.slots ∧ c'.count.kind = c.count.kind := by
    intro q hq
    have : ∃ c', h'.cells q = some c' := by
      cases hq with
      | root hp => exact v.live _ hp
      | field _ hc hm => obtain ⟨d, hd, _⟩ := v.points _ _ hc _ hm; exact ⟨d, hd⟩
    obtain ⟨c', hc'⟩ := this
    obtain ⟨c, hc, hs, hk⟩ := s.cells _ _ hc'
    exact ⟨c, c', hc, hc', hs, hk⟩
  suffices Held h' rs q from ⟨this, step this⟩
  induction hq with
  | root hp => exact .root hp
  | field _ hc hm ih =>
    obtain ⟨d, c', hd, hc', hs, _⟩ := step ih
    rw [hc] at hd; cases hd
    exact .field ih hc' (hs ▸ hm)

/-- `pending` lists the cells whose count is zero, each once. -/
structure Zeros (h : Heap) (pending : List Addr) : Prop where
  iff : ∀ p, p ∈ pending ↔ ∃ ss, h.cells p = some ⟨.counted 0, ss⟩
  nodup : pending.Nodup

theorem Valid.zeros (v : Valid h rs) : Zeros h [] :=
  ⟨fun p => by simpa using fun ss => v.positive p ss, List.nodup_nil⟩

theorem Exact.valid (e : Exact h rs) (z : Zeros h []) : Valid h rs :=
  ⟨e, fun p ss hp => by simpa using (z.iff p).mpr ⟨ss, hp⟩⟩

/-- `release` of one owned reference, with the work list. -/
theorem release_zeros (e : Exact h (p :: rs)) (z : Zeros h pending) :
    ∃ h' dead, release h p = some (h', dead) ∧ Exact h' rs ∧ SameShape h h' ∧
      Zeros h' (if dead then p :: pending else pending) := by
  obtain ⟨h', dead, hr, e', s, other, pos, hd⟩ := release_ok e
  refine ⟨h', dead, hr, e', s, ?_⟩
  have fresh : p ∉ pending := fun hp => by
    obtain ⟨ss, hs⟩ := (z.iff p).mp hp; exact pos ss hs
  have rest : ∀ q, q ≠ p → (q ∈ pending ↔ ∃ ss, h'.cells q = some ⟨.counted 0, ss⟩) := by
    intro q ne; rw [other q ne]; exact z.iff q
  cases dead with
  | true =>
    refine ⟨fun q => ?_, List.nodup_cons.mpr ⟨fresh, z.nodup⟩⟩
    by_cases eq : q = p
    · subst eq; simpa using hd.mp rfl
    · simpa [eq] using rest q eq
  | false =>
    refine ⟨fun q => ?_, z.nodup⟩
    by_cases eq : q = p
    · subst eq
      exact ⟨fun hq => absurd hq fresh, fun hq => absurd (hd.mpr hq) (by simp)⟩
    · exact rest q eq

theorem releaseSlots_ok : ∀ (ss : List Slot) {h pending}, Exact h (targets ss ++ rs) →
    Zeros h pending → .junk ∉ ss →
    ∃ h' pending', releaseSlots h ss pending = some (h', pending') ∧ Exact h' rs ∧
      Zeros h' pending' ∧ SameShape h h'
  | [], h, pending, e, z, _ => ⟨h, pending, rfl, e, z, .refl h⟩
  | s :: ss, h, pending, e, z, nj => by
    have nj' : .junk ∉ ss := fun hm => nj (by simp [hm])
    match s, e, nj with
    | .word, e, _ => exact releaseSlots_ok ss (h := h) e z nj'
    | .hole, e, _ => exact releaseSlots_ok ss (h := h) e z nj'
    | .junk, _, nj => exact absurd (by simp) nj
    | .ref p, e, _ =>
      obtain ⟨h1, dead, hr, e1, s1, z1⟩ := release_zeros (rs := targets ss ++ rs) e z
      obtain ⟨h2, w2, h2r, e2, z2, s2⟩ := releaseSlots_ok ss e1 z1 nj'
      exact ⟨h2, w2, by simp [releaseSlots, hr, h2r], e2, z2, s1.trans s2⟩

/-- The number of cells not yet freed. -/
def size (h : Heap) : Nat := sumTo h.next fun p => if (h.cells p).isSome then 1 else 0

theorem SameShape.size (s : SameShape h h') : size h' = size h := by
  simp only [Runtime.size, s.next]
  refine sumTo_congr fun p _ => ?_
  have := congrArg Option.isSome (s.cells p)
  simp only [Option.isSome_map] at this
  rw [this]

theorem size_put {c : Cell} (hp : p < h.next) (hc : h.cells p = some c) :
    size (h.put p none) + 1 = size h := by
  have := sumTo_update (f := fun p => if (h.cells p).isSome then 1 else 0)
    (g := fun r => if ((h.put p none).cells r).isSome then 1 else 0) hp
    (fun i hi => by simp only [put_other hi])
  simp only [put_same, hc, Option.isSome_none, Option.isSome_some, ite_true] at this
  exact this

theorem size_le (h : Heap) : size h ≤ h.next := by
  have : ∀ n, sumTo n (fun p => if (h.cells p).isSome then 1 else 0) ≤ n := by
    intro n
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => simp only [sumTo]; split <;> omega
  exact this _

/-- `free_cell` ends, frees every cell whose count reached zero, and never reads an unwritten slot. -/
theorem sweep_ok (sub : ∀ p ∈ kept, p ∈ rs) : ∀ fuel {h pending}, Exact h rs → Zeros h pending →
    JunkHeld h kept → size h ≤ fuel →
    ∃ h', sweep fuel h pending = some h' ∧ Valid h' rs ∧ JunkHeld h' kept ∧ Shrinks h h'
  | fuel, h, [], e, z, j, _ => ⟨h, by cases fuel <;> rfl, e.valid z, j, .refl h⟩
  | fuel, h, p :: pending, e, z, j, le => by
    obtain ⟨ss, hp⟩ := (z.iff p).mp (by simp)
    have lt := e.fresh p _ hp
    have zero := (e.counts p 0 ss hp).symm
    have sz := size_put lt hp
    match fuel, le with
    | 0, le => omega
    | fuel + 1, le =>
      have nj : .junk ∉ ss := fun hm => (j p _ hp hm).referenced e sub zero
      have z1 : Zeros (h.put p none) pending := by
        have nd := List.nodup_cons.mp z.nodup
        refine ⟨fun q => ?_, nd.2⟩
        by_cases eq : q = p
        · subst eq; simpa [put_same] using nd.1
        · rw [put_other eq, ← z.iff q]; simp [eq]
      have j1 : JunkHeld (h.put p none) kept := by
        intro q c hq hm
        obtain ⟨d, hd, hs, _⟩ := put_none_shrinks.cells q c hq
        exact (j q d hd (hs ▸ hm)).unlink e sub zero
      obtain ⟨h2, w2, hr, e2, z2, s2⟩ := releaseSlots_ok ss (e.unlink hp zero) z1 nj
      obtain ⟨h3, hs, v3, j3, s3⟩ := sweep_ok sub fuel e2 z2 (j1.shape s2)
        (by have := s2.size; omega)
      exact ⟨h3, by simp [sweep, hp, hr, hs], v3, j3,
        (put_none_shrinks.trans s2.shrinks).trans s3⟩

/-- `fx_drop` of an owned reference. -/
theorem drop_ok (v : Valid h (p :: rs)) (j : JunkHeld h kept) (sub : ∀ p ∈ kept, p ∈ rs) :
    ∃ h', drop h p = some h' ∧ Valid h' rs ∧ JunkHeld h' kept ∧ Shrinks h h' := by
  obtain ⟨h1, dead, hr, e1, s1, z1⟩ := release_zeros v.toExact v.zeros
  cases dead with
  | false => exact ⟨h1, by simp [drop, hr], e1.valid z1, j.shape s1, s1.shrinks⟩
  | true =>
    obtain ⟨h2, hs, v2, j2, s2⟩ := sweep_ok sub h.next e1 z1 (j.shape s1)
      (by rw [s1.size]; exact size_le h)
    exact ⟨h2, by simpa [drop, hr] using hs, v2, j2, s1.shrinks.trans s2⟩

/-- `drop_children_but`, on references the caller took over from the cell. -/
theorem dropSlots_ok (sub : ∀ p ∈ kept, p ∈ rs) : ∀ (ss : List Slot) {h},
    Valid h (targets ss ++ rs) → JunkHeld h kept → .junk ∉ ss →
    ∃ h', dropSlots h ss = some h' ∧ Valid h' rs ∧ JunkHeld h' kept ∧ Shrinks h h'
  | [], h, v, j, _ => ⟨h, rfl, v, j, .refl h⟩
  | s :: ss, h, v, j, nj => by
    have nj' : .junk ∉ ss := fun hm => nj (by simp [hm])
    match s, v, nj with
    | .word, v, _ => exact dropSlots_ok sub ss (h := h) v j nj'
    | .hole, v, _ => exact dropSlots_ok sub ss (h := h) v j nj'
    | .junk, _, nj => exact absurd (by simp) nj
    | .ref p, v, _ =>
      obtain ⟨h1, hd, v1, j1, s1⟩ := drop_ok (rs := targets ss ++ rs) v j
        fun q hq => List.mem_append_right _ (sub q hq)
      obtain ⟨h2, hs, v2, j2, s2⟩ := dropSlots_ok sub ss v1 j1 nj'
      exact ⟨h2, by simp [dropSlots, hd, hs], v2, j2, s1.trans s2⟩

/-- `dup_moved`: one more owner for each moved field. -/
theorem dupSlots_ok : ∀ (ss : List Slot) {h rs}, Valid h rs →
    (∀ s ∈ ss, ∃ p c, s = .ref p ∧ h.cells p = some c) →
    ∃ h', dupSlots h ss = some h' ∧ Valid h' (targets ss ++ rs) ∧ SameShape h h'
  | [], h, _, v, _ => ⟨h, rfl, v, .refl h⟩
  | s :: ss, h, rs, v, live => by
    obtain ⟨p, c, rfl, hc⟩ := live s (by simp)
    obtain ⟨h1, hd, v1, s1⟩ := dup_ok v ⟨c, hc⟩
    obtain ⟨h2, hs, v2, s2⟩ := dupSlots_ok ss v1 fun s hs => by
      obtain ⟨q, d, rfl, hq⟩ := live s (by simp [hs])
      obtain ⟨d', hd', _⟩ := s1.get hq
      exact ⟨q, d', rfl, hd'⟩
    refine ⟨h2, by simp [dupSlots, hd, hs], v2.congr fun q => ?_, s1.trans s2⟩
    simp only [targets, List.filterMap_cons, Slot.target, List.count_append, List.count_cons]
    omega

end Fixed.Memory.Runtime
