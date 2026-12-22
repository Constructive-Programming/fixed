import Fixed.Memory.Runtime.Model

/- What the counts mean. `roots` are the references the program owns: a variable that owns a value, a
   reuse token, a reference on its way into a cell. Everything is a multiset, so only
   `List.count` matters. No clause orders addresses: a cell may point to an older or a younger one. -/
namespace Fixed.Memory.Runtime

variable {h h' g : Heap} {p q : Addr} {c d : Option Cell} {rs rs' : List Addr}

/-- The sum of `f` below `n`. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_congr {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) : sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]
    rw [ih fun i hi => h i (by omega), h n (by omega)]

theorem sumTo_mono {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) : sumTo n f ≤ sumTo n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ih fun i hi => h i (by omega)
    have := h n (by omega)
    simp only [sumTo]; omega

theorem le_sumTo (h : i < n) : f i ≤ sumTo n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumTo]
    by_cases e : i = n
    · subst e; omega
    · have := ih (by omega); omega

theorem add_le_sumTo (hi : i < n) (hj : j < n) (ne : i ≠ j) : f i + f j ≤ sumTo n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumTo]
    by_cases ei : i = n
    · subst ei; have := le_sumTo (f := f) (show j < i by omega); omega
    · by_cases ej : j = n
      · subst ej; have := le_sumTo (f := f) (show i < j by omega); omega
      · have := ih (by omega) (by omega); omega

theorem sumTo_update {f g : Nat → Nat} {p : Nat} (h : p < n) (same : ∀ i, i ≠ p → g i = f i) :
    sumTo n g + f p = sumTo n f + g p := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumTo]
    by_cases e : p = n
    · subst e
      rw [sumTo_congr fun i hi => same i (by omega)]; omega
    · have := ih (by omega)
      have := same n (by omega)
      omega

theorem sumTo_pos (h : 0 < sumTo n f) : ∃ i, i < n ∧ 0 < f i := by
  induction n with
  | zero => simp [sumTo] at h
  | succ n ih =>
    simp only [sumTo] at h
    by_cases e : 0 < f n
    · exact ⟨n, by omega, e⟩
    · obtain ⟨i, hi, hf⟩ := ih (by omega)
      exact ⟨i, by omega, hf⟩

/-- How often a cell refers to `q`. -/
def out (c : Option Cell) (q : Addr) : Nat := c.elim 0 fun c => (targets c.slots).count q

/-- How often the cells of `h` refer to `q`. -/
def edges (h : Heap) (q : Addr) : Nat := sumTo h.next fun p => out (h.cells p) q

def references (h : Heap) (roots : List Addr) (q : Addr) : Nat := roots.count q + edges h q

/-- The class of a cell, without its count. -/
inductive Kind where
  | heap | static | frame (scope : Nat)
  deriving DecidableEq, Repr

def Count.kind : Count → Kind
  | .counted _ => .heap
  | .static => .static
  | .frame s => .frame s

/-- Which cell may point to which (Rule MM4.1, as `Frames.scala` restricts it: a frame cell holds
    frame and static cells only, so a reset owes no drop). -/
def Kind.mayPoint : Kind → Kind → Prop
  | .heap, .heap | .heap, .static | .static, .static | .frame _, .static => True
  | .frame s, .frame t => t ≤ s
  | _, _ => False

instance (a b : Kind) : Decidable (a.mayPoint b) := by
  cases a <;> cases b <;> simp only [Kind.mayPoint] <;> infer_instance

/-- Every count is the number of owning references; an immortal cell's is not constrained. -/
structure Exact (h : Heap) (roots : List Addr) : Prop where
  fresh : ∀ p c, h.cells p = some c → p < h.next
  counts : ∀ p n ss, h.cells p = some ⟨.counted n, ss⟩ → n = references h roots p
  live : ∀ p ∈ roots, ∃ c, h.cells p = some c
  points : ∀ p c, h.cells p = some c → ∀ q ∈ targets c.slots,
    ∃ d, h.cells q = some d ∧ c.count.kind.mayPoint d.count.kind

/-- Between two runtime calls no cell waits with count zero. -/
structure Valid (h : Heap) (roots : List Addr) : Prop extends Exact h roots where
  positive : ∀ p ss, h.cells p ≠ some ⟨.counted 0, ss⟩

theorem empty_valid : Valid .empty [] := by
  constructor
  · constructor <;> simp [Heap.empty]
  · simp [Heap.empty]

theorem references_congr (hc : ∀ p, rs.count p = rs'.count p) :
    references h rs q = references h rs' q := by simp [references, hc]

theorem Exact.congr (e : Exact h rs) (hc : ∀ p, rs.count p = rs'.count p) : Exact h rs' where
  fresh := e.fresh
  counts p n ss hp := (e.counts p n ss hp).trans (references_congr hc)
  live p hp := e.live p (by
    have := List.count_pos_iff.mpr hp
    exact List.count_pos_iff.mp (by have := hc p; omega))
  points := e.points

theorem Valid.congr (v : Valid h rs) (hc : ∀ p, rs.count p = rs'.count p) : Valid h rs' :=
  ⟨v.toExact.congr hc, v.positive⟩

theorem put_same : (h.put p c).cells p = c := by simp [Heap.put]

theorem put_other (ne : q ≠ p) : (h.put p c).cells q = h.cells q := by simp [Heap.put, ne]

theorem edges_put (hp : p < h.next) :
    edges (h.put p c) q + out (h.cells p) q = edges h q + out c q := by
  have := sumTo_update (f := fun p => out (h.cells p) q) (g := fun r => out ((h.put p c).cells r) q)
    hp (fun i hi => by simp [put_other hi])
  rw [put_same] at this
  exact this

theorem out_pos {d : Cell} (hc : c = some d) (hq : q ∈ targets d.slots) : 0 < out c q := by
  subst hc; exact List.count_pos_iff.mpr hq

/-- An address nothing refers to is no root and no field. -/
theorem Exact.unreferenced (e : Exact h rs) (zero : references h rs p = 0) :
    p ∉ rs ∧ ∀ q c, h.cells q = some c → p ∉ targets c.slots := by
  have hr : rs.count p = 0 := by simp only [references] at zero; omega
  refine ⟨List.count_eq_zero.mp hr, fun q c hq hm => ?_⟩
  have h1 := out_pos hq hm
  have h2 := le_sumTo (f := fun r => out (h.cells r) p) (e.fresh q c hq)
  simp only [references, edges] at zero
  omega

/-- Same cells but for the numbers in the counts. -/
structure SameShape (h h' : Heap) : Prop where
  next : h'.next = h.next
  cells : ∀ p, (h'.cells p).map (fun c => (c.count.kind, c.slots)) =
    (h.cells p).map (fun c => (c.count.kind, c.slots))

theorem SameShape.refl (h : Heap) : SameShape h h := ⟨rfl, fun _ => rfl⟩

theorem SameShape.trans (a : SameShape h g) (b : SameShape g h') : SameShape h h' :=
  ⟨b.next.trans a.next, fun p => (b.cells p).trans (a.cells p)⟩

theorem SameShape.symm (a : SameShape h g) : SameShape g h :=
  ⟨a.next.symm, fun p => (a.cells p).symm⟩

theorem SameShape.get {c : Cell} (s : SameShape h h') (hp : h.cells p = some c) :
    ∃ c', h'.cells p = some c' ∧ c'.slots = c.slots ∧ c'.count.kind = c.count.kind := by
  have := s.cells p
  rw [hp] at this
  cases hc : h'.cells p with
  | none => simp [hc] at this
  | some c' => simp [hc] at this; exact ⟨c', rfl, this.2, this.1⟩

theorem SameShape.out (s : SameShape h h') : out (h'.cells p) q = out (h.cells p) q := by
  cases hp : h.cells p with
  | none =>
    have := s.cells p
    rw [hp] at this
    cases hc : h'.cells p with
    | none => rfl
    | some _ => simp [hc] at this
  | some c =>
    obtain ⟨c', hc, hs, _⟩ := s.get hp
    simp [Runtime.out, hc, hs]

theorem SameShape.edges (s : SameShape h h') : edges h' q = edges h q := by
  simp only [Runtime.edges, s.next]
  exact sumTo_congr fun i _ => s.out

/-- Changing only the number in a count keeps the shape. -/
theorem put_count_shape (hp : h.cells p = some ⟨.counted n, ss⟩) :
    SameShape h (h.put p (some ⟨.counted m, ss⟩)) := by
  refine ⟨rfl, fun q => ?_⟩
  by_cases e : q = p
  · subst e; simp [put_same, hp, Count.kind]
  · simp [put_other e]

theorem Exact.transport (e : Exact h rs) (s : SameShape h h')
    (counts : ∀ p n ss, h'.cells p = some ⟨.counted n, ss⟩ → n = references h' rs' p)
    (live : ∀ p ∈ rs', p ∈ rs ∨ ∃ c, h.cells p = some c) : Exact h' rs' where
  fresh p c hp := by
    obtain ⟨d, hd, _⟩ := s.symm.get hp
    rw [s.next]; exact e.fresh p d hd
  counts := counts
  live p hp := by
    obtain ⟨c, hc⟩ := (live p hp).elim (e.live p) id
    obtain ⟨d, hd, _⟩ := s.get hc
    exact ⟨d, hd⟩
  points p c hp q hq := by
    obtain ⟨d, hd, hs, hk⟩ := s.symm.get hp
    obtain ⟨t, ht, hm⟩ := e.points p d hd q (hs ▸ hq)
    obtain ⟨t', ht', _, hk'⟩ := s.get ht
    exact ⟨t', ht', by rw [← hk, hk']; exact hm⟩

theorem dup_ok (v : Valid h rs) (hp : ∃ c, h.cells p = some c) :
    ∃ h', dup h p = some h' ∧ Valid h' (p :: rs) ∧ SameShape h h' := by
  obtain ⟨⟨k, ss⟩, hc⟩ := hp
  have cons : ∀ q, references h (p :: rs) q = references h rs q + if p = q then 1 else 0 := by
    intro q; simp only [references, List.count_cons, beq_iff_eq]; omega
  have keep : (∀ n, k ≠ .counted n) → Valid h (p :: rs) := by
    intro hk
    refine ⟨v.toExact.transport (.refl h) (fun q n ss' hq => ?_) ?_, v.positive⟩
    · have ne : p ≠ q := by rintro rfl; rw [hc] at hq; cases hq; exact hk n rfl
      rw [cons, ite_eq_right ne]; exact v.counts q n ss' hq
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact .inr ⟨_, hc⟩
      · exact .inl hq
  match k, hc, keep with
  | .counted 0, hc, _ => exact absurd hc (v.positive p ss)
  | .counted (n + 1), hc, _ =>
    have s := put_count_shape (m := n + 2) hc
    refine ⟨h.put p (some ⟨.counted (n + 2), ss⟩), by simp [dup, hc], ⟨?_, ?_⟩, s⟩
    · refine v.toExact.transport s (fun q m ss' hq => ?_) ?_
      · have := s.edges (q := q)
        by_cases e : q = p
        · subst e
          rw [put_same] at hq; cases hq
          have := v.counts q _ _ hc
          simp only [references, List.count_cons_self] at *; omega
        · rw [put_other e] at hq
          have := v.counts q _ _ hq
          simp only [references, List.count_cons_of_ne (Ne.symm e)] at *; omega
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact .inr ⟨_, hc⟩
        · exact .inl hq
    · intro q ss' hq
      by_cases e : q = p
      · subst e; rw [put_same] at hq; cases hq
      · rw [put_other e] at hq; exact v.positive q ss' hq
  | .static, hc, keep => exact ⟨h, by simp [dup, hc], keep (by simp), .refl h⟩
  | .frame s, hc, keep => exact ⟨h, by simp [dup, hc], keep (by simp), .refl h⟩

/-- One owned reference given up. The cell stays, with count zero if the reference was the last. -/
theorem release_ok (e : Exact h (p :: rs)) :
    ∃ h' dead, release h p = some (h', dead) ∧ Exact h' rs ∧ SameShape h h' ∧
      (∀ q, q ≠ p → h'.cells q = h.cells q) ∧
      (∀ ss, h.cells p ≠ some ⟨.counted 0, ss⟩) ∧
      (dead = true ↔ ∃ ss, h'.cells p = some ⟨.counted 0, ss⟩) := by
  obtain ⟨⟨k, ss⟩, hc⟩ := e.live p (by simp)
  have keep : (∀ n, k ≠ .counted n) → Exact h rs := by
    intro hk
    refine e.transport (.refl h) (fun q n ss' hq => ?_) fun q hq => .inl (by simp [hq])
    have ne : p ≠ q := by rintro rfl; rw [hc] at hq; cases hq; exact hk n rfl
    have := e.counts q n ss' hq
    simpa [references, List.count_cons_of_ne ne] using this
  match k, hc, keep with
  | .counted 0, hc, _ =>
    have := e.counts p _ _ hc
    simp only [references, List.count_cons_self] at this; omega
  | .counted (n + 1), hc, _ =>
    have s := put_count_shape (m := n) hc
    refine ⟨h.put p (some ⟨.counted n, ss⟩), n == 0, by simp [release, hc], ?_, s,
      fun q ne => put_other ne, by simp [hc], ?_⟩
    · refine e.transport s (fun q m ss' hq => ?_) fun q hq => .inl (by simp [hq])
      have := s.edges (q := q)
      by_cases eq : q = p
      · subst eq
        rw [put_same] at hq; cases hq
        have := e.counts q _ _ hc
        simp only [references, List.count_cons_self] at *; omega
      · rw [put_other eq] at hq
        have := e.counts q _ _ hq
        simp only [references, List.count_cons_of_ne (Ne.symm eq)] at *; omega
    · simp [put_same]
  | .static, hc, keep =>
    exact ⟨h, false, by simp [release, hc], keep (by simp), .refl h, fun _ _ => rfl, by simp [hc],
      by simp [hc]⟩
  | .frame s, hc, keep =>
    exact ⟨h, false, by simp [release, hc], keep (by simp), .refl h, fun _ _ => rfl, by simp [hc],
      by simp [hc]⟩

/-- Taking out a cell nothing refers to turns its fields into references held outside. -/
theorem Exact.unlink {c : Cell} (e : Exact h rs) (hp : h.cells p = some c) (zero : references h rs p = 0) :
    Exact (h.put p none) (targets c.slots ++ rs) := by
  obtain ⟨noRoot, noEdge⟩ := e.unreferenced zero
  have lt := e.fresh p c hp
  have get : ∀ q d, (h.put p none).cells q = some d → q ≠ p ∧ h.cells q = some d := by
    intro q d hq
    by_cases eq : q = p
    · subst eq; simp [put_same] at hq
    · exact ⟨eq, by rwa [put_other eq] at hq⟩
  have refs : ∀ q, references (h.put p none) (targets c.slots ++ rs) q = references h rs q := by
    intro q
    have := edges_put (c := none) (q := q) lt
    simp only [hp, out, Option.elim_some, Option.elim_none] at this
    simp only [references, List.count_append]; omega
  constructor
  · intro q d hq; exact e.fresh q d (get q d hq).2
  · intro q n ss hq; rw [refs]; exact e.counts q n ss (get q _ hq).2
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨d, hd, _⟩ := e.points p c hp q hq
      exact ⟨d, by rw [put_other (fun eq : q = p => noEdge p c hp (eq ▸ hq))]; exact hd⟩
    · obtain ⟨d, hd⟩ := e.live q hq
      exact ⟨d, by rw [put_other (fun eq : q = p => noRoot (eq ▸ hq))]; exact hd⟩
  · intro q d hq r hr
    obtain ⟨_, hq⟩ := get q d hq
    obtain ⟨t, ht, hm⟩ := e.points q d hq r hr
    exact ⟨t, by rw [put_other (fun eq : r = p => noEdge q d hq (eq ▸ hr))]; exact ht, hm⟩

end Fixed.Memory.Runtime
