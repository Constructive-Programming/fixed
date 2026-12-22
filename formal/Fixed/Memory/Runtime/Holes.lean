import Fixed.Memory.Runtime.Cells

/- Holes (MM7.1) and what they allow: a cell older than its children, a list built front to back, a
   tree built node first, a cell rebuilt in place. A builder holds the cell with the hole through a
   chain of cells of count 1, so a fill makes no cycle, and a heap without cycles leaks nothing. -/
namespace Fixed.Memory.Runtime

/-- The builder's hold on `p`: from an owned reference to `head`, through cells nothing else holds. -/
inductive Chain (h : Heap) (rs : List Addr) (head : Addr) : Addr → Prop where
  | head {ss} : head ∈ rs → h.cells head = some ⟨.counted 1, ss⟩ → Chain h rs head head
  | next {p q ss ss'} : Chain h rs head p → h.cells p = some ⟨.counted 1, ss⟩ → q ∈ targets ss →
      h.cells q = some ⟨.counted 1, ss'⟩ → Chain h rs head q

variable {h h' : Heap} {p q v head : Addr} {rs : List Addr} {ss : List Slot} {k : Count}

theorem Chain.held (c : Chain h rs head p) : Held h rs p := by
  induction c with
  | head hm _ => exact .root hm
  | next _ hp hq _ ih => exact .field ih hp hq

theorem Chain.one (c : Chain h rs head p) : ∃ ss, h.cells p = some ⟨.counted 1, ss⟩ := by
  cases c with
  | head _ hp => exact ⟨_, hp⟩
  | next _ _ _ hq => exact ⟨_, hq⟩

/-- No other owned value reaches a cell under construction. -/
theorem Chain.unreached (val : Valid h (v :: rs)) (c : Chain h rs head p) : ¬ Held h [v] p := by
  have edge : ∀ {r c q}, h.cells r = some c → q ∈ targets c.slots → 0 < edges h q := by
    intro r c q hr hq
    have h1 := out_pos hr hq
    have h2 := le_sumTo (f := fun u => out (h.cells u) q) (val.fresh r c hr)
    simp only [edges]; omega
  induction c with
  | head hm hp =>
    have one := val.counts _ _ _ hp
    have hr := List.count_pos_iff.mpr hm
    simp only [references, List.count_cons] at one
    intro hv
    cases hv with
    | root he => simp at he; subst he; simp at one; omega
    | field _ hc hq => have := edge hc hq; omega
  | @next r q sr sq chain hr hq hc ih =>
    have one := val.counts _ _ _ hc
    simp only [references, List.count_cons] at one
    intro hv
    cases hv with
    | root he => simp at he; subst he; simp at one; have := edge hr hq; omega
    | @field u _ d hu hd hm =>
      by_cases e : u = r
      · subst e; exact ih hu
      · have h1 := out_pos hr hq
        have h2 := out_pos hd hm
        have h3 := add_le_sumTo (f := fun w => out (h.cells w) q) (val.fresh _ _ hr)
          (val.fresh _ _ hd) (Ne.symm e)
        simp only [edges] at one; omega

/-- A drop on the way out of an abort: with a marker in every hole, the builder gives up its first
    cell and everything it built is released, holes skipped. -/
theorem abort_drop_ok (val : Valid h (head :: rs)) (marked : ∀ p c, h.cells p = some c → .junk ∉ c.slots) :
    ∃ h', drop h head = some h' ∧ Valid h' rs := by
  obtain ⟨h', hd, v, _⟩ := drop_ok (kept := []) val
    (fun p c hp hm => absurd hm (marked p c hp)) (by simp)
  exact ⟨h', hd, v⟩

/-- Without markers, every drop but the builder's own is still safe: the unwritten slots lie on
    cells the builder holds. A function that cannot abort makes no other drop (`Total.lean`). -/
theorem unmarked_drop_ok (val : Valid h (p :: rs))
    (built : ∀ q c, h.cells q = some c → .junk ∈ c.slots → ∃ head, Chain h rs head q) :
    ∃ h', drop h p = some h' ∧ Valid h' rs ∧ Shrinks h h' := by
  obtain ⟨h', hd, v, _, s⟩ := drop_ok (kept := rs) val
    (fun q c hq hm => (built q c hq hm).elim fun _ c => c.held) (fun _ h => h)
  exact ⟨h', hd, v, s⟩

/-- No cell reaches itself: ranks fall along every field. -/
def Acyclic (h : Heap) : Prop :=
  ∃ rank : Addr → Nat, ∀ p c, h.cells p = some c → ∀ q ∈ targets c.slots, rank q < rank p

theorem empty_acyclic : Acyclic .empty := ⟨fun _ => 0, by simp [Heap.empty]⟩

theorem Thins.acyclic (t : Thins h h') : Acyclic h → Acyclic h'
  | ⟨rank, hr⟩ => ⟨rank, fun p c hp q hq => by
      obtain ⟨d, hd, hs, _⟩ := t.cells p c hp; exact hr p d hd q (hs q hq)⟩

/-- Writing the fields of a cell that none of them reaches makes no cycle. -/
theorem Acyclic.put (a : Acyclic h) (fits : ∀ q ∈ targets ss, ¬ Held h [q] p) :
    Acyclic (h.put p (some ⟨k, ss⟩)) := by
  classical
  obtain ⟨rank, hr⟩ := a
  let up := sumTo ((targets ss).foldr max 0 + 1) rank
  have bound : ∀ q ∈ targets ss, rank q ≤ up := fun q hq => by
    refine le_sumTo (f := rank) (Nat.lt_succ_of_le ?_)
    revert hq
    induction targets ss with
    | nil => simp
    | cons a l ih =>
      intro hq; simp only [List.foldr_cons]
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hq) (Nat.le_max_right _ _)
  refine ⟨fun q => if Held h [q] p then rank q + up + 1 else rank q, fun q c hq r hm => ?_⟩
  by_cases e : q = p
  · subst e; rw [put_same] at hq; cases hq
    have self : Held h [q] q := .root (by simp)
    simp only [self, ite_true, fits r hm, ite_false]
    have := bound r hm; omega
  · rw [put_other e] at hq
    have lt := hr q c hq r hm
    have lift : ∀ x, Held h [r] x → Held h [q] x := fun x hx => by
      induction hx with
      | root hx => simp at hx; subst hx; exact .field (.root (by simp)) hq hm
      | field _ hc hx ih => exact .field ih hc hx
    by_cases hx : Held h [r] p
    · simp only [hx, lift p hx, ite_true]; omega
    · simp only [hx, ite_false]; split <;> omega

theorem alloc_acyclic (e : Exact h rs) (a : Acyclic h) (fits : Fits h k.kind ss) :
    Acyclic (alloc h k ss) := by
  have none : h.cells h.next = none := by
    cases hc : h.cells h.next with
    | none => rfl
    | some c => exact absurd (e.fresh _ c hc) (Nat.lt_irrefl _)
  have noEdge := (e.unreferenced e.next_unreferenced).2
  obtain ⟨rank, hr⟩ := a.put (p := h.next) (k := k) (ss := ss) fun q hq hx => by
    cases hx with
    | root he => simp at he; subst he; obtain ⟨d, hd, _⟩ := fits _ hq; simp [none] at hd
    | field _ hc hm => exact noEdge _ _ hc hm
  exact ⟨rank, hr⟩

/-- `fx_fill` ties no cycle where the value does not reach the cell. For a heap cell under
    construction that follows from the counts (`Chain.unreached`). -/
theorem fill_acyclic (a : Acyclic h) (hp : h.cells p = some ⟨k, ss⟩) (free : ¬ Held h [v] p)
    (hf : fill h p i v = some h') : Acyclic h' := by
  simp only [fill, hp] at hf
  split at hf
  · cases hf
    obtain ⟨rank, hr⟩ := a
    have old : Acyclic h := ⟨rank, hr⟩
    refine old.put fun q hq hx => ?_
    by_cases e : q = v
    · subst e; exact free hx
    · have hm : q ∈ targets ss := by
        obtain ⟨s, hs, ht⟩ := List.mem_filterMap.mp hq
        rcases List.mem_or_eq_of_mem_set hs with hs | rfl
        · exact List.mem_filterMap.mpr ⟨s, hs, ht⟩
        · simp [Slot.target] at ht; exact absurd ht.symm e
      have falls : ∀ x, Held h [q] x → rank x ≤ rank q := fun x hx => by
        induction hx with
        | root he => simp at he; subst he; exact Nat.le_refl _
        | field _ hc hm ih => have := hr _ _ hc _ hm; omega
      have := falls p hx
      have := hr p _ hp q hm
      omega
  · cases hf

/-- `fx_alloc_at`: nothing but its owner refers to a token, so its new fields do not reach it. -/
theorem allocAt_acyclic (val : Valid h (p :: (targets ss ++ rs))) (a : Acyclic h)
    (hf : allocAt h p ss = some h') : Acyclic h' := by
  simp only [allocAt] at hf
  split at hf
  · next old hp =>
    split at hf
    · cases hf
      have := (exclusive_iff val hp).mp rfl
      refine a.put fun q hq hx => ?_
      cases hx with
      | root he => simp at he; subst he; exact this.1 (List.mem_append_left _ hq)
      | field _ hc hm => exact this.2 _ _ hc hm
    · cases hf
  · cases hf

/-- Nothing leaks: once the program owns no counted cell, no counted cell is left (the
    garbage-freedom of Perceus, for the heap as a whole). -/
theorem no_leak (val : Valid h rs) (a : Acyclic h)
    (idle : ∀ p ∈ rs, ∀ n ss, h.cells p ≠ some ⟨.counted n, ss⟩) :
    ∀ p n ss, h.cells p ≠ some ⟨.counted n, ss⟩ := by
  obtain ⟨rank, hr⟩ := a
  have up : ∀ p n ss, h.cells p = some ⟨.counted n, ss⟩ →
      ∃ q m ss', h.cells q = some ⟨.counted m, ss'⟩ ∧ rank p < rank q := by
    intro p n ss hp
    have cnt := val.counts p n ss hp
    have pos : n ≠ 0 := by rintro rfl; exact val.positive p ss hp
    have noRoot : rs.count p = 0 := List.count_eq_zero.mpr fun hm => idle p hm n ss hp
    obtain ⟨q, _, hq⟩ := sumTo_pos (n := h.next) (f := fun q => out (h.cells q) p)
      (by simp only [references, edges] at cnt; omega)
    cases hc : h.cells q with
    | none => simp [out, hc] at hq
    | some c =>
      simp only [out, hc, Option.elim_some] at hq
      have hm := List.count_pos_iff.mp hq
      obtain ⟨d, hd, hk⟩ := val.points q c hc p hm
      rw [hp] at hd; cases hd
      obtain ⟨k, ss'⟩ := c
      cases k with
      | counted m => exact ⟨q, m, ss', hc, hr q _ hc p hm⟩
      | static => simp [Count.kind, Kind.mayPoint] at hk
      | frame s => simp [Count.kind, Kind.mayPoint] at hk
  intro p n ss hp
  have climb : ∀ b, ∃ q m ss', h.cells q = some ⟨.counted m, ss'⟩ ∧ b ≤ rank q := by
    intro b
    induction b with
    | zero => exact ⟨p, n, ss, hp, Nat.zero_le _⟩
    | succ b ih =>
      obtain ⟨q, m, s, hq, hb⟩ := ih
      obtain ⟨r, m', s', hr', hlt⟩ := up q m s hq
      exact ⟨r, m', s', hr', by omega⟩
  obtain ⟨q, m, s, hq, hb⟩ := climb (sumTo h.next rank + 1)
  have := le_sumTo (f := rank) (val.fresh q _ hq)
  omega

end Fixed.Memory.Runtime
