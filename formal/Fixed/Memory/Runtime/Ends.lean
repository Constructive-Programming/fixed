import Fixed.Memory.Runtime.Cells

/- The end of a large array, or of any dead cells, in lanes (`elements_end` in `fixed_rt.c`,
   spec/memory_management.md Rule PR7.3.b).

   Each lane has dead cells of its own. It takes a reference out of one of them only where the cell
   it names has count 1, which makes that cell dead and the lane's; it frees a dead cell that has no
   reference left. A reference to a cell of a higher count stays where it is. Whatever the order of
   the lanes' steps, the counts stay exact (`EndStep.ok`), no two lanes want the same reference
   (`once`), and the thread that waited for them frees the rest as `free_cell` would (`ends_ok`).

   The array itself is dead too, and each lane has its own positions of it. Which lane takes a step is
   not in the model: that none can take one of another's is what `once` says. -/
namespace Fixed.Memory.Runtime

/-- One step of any lane, on the heap and the dead cells of all lanes. -/
inductive EndStep : Heap → List Addr → Heap → List Addr → Prop where
  /-- `end_take`: slot `i` of the dead `p` has the only reference to `q`. -/
  | take {h dead p q i ss ts} : p ∈ dead → h.cells p = some ⟨.counted 0, ss⟩ → ss[i]? = some (.ref q) →
      h.cells q = some ⟨.counted 1, ts⟩ →
      EndStep h dead ((h.put p (some ⟨.counted 0, ss.set i .hole⟩)).put q (some ⟨.counted 0, ts⟩)) (q :: dead)
  /-- `block_free`, once a dead cell has no reference. -/
  | free {h dead p ss} : p ∈ dead → h.cells p = some ⟨.counted 0, ss⟩ → targets ss = [] →
      EndStep h dead (h.put p none) (dead.erase p)

inductive EndSteps : Heap → List Addr → Heap → List Addr → Prop where
  | refl {h dead} : EndSteps h dead h dead
  | step {h dead g d h' dead'} : EndSteps h dead g d → EndStep g d h' dead' → EndSteps h dead h' dead'

variable {h h' : Heap} {p p' q : Addr} {i i' : Nat} {rs dead dead' : List Addr}

/-- The reference in a slot, given to whoever takes it out. -/
theorem Exact.take {k : Count} {ss : List Slot} (e : Exact h rs) (hp : h.cells p = some ⟨k, ss⟩)
    (hi : ss[i]? = some (.ref q)) : Exact (h.put p (some ⟨k, ss.set i .hole⟩)) (q :: rs) := by
  have lt : i < ss.length := (List.getElem?_eq_some_iff.mp hi).1
  have cnt : ∀ r, (targets ss).count r = (targets (ss.set i .hole)).count r + if q = r then 1 else 0 := by
    intro r
    have := set_targets_count (v := q) (q := r) (ss.set i .hole) i ⟨.hole, by simp [lt], rfl⟩
    have back : ss.set i (.ref q) = ss := by
      obtain ⟨_, hg⟩ := List.getElem?_eq_some_iff.mp hi
      rw [← hg, List.set_getElem_self]
    rwa [List.set_set, back] at this
  have less : ∀ r ∈ targets (ss.set i .hole), r ∈ targets ss := fun r hr => by
    have := List.count_pos_iff.mpr hr
    exact List.count_pos_iff.mp (by have := cnt r; omega)
  have mem : q ∈ targets ss := List.count_pos_iff.mp (by have := cnt q; simp at this; omega)
  have refs : ∀ r, references (h.put p (some ⟨k, ss.set i .hole⟩)) (q :: rs) r = references h rs r := by
    intro r
    have := edges_put (c := some ⟨k, ss.set i .hole⟩) (q := r) (e.fresh p _ hp)
    simp only [hp, out, Option.elim_some] at this
    have := cnt r
    simp only [references, List.count_cons, beq_iff_eq]; omega
  have get : ∀ r d, (h.put p (some ⟨k, ss.set i .hole⟩)).cells r = some d →
      ∃ c, h.cells r = some c ∧ c.count = d.count ∧ ∀ t ∈ targets d.slots, t ∈ targets c.slots := by
    intro r d hr
    by_cases eq : r = p
    · subst eq; rw [put_same] at hr; cases hr; exact ⟨_, hp, rfl, less⟩
    · rw [put_other eq] at hr; exact ⟨d, hr, rfl, fun _ => id⟩
  have still : ∀ r c, h.cells r = some c →
      ∃ d, (h.put p (some ⟨k, ss.set i .hole⟩)).cells r = some d ∧ d.count = c.count := by
    intro r c hr
    by_cases eq : r = p
    · subst eq; rw [hp] at hr; cases hr; exact ⟨_, put_same, rfl⟩
    · exact ⟨c, by rw [put_other eq]; exact hr, rfl⟩
  constructor
  · intro r d hr; obtain ⟨c, hc, _⟩ := get r d hr; exact e.fresh r c hc
  · intro r n ts hr
    obtain ⟨⟨c, us⟩, hc, hk, _⟩ := get r _ hr
    cases hk; rw [refs]; exact e.counts r n us hc
  · intro r hr
    have : ∃ c, h.cells r = some c := by
      rcases List.mem_cons.mp hr with rfl | hr
      · obtain ⟨d, hd, _⟩ := e.points p _ hp _ mem; exact ⟨d, hd⟩
      · exact e.live r hr
    obtain ⟨c, hc⟩ := this
    obtain ⟨d, hd, _⟩ := still r c hc
    exact ⟨d, hd⟩
  · intro r d hr t ht
    obtain ⟨c, hc, hk, sub⟩ := get r d hr
    obtain ⟨u, hu, hm⟩ := e.points r c hc t (sub t ht)
    obtain ⟨v, hv, hk'⟩ := still t u hu
    exact ⟨v, hv, by rw [← hk, hk']; exact hm⟩

/-- The heap has no unwritten slot: the builders that leave one are done before a drop (`Holes.lean`). -/
def Written (h : Heap) : Prop := ∀ p c, h.cells p = some c → .junk ∉ c.slots

/-- What every step keeps: exact counts, and the dead cells are those of count zero. -/
theorem EndStep.ok (s : EndStep h dead h' dead') (e : Exact h rs) (z : Zeros h dead) (w : Written h) :
    Exact h' rs ∧ Zeros h' dead' ∧ Written h' := by
  cases s with
  | @take p q i ss ts hd hp hi hq =>
    have ne : q ≠ p := by rintro rfl; rw [hp] at hq; cases hq
    have hq1 : (h.put p (some ⟨.counted 0, ss.set i .hole⟩)).cells q = some ⟨.counted 1, ts⟩ := by
      rw [put_other ne]; exact hq
    have z1 : Zeros (h.put p (some ⟨.counted 0, ss.set i .hole⟩)) dead := by
      refine ⟨fun r => ?_, z.nodup⟩
      by_cases eq : r = p
      · subst eq; simp [put_same, hd]
      · rw [put_other eq]; exact z.iff r
    obtain ⟨g, gone, hr, e2, _, z2⟩ := release_zeros (e.take hp hi) z1
    simp only [release, hq1, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨e2, z2, fun r c hr => ?_⟩
    by_cases er : r = q
    · subst er; rw [put_same] at hr; cases hr; exact w _ ⟨.counted 1, ts⟩ hq
    · rw [put_other er] at hr
      by_cases eq : r = p
      · subst eq; rw [put_same] at hr; cases hr
        intro hm
        rcases List.mem_or_eq_of_mem_set hm with hm | hm
        · exact w _ _ hp hm
        · cases hm
      · rw [put_other eq] at hr; exact w _ _ hr
  | @free p ss hd hp ht =>
    have e1 := e.unlink hp (e.counts p 0 ss hp).symm
    simp only [ht, List.nil_append] at e1
    refine ⟨e1, ⟨fun r => ?_, z.nodup.erase p⟩, fun r c hr => ?_⟩
    · rw [z.nodup.mem_erase_iff]
      by_cases eq : r = p
      · subst eq; simp [put_same]
      · rw [put_other eq, ← z.iff r]; simp [eq]
    · by_cases eq : r = p
      · subst eq; simp [put_same] at hr
      · rw [put_other eq] at hr; exact w _ _ hr

theorem EndSteps.ok (s : EndSteps h dead h' dead') (e : Exact h rs) (z : Zeros h dead) (w : Written h) :
    Exact h' rs ∧ Zeros h' dead' ∧ Written h' := by
  induction s with
  | refl => exact ⟨e, z, w⟩
  | step _ s ih => obtain ⟨e, z, w⟩ := ih; exact s.ok e z w

/-- Whatever the lanes did, in whatever order, the thread that waited for them frees what is left
    with `free_cell`'s loop, and then every count is right again. -/
theorem ends_ok (s : EndSteps h dead h' dead') (e : Exact h rs) (z : Zeros h dead) (w : Written h) :
    ∃ g, sweep h'.next h' dead' = some g ∧ Valid g rs := by
  obtain ⟨e, z, w⟩ := s.ok e z w
  obtain ⟨g, hs, v, _⟩ := sweep_ok (kept := []) (by simp) h'.next e z
    (fun p c hp hm => absurd hm (w p c hp)) (size_le h')
  exact ⟨g, hs, v⟩

/-- A cell of count 1 that a slot names is named by that slot only, and by no owner. So the lane
    that has the slot is the only one that reads or writes the count: the others leave a cell of a
    higher count alone, and none has another reference to this one. -/
theorem once {c d : Cell} {ts : List Slot} (e : Exact h rs) (hp : h.cells p = some c) (hi : c.slots[i]? = some (.ref q))
    (hp' : h.cells p' = some d) (hi' : d.slots[i']? = some (.ref q)) (hq : h.cells q = some ⟨.counted 1, ts⟩) :
    p = p' ∧ i = i' ∧ q ∉ rs := by
  have one := e.counts q 1 ts hq
  obtain ⟨k, ss⟩ := c
  have e1 := e.take hp hi
  by_cases same : p = p' ∧ i = i'
  · refine ⟨same.1, same.2, fun hr => ?_⟩
    have := List.count_pos_iff.mpr hr
    have := out_pos hp (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hi, rfl⟩)
    have := le_sumTo (f := fun r => out (h.cells r) q) (e.fresh p _ hp)
    simp only [references, edges] at one
    omega
  · exfalso
    have other : ∃ d', (h.put p (some ⟨k, ss.set i .hole⟩)).cells p' = some d' ∧ d'.slots[i']? = some (.ref q) := by
      by_cases eq : p' = p
      · subst eq
        rw [hp] at hp'; cases hp'
        exact ⟨_, put_same, by
          have : i ≠ i' := fun h => same ⟨rfl, h⟩
          simpa [List.getElem?_set, this] using hi'⟩
      · exact ⟨d, by rw [put_other eq]; exact hp', hi'⟩
    obtain ⟨d', hd', hs'⟩ := other
    have := out_pos hd' (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hs', rfl⟩)
    have le : out ((h.put p (some ⟨k, ss.set i .hole⟩)).cells p') q ≤ edges (h.put p (some ⟨k, ss.set i .hole⟩)) q :=
      le_sumTo (f := fun r => out ((h.put p (some ⟨k, ss.set i .hole⟩)).cells r) q) (e1.fresh p' _ hd')
    have ne := Decidable.em (q ≠ p)
    have two : references (h.put p (some ⟨k, ss.set i .hole⟩)) (q :: rs) q = 1 := by
      rcases ne with ne | ne
      · exact (e1.counts q 1 ts (by rw [put_other ne]; exact hq)).symm
      · obtain rfl := Decidable.not_not.mp ne
        rw [hp] at hq; cases hq; exact (e1.counts q 1 _ put_same).symm
    simp only [references, List.count_cons_self] at two
    omega

/-! ## A run

    Array 3 has four strings: 0 and 1 are its own, 2 is in it twice. Two lanes free 0 and 1, in turns,
    and leave 2, which the caller then frees with the array. -/

def ended : Heap :=
  ⟨4, fun p => match p with
    | 0 | 1 => some ⟨.counted 1, [.word]⟩
    | 2 => some ⟨.counted 2, [.word]⟩
    | 3 => some ⟨.counted 0, [.ref 0, .ref 2, .ref 1, .ref 2]⟩
    | _ => none⟩

example : ∃ h, EndSteps ended [3] h [3] ∧ (sweep h.next h [3]).map (fun g => [0, 1, 2, 3].map fun p => (g.cells p).isSome)
    = some [false, false, false, false] :=
  ⟨_, .step (.step (.step (.step .refl
      (.take (p := 3) (i := 0) (q := 0) (by simp) rfl rfl rfl))
      (.take (p := 3) (i := 2) (q := 1) (by simp) rfl rfl rfl))
      (.free (p := 0) (by simp) rfl rfl))
      (.free (p := 1) (by simp) rfl rfl), by decide⟩

end Fixed.Memory.Runtime
