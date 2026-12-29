import Fixed.Memory.Runtime.Flat
import Fixed.Memory.Runtime.Machine

/- Arrays whose elements hold references (`spec/compilation_model.md` Rule CM3.6, `spec/memory_management.md` Rule
   MM16.3), on the runtime heap. Such an array is a cell like any other, of as many words as its elements have: what
   `Model.lean` says of `drop` holds for it. Its header has no room for a bit for each word. It has the number of words of
   one element and that element's bits, which is enough (`array_bit`). -/
namespace Fixed.Memory.Runtime

open Fixed.Layout

variable {h : Heap} {p : Addr} {rs kept : List Addr} {v : List Slot} {vs : List (List Slot)} {s : Size} {ss : List Slot}
  {k : Count} {i q : Nat}

/-! ## The descriptor -/

/-- The map of `n` elements of size `s`. -/
def repeated (s : Size) : Nat → List Bool
  | 0 => []
  | n + 1 => s.map ++ repeated s n

/-- The words of an array have the map that the size of its elements gives. -/
theorem array_map : ∀ {vs : List (List Slot)}, (∀ v ∈ vs, Of s v) → vs.flatten.map Slot.counted = repeated s vs.length
  | [], _ => rfl
  | v :: vs, each => by
    have hv : v.map Slot.counted = s.map := each v (by simp)
    simp only [List.flatten_cons, List.map_append, List.length_cons, repeated, hv]
    rw [array_map fun v hv => each v (by simp [hv])]

/-- **One element's bits say it of every word**: word `j` of element `i` is a reference where bit `j` is set, so a drop
    needs the header alone (Rule PR3.1). -/
theorem array_bit {j : Nat} (hj : j < s.map.length) : ∀ {n i : Nat}, i < n →
    (repeated s n)[i * s.map.length + j]? = s.map[j]?
  | n + 1, 0, _ => by simp [repeated, List.getElem?_append_left hj]
  | n + 1, i + 1, hi => by
    have : (i + 1) * s.map.length + j = s.map.length + (i * s.map.length + j) := by rw [Nat.succ_mul]; omega
    rw [this, repeated, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact array_bit hj (by omega)

/-! ## A new array -/

/-- An element that is not there yet: null where a reference will be. -/
def blank (s : Size) : List Slot := s.map.map fun counted => if counted then .hole else .word

theorem blank_of : Of s (blank s) := by
  simp only [Of, blank, List.map_map]
  conv => rhs; rw [← List.map_id s.map]
  congr 1
  funext b
  cases b <;> rfl

theorem blank_targets : targets (List.replicate n (blank s)).flatten = [] := by
  have one : targets (blank s) = [] := by
    simp only [targets, blank, List.filterMap_map, List.filterMap_eq_nil_iff]
    intro b _
    cases b <;> rfl
  rw [targets_flatten]
  simp [List.flatMap, one]

/-- **`fx_array_new` clears an array that will hold references**, so that it may be dropped before it is full: `tabulate`
    is left where its function aborts, and `abort_drop_ok` drops what it has. -/
theorem new_ok (val : Valid h rs) :
    Valid (alloc h (.counted 1) (List.replicate n (blank s)).flatten) (h.next :: rs) :=
  alloc_ok (blank_targets (s := s) (n := n) ▸ val) (.inl rfl) fun q hq => by rw [blank_targets] at hq; cases hq

/-! ## A read -/

/-- One more owner for each reference in some words `v` of a cell. -/
theorem share_part (val : Valid h (p :: rs)) (hp : h.cells p = some ⟨k, ss⟩) (sub : ∀ s ∈ v, s ∈ ss) :
    ∃ h', share h v = some h' ∧ Valid h' (targets v ++ (p :: rs)) ∧ SameShape h h' := by
  obtain ⟨h', hd, v', shape⟩ := dupSlots_ok (v.filter fun s => s.target.isSome) val fun s hs => by
    obtain ⟨hm, ht⟩ := List.mem_filter.mp hs
    cases s with
    | ref q =>
      obtain ⟨c, hc, _⟩ := val.points p _ hp q (List.mem_filterMap.mpr ⟨_, sub _ hm, rfl⟩)
      exact ⟨q, c, rfl, hc⟩
    | _ => simp [Slot.target] at ht
  exact ⟨h', hd, targets_filter v ▸ v', shape⟩

/-- **A read borrows, and a `dup` makes it owned**, as a field's read: the array stays as it is. -/
theorem read_ok (val : Valid h (p :: rs)) (hp : h.cells p = some ⟨k, vs.flatten⟩) (hv : v ∈ vs) :
    ∃ h', share h v = some h' ∧ Valid h' (targets v ++ (p :: rs)) ∧ SameShape h h' :=
  share_part val hp fun _ hs => List.mem_flatten.mpr ⟨v, hv, hs⟩

/-! ## A write -/

/-- The words that `written ss v q` replaces. -/
def replaced (ss v : List Slot) (q : Nat) : List Slot := (ss.drop q).take v.length

theorem written_count {a : Addr} (ss v : List Slot) (q : Nat) :
    (targets (written ss v q)).count a + (targets (replaced ss v q)).count a =
      (targets ss).count a + (targets v).count a := by
  have cut : ss = ss.take q ++ (replaced ss v q ++ ss.drop (q + v.length)) := by
    rw [replaced, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have := congrArg (fun l => (targets l).count a) cut
  simp only [targets, written, List.filterMap_append, List.count_append] at this ⊢
  omega

/-- `fx_array_put` at an array held alone, which `fx_array_own` gives: the words are stored, and then what was there is
    dropped, which may be null. -/
def write (h : Heap) (p : Addr) (q : Nat) (v : List Slot) : Option Heap :=
  match h.cells p with
  | some ⟨.counted 1, ss⟩ => dropSlots (h.put p (some ⟨.counted 1, written ss v q⟩)) (replaced ss v q)
  | _ => none

/-- **A write takes its value over and releases the one before it.** -/
theorem write_ok (val : Valid h (p :: (targets v ++ rs))) (j : JunkHeld h kept) (sub : ∀ p ∈ kept, p ∈ rs)
    (hp : h.cells p = some ⟨.counted 1, ss⟩) (whole : .junk ∉ v) (fits : Fits h .heap v) :
    ∃ h', write h p q v = some h' ∧ Valid h' (p :: rs) ∧ JunkHeld h' kept := by
  have sub' : ∀ p ∈ kept, p ∈ targets v ++ rs := fun q hq => List.mem_append_right _ (sub q hq)
  have nj := j.exclusive val.toExact sub' hp
  have part : ∀ a ∈ targets (written ss v q), a ∈ targets ss ∨ a ∈ targets v := fun a ha => by
    have := written_count (a := a) ss v q
    have := List.count_pos_iff.mpr ha
    rcases Nat.eq_zero_or_pos ((targets ss).count a) with e | e
    · exact .inr (List.count_pos_iff.mp (by omega))
    · exact .inl (List.count_pos_iff.mp e)
  have nj' : .junk ∉ written ss v q := by
    simp only [written, List.mem_append, not_or]
    exact ⟨fun hm => nj (List.mem_of_mem_take hm), whole, fun hm => nj (List.mem_of_mem_drop hm)⟩
  have v1 : Valid (h.put p (some ⟨.counted 1, written ss v q⟩)) (targets (replaced ss v q) ++ (p :: rs)) := by
    refine put_ok (k := .counted 1) val hp (fun a => ?_) (fun a ha => ?_) fun a ha => ?_
    · have := written_count (a := a) ss v q
      simp only [List.count_append, List.count_cons] at this ⊢; omega
    · simp only [List.mem_append, List.mem_cons] at ha
      rcases ha with ha | rfl | ha
      · obtain ⟨_, hm, ht⟩ := List.mem_filterMap.mp ha
        obtain ⟨d, hd, _⟩ := val.points p _ hp a
          (List.mem_filterMap.mpr ⟨_, List.mem_of_mem_drop (List.mem_of_mem_take hm), ht⟩)
        exact ⟨d, hd⟩
      · exact ⟨_, hp⟩
      · exact val.live a (by simp [ha])
    · rcases part a ha with ha | ha
      · exact val.points p _ hp a ha
      · exact fits a ha
  obtain ⟨h', hd, v', j', _⟩ := dropSlots_ok (kept := kept) (fun q hq => List.mem_cons_of_mem _ (sub q hq))
    (replaced ss v q) v1 (j.put val.toExact sub' hp nj')
    fun hm => nj (List.mem_of_mem_drop (List.mem_of_mem_take hm))
  exact ⟨h', by simp only [write, hp]; exact hd, v', j'⟩

/-- **An array does not come to hold itself**: it is held alone, by who writes, so the value does not reach it. Counting
    then frees every array of arrays (Rule MM1.1). -/
theorem write_acyclic (val : Valid h (p :: (targets v ++ rs))) (a : Acyclic h)
    (hp : h.cells p = some ⟨.counted 1, ss⟩) : Acyclic (h.put p (some ⟨.counted 1, written ss v q⟩)) := by
  obtain ⟨noRoot, noEdge⟩ := (exclusive_iff val hp).mp rfl
  refine a.put fun a ha held => ?_
  cases held with
  | root hm =>
    simp only [List.mem_singleton] at hm; subst hm
    have := written_count (a := p) ss v q
    have := List.count_pos_iff.mpr ha
    have := List.count_eq_zero.mpr (noEdge p _ hp)
    exact noRoot (List.mem_append_left _ (List.count_pos_iff.mp (by simp only at this; omega)))
  | field _ hc hq => exact noEdge _ _ hc hq

/-! ## A part -/

/-- **A block of words is a block of elements**: those from `lo` on, `n` of them, are cut out by their size alone. -/
theorem part_elements {w lo n : Nat} : ∀ {vs : List (List Slot)}, (∀ v ∈ vs, v.length = w) →
    (vs.flatten.drop (lo * w)).take (n * w) = ((vs.drop lo).take n).flatten := by
  have take : ∀ {n : Nat} {vs : List (List Slot)}, (∀ v ∈ vs, v.length = w) →
      vs.flatten.take (n * w) = (vs.take n).flatten := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro vs each
      cases vs with
      | nil => simp
      | cons v vs =>
        have hv := each v (by simp)
        rw [Nat.succ_mul, Nat.add_comm, List.flatten_cons, List.take_append, List.take_of_length_le (by omega), hv,
          Nat.add_sub_cancel_left, ih fun v hv => each v (by simp [hv]), List.take_succ_cons, List.flatten_cons]
  have drop : ∀ {lo : Nat} {vs : List (List Slot)}, (∀ v ∈ vs, v.length = w) →
      vs.flatten.drop (lo * w) = (vs.drop lo).flatten := by
    intro lo
    induction lo with
    | zero => simp
    | succ lo ih =>
      intro vs each
      cases vs with
      | nil => simp
      | cons v vs =>
        have hv := each v (by simp)
        rw [Nat.succ_mul, Nat.add_comm, List.flatten_cons, ← List.drop_drop, ← hv, List.drop_left, hv,
          ih fun v hv => each v (by simp [hv]), List.drop_succ_cons]
  intro vs each
  rw [drop each, take fun v hv => each v (List.mem_of_mem_drop hv)]

/-- A slot whose reference has moved elsewhere: null, as `fx_drop` skips it. -/
def Slot.moved : Slot → Slot
  | .word => .word
  | _ => .hole

theorem moved_targets : targets (v.map Slot.moved) = [] := by
  simp only [targets, List.filterMap_map, List.filterMap_eq_nil_iff]
  intro s _
  cases s <;> rfl

/-- `fx_array_part`: a new array of the words `front`, which hold no reference yet, and then `m` words of the array `p`
    from word `q` on; the caller's share of `p` is released. Where `p` is held alone its references move, and it is
    dropped with null in their place (the runtime drops the others itself and then frees a cell without references). Where it is shared or static, each reference that the new array gets has one more
    owner. `cons` has a front of one element, `tail` leaves out the first, and a copy for a write takes all. -/
def part (h : Heap) (p : Addr) (front : List Slot) (q m : Nat) : Option (Heap × Addr) :=
  match h.cells p with
  | some ⟨.counted 1, ss⟩ => do
    let mid := (ss.drop q).take m
    let h' := h.put p (some ⟨.counted 1, written ss (mid.map Slot.moved) q⟩)
    return (← drop (alloc h' (.counted 1) (front ++ mid)) p, h.next)
  | some ⟨_, ss⟩ => do
    let mid := (ss.drop q).take m
    let h' ← share h mid
    return (← drop (alloc h' (.counted 1) (front ++ mid)) p, h'.next)
  | none => none

theorem part_ok {front : List Slot} {m : Nat} (val : Valid h (p :: rs)) (j : JunkHeld h [])
    (hp : h.cells p = some ⟨k, ss⟩) (kind : ∀ s, k ≠ .frame s) (whole : .junk ∉ ss) (none : targets front = [])
    (clear : .junk ∉ front) : ∃ h' a, part h p front q m = some (h', a) ∧ Valid h' (a :: rs) := by
  have sub : ∀ s ∈ (ss.drop q).take m, s ∈ ss := fun s hs => List.mem_of_mem_drop (List.mem_of_mem_take hs)
  have inner : ∀ a ∈ targets ((ss.drop q).take m), a ∈ targets ss := fun a ha => by
    obtain ⟨s, hs, ht⟩ := List.mem_filterMap.mp ha
    exact List.mem_filterMap.mpr ⟨s, sub s hs, ht⟩
  have all : targets (front ++ (ss.drop q).take m) = targets ((ss.drop q).take m) := by
    simp only [targets, List.filterMap_append] at none ⊢; rw [none, List.nil_append]
  have clean : .junk ∉ front ++ (ss.drop q).take m := by
    simp only [List.mem_append, not_or]; exact ⟨clear, fun hm => whole (sub _ hm)⟩
  by_cases one : k = .counted 1
  · subst one
    have count : ∀ a, (targets (written ss (((ss.drop q).take m).map Slot.moved) q)).count a +
        (targets ((ss.drop q).take m)).count a = (targets ss).count a := fun a => by
      have := written_count (a := a) ss (((ss.drop q).take m).map Slot.moved) q
      have same : replaced ss (((ss.drop q).take m).map Slot.moved) q = (ss.drop q).take m := by
        simp only [replaced, List.length_map, List.length_take]
        rw [← List.take_take, List.take_length]
      rw [moved_targets, same, List.count_nil, Nat.add_zero] at this
      exact this
    have nj' : .junk ∉ written ss (((ss.drop q).take m).map Slot.moved) q := by
      simp only [written, List.mem_append, not_or]
      refine ⟨fun hm => whole (List.mem_of_mem_take hm), fun hm => ?_, fun hm => whole (List.mem_of_mem_drop hm)⟩
      obtain ⟨s, _, hs⟩ := List.mem_map.mp hm
      cases s <;> cases hs
    have v1 : Valid (h.put p (some ⟨.counted 1, written ss (((ss.drop q).take m).map Slot.moved) q⟩))
        (targets (front ++ (ss.drop q).take m) ++ (p :: rs)) := by
      rw [all]
      refine put_ok (k := .counted 1) val hp (fun a => ?_) (fun a ha => ?_) fun a ha => ?_
      · have := count a
        simp only [List.count_append]; omega
      · rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨d, hd, _⟩ := val.points p _ hp a (inner a ha)
          exact ⟨d, hd⟩
        · exact val.live a ha
      · have sum := count a
        have some : 0 < (targets (written ss (((ss.drop q).take m).map Slot.moved) q)).count a :=
          List.count_pos_iff.mpr ha
        exact val.points p _ hp a (List.count_pos_iff.mp (by omega : 0 < (targets ss).count a))
    have fits : Fits (h.put p (some ⟨.counted 1, written ss (((ss.drop q).take m).map Slot.moved) q⟩)) .heap
        (front ++ (ss.drop q).take m) := fun a ha => by
      rw [all] at ha
      obtain ⟨d, hd, hm⟩ := val.points p _ hp a (inner a ha)
      by_cases e : a = p
      · subst e
        rw [hp] at hd; cases hd
        exact ⟨_, put_same, hm⟩
      · exact ⟨d, by rw [put_other e]; exact hd, hm⟩
    have v2 := (alloc_ok (k := .counted 1) v1 (.inl rfl) fits).congr (rs' := p :: h.next :: rs) fun a => by
      simp only [List.count_cons, Heap.put]; omega
    obtain ⟨h2, hr, v3, _⟩ := drop_ok (kept := []) v2
      (alloc_written (j.put val.toExact (by simp) hp nj') clean) (by simp)
    exact ⟨h2, h.next, by simp only [part, hp, hr]; rfl, v3⟩
  · obtain ⟨h1, hd, v1, s1⟩ := share_part val hp sub
    have fits : Fits h1 .heap (front ++ (ss.drop q).take m) := fun a ha => by
      rw [all] at ha
      obtain ⟨d, hd, hm⟩ := val.points p _ hp a (inner a ha)
      obtain ⟨d', hd', _, hk⟩ := s1.get hd
      refine ⟨d', hd', hk ▸ ?_⟩
      cases k with
      | frame s => exact absurd rfl (kind s)
      | counted n => exact hm
      | static => revert hm; cases d.count.kind <;> simp [Count.kind, Kind.mayPoint]
    have v2 : Valid (alloc h1 (.counted 1) (front ++ (ss.drop q).take m)) (p :: h1.next :: rs) :=
      (alloc_ok (k := .counted 1) (all ▸ v1) (.inl rfl) fits).congr fun a => by simp only [List.count_cons]; omega
    obtain ⟨h2, hr, v3, _⟩ := drop_ok (kept := []) v2 (alloc_written (j.shape s1) clean) (by simp)
    refine ⟨h2, h1.next, ?_, v3⟩
    unfold part
    split
    · rename_i hc; rw [hp] at hc; cases hc; exact absurd rfl one
    · rename_i hc; rw [hp] at hc; cases hc; simp [hd, hr]
    · rename_i hc; rw [hp] at hc; cases hc

/-! ## Example: an array of two values, each a word and a reference to an array of numbers

Cells 0 and 1 are the arrays of numbers, cell 2 is the array of values, of which the second is not there at first. -/

def begun : Heap :=
  alloc (alloc (alloc .empty (.counted 1) [.word]) (.counted 1) [.word]) (.counted 1) [.word, .ref 0, .word, .hole]

def freed (h : Heap) : Bool := [0, 1, 2, 3].all fun p => (h.cells p).isNone

/-- Dropped before it is full: what it has is freed, and cell 1 is still its owner's. -/
example : ((drop begun 2).map fun h => (h.cells 0, h.cells 1, h.cells 2)) =
    some (none, some ⟨.counted 1, [.word]⟩, none) := by decide
/-- Filled, then dropped: nothing is left. -/
example : (do drop (← write begun 2 2 [.word, .ref 1]) 2).map freed = some true := by decide
/-- A write over the first value frees that one. -/
example : ((write begun 2 0 [.word, .ref 1]).map fun h => (h.cells 0, h.cells 1)) =
    some (none, some ⟨.counted 1, [.word]⟩) := by decide
/-- A copy shares what the array holds, and each owner drops its own. -/
example : (do
    let full ← write begun 2 2 [.word, .ref 1]
    let (h, a) ← part (← dup full 2) 2 [] 0 4
    drop (← drop h 2) a).map freed = some true := by decide
/-- The tail of an array held alone: the first value is freed with the array, the second moves and is counted once. -/
example : (do
    let (h, a) ← part (← write begun 2 2 [.word, .ref 1]) 2 [] 2 2
    return (h.cells 0, h.cells 1, h.cells 2, h.cells a)) =
    some (none, some ⟨.counted 1, [.word]⟩, none, some ⟨.counted 1, [.word, .ref 1]⟩) := by decide
/-- `cons` leaves null where the first element will be. -/
example : (do
    let (h, a) ← part begun 2 [.word, .hole] 0 4
    drop (← write h a 0 [.word, .ref 1]) a).map freed = some true := by decide

end Fixed.Memory.Runtime
