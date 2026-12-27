import Fixed.Layout
import Fixed.Memory.Runtime.Cells

/- The counts of values that are several words (`spec/compilation_model.md` Rule CM3.9), on the runtime heap. Such a value
   is a list of `Slot`s, in variables, in an activation's storage or in a cell. It has no count: it owns the references
   among its words. The functions of `Model.lean` serve as they are, as a cell's map already speaks of words. -/
namespace Fixed.Memory.Runtime

open Fixed.Layout

variable {h : Heap} {p : Addr} {rs kept : List Addr} {v : List Slot} {vs : List (List Slot)} {ss : List Size}

/-- The bit of the reference map that a word has. -/
def Slot.counted : Slot → Bool
  | .word => false
  | _ => true

/-- `v` is a value of size `s`: the witness says which of its words are references. -/
def Of (s : Size) (v : List Slot) : Prop := v.map Slot.counted = s.map

/-- The values `vs` are of the sizes `ss`, in order. -/
def Each (ss : List Size) (vs : List (List Slot)) : Prop := vs.map (List.map Slot.counted) = ss.map Size.map

/-- **A cell built of such values has the map that its sizes give**, so its drop needs no type (Rule PR3.1). -/
theorem cell_map (each : Each ss vs) : vs.flatten.map Slot.counted = joined ss := by
  rw [List.map_flatten, each, joined, List.flatMap_def]

/-- A `dup` of the value: one more owner for each reference in it, none for the value. -/
def share (h : Heap) (v : List Slot) : Option Heap := dupSlots h (v.filter fun s => s.target.isSome)

theorem targets_filter (v : List Slot) : targets (v.filter fun s => s.target.isSome) = targets v := by
  simp only [targets, List.filterMap_filter]
  congr 1
  funext s
  cases s <;> rfl

/-- After a `dup` there are two owners of the value, each of which may drop it. -/
theorem share_ok (val : Valid h (targets v ++ rs)) :
    ∃ h', share h v = some h' ∧ Valid h' (targets v ++ (targets v ++ rs)) ∧ SameShape h h' := by
  obtain ⟨h', hd, v', s⟩ := dupSlots_ok (v.filter fun s => s.target.isSome) val fun s hs => by
    obtain ⟨hm, ht⟩ := List.mem_filter.mp hs
    cases s with
    | ref q =>
      obtain ⟨c, hc⟩ := val.live q (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, hm, rfl⟩))
      exact ⟨q, c, rfl, hc⟩
    | _ => simp [Slot.target] at ht
  exact ⟨h', hd, targets_filter v ▸ v', s⟩

/-- A drop of the value: each reference in it, and no cell of its own. -/
theorem unshare_ok (val : Valid h (targets v ++ rs)) (j : JunkHeld h kept) (sub : ∀ p ∈ kept, p ∈ rs)
    (whole : .junk ∉ v) : ∃ h', dropSlots h v = some h' ∧ Valid h' rs :=
  let ⟨h', hd, v', _⟩ := dropSlots_ok sub v val j whole
  ⟨h', hd, v'⟩

theorem targets_flatten : ∀ vs : List (List Slot), targets vs.flatten = vs.flatMap targets
  | [] => rfl
  | v :: vs => by
    have := targets_flatten vs
    simp only [targets, List.flatten_cons, List.filterMap_append, List.flatMap_cons] at this ⊢
    rw [this]

/-- A cell takes such fields over as it takes references: nothing is counted. -/
theorem build_ok (val : Valid h (vs.flatMap targets ++ rs)) (fits : Fits h .heap vs.flatten) :
    Valid (alloc h (.counted 1) vs.flatten) (h.next :: rs) :=
  alloc_ok (targets_flatten vs ▸ val) (.inl rfl) fits

/-- **A dead cell may hold them if the words are as many**: generic code compares two sizes that it computes, code that
    knows both types has compared them before. The number of fields no longer says it. -/
theorem refill_ok (each : Each ss vs) (val : Valid h (p :: (vs.flatMap targets ++ rs)))
    (token : Token h p (joined ss).length) (fits : Fits h .heap vs.flatten) :
    ∃ h', allocAt h p vs.flatten = some h' ∧ Valid h' (p :: rs) := by
  have len : (joined ss).length = vs.flatten.length := by rw [← cell_map each, List.length_map]
  exact allocAt_ok (targets_flatten vs ▸ val) (len ▸ token) fits

/-! ## Variants

A value of a type with variants has all the words of the type, whichever variant it is. A word that the variant does not
use and that is a reference holds a mark, a static cell (`Fixed/Layout.lean`, `Spare`). -/

/-- A mark needs no owner: any number of words may hold it. -/
theorem mark_ok {ws : List Slot} (val : Valid h rs) (static : h.cells p = some ⟨.static, ws⟩) : Valid h (p :: rs) := by
  obtain ⟨h', hd, v', _⟩ := dup_ok val ⟨_, static⟩
  have : dup h p = some h := by simp [dup, static]
  rw [this] at hd
  cases hd
  exact v'

/-- The words of a value with the field `v` written at `q`. -/
def written (ws v : List Slot) (q : Nat) : List Slot := ws.take q ++ (v ++ ws.drop (q + v.length))

/-- **Every variant has the type's map**, so `share` and a drop need not know which one it is: a field is written where
    the words are of its own kinds, which `Layout.place_ok` says of the places it is given. -/
theorem written_map {ws : List Slot} {all : List Bool} {s : Size} {q : Nat} (map : ws.map Slot.counted = all) (of : Of s v)
    (fits : s.map <+: all.drop q) : (written ws v q).map Slot.counted = all := by
  obtain ⟨t, ht⟩ := fits
  have len : s.map.length = v.length := by rw [← of, List.length_map]
  have rest : all.drop (q + v.length) = t := by rw [← List.drop_drop, ← ht, ← len, List.drop_left]
  simp only [written, List.map_append, List.map_take, List.map_drop, map, rest]
  rw [show v.map Slot.counted = s.map from of, ht, List.take_append_drop]

/-- The field is read where it was written. -/
theorem written_read {ws : List Slot} {q : Nat} (le : q ≤ ws.length) : ((written ws v q).drop q).take v.length = v := by
  have : (ws.take q).length = q := by rw [List.length_take]; omega
  rw [written, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_left]

/-! ## Example: a `Wave` of two arrays, shared once -/

def arrays : Heap := alloc (alloc .empty (.counted 1) [.word]) (.counted 1) [.word]
def scan : List Slot := [.word, .word, .ref 0, .word, .word, .ref 1]

example : Of (Layout.size closed wave) scan := by unfold Of; decide
/-- Two references are counted, where a cell for the `Wave` had one count. -/
example : (share arrays scan).map (fun h : Heap => (h.cells 0, h.cells 1)) =
    some (some ⟨.counted 2, [.word]⟩, some ⟨.counted 2, [.word]⟩) := by decide
/-- Both owners gone, both arrays are freed. -/
example : (do let h ← share arrays scan; dropSlots (← dropSlots h scan) scan).map (fun h : Heap => (h.cells 0, h.cells 1)) =
    some (none, none) := by decide

/-! ## Example: `Maybe of Wave`, as large as a `Wave` -/

def none' : Heap := alloc .empty .static []
def nothing : List Slot := [.word, .word, .ref 0, .word, .word, .ref 0]

example : Of (Layout.size (one wave) maybe) scan ∧ Of (Layout.size (one wave) maybe) nothing := by
  constructor <;> (unfold Of; decide)
/-- To share or drop `Nothing` changes no cell, by the same code as for `Just`. -/
example : (do dropSlots (← share none' nothing) nothing).map (fun h : Heap => h.cells 0) = some (some ⟨.static, []⟩) := by
  decide

end Fixed.Memory.Runtime
