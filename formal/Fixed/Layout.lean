/- How many words a value takes, and which of them are counted references (`spec/compilation_model.md` Rules CM3.8 and
   CM3.9). Modelled before it is built.

   A `Size` is what a witness says of a type. `size` gives one for every type, from the sizes of the type parameters in
   scope: it is a total function and `Ty n` can name no other parameter, so a value of unknown size cannot be written
   down. Code that knows a type and code compiled once for all types run the same function (`size_subst`). -/
namespace Fixed.Layout

inductive Size where
  /-- No reference, in one word of which it uses `bytes`: an immediate (Rule CM3.5). -/
  | packed (bytes : Nat)
  /-- One or more words, each with whether it is a counted reference. -/
  | words (counted : List Bool)
  deriving DecidableEq, Repr

/-- A value behind a pointer: a string, a closure, an array, data that contains itself. -/
def reference : Size := .words [true]

def Size.map : Size → List Bool
  | .packed _ => [false]
  | .words m => m

def Size.count (s : Size) : Nat := s.map.length

/-- The words of `ss`, one after the other. -/
def joined (ss : List Size) : List Bool := ss.flatMap Size.map

theorem joined_cons (s : Size) (ss : List Size) : (joined (s :: ss)).length = s.count + (joined ss).length := by
  simp [joined, Size.count]

/-- The most words of a record that is not a cell. -/
def most : Nat := 8

/-- The bytes `ss` take together if none holds a reference and none has more than one word. -/
def bytes : List Size → Option Nat
  | [] => some 0
  | .packed b :: ss => (bytes ss).map (b + ·)
  | .words _ :: _ => none

/-- The width of an immediate: 1, 2, 4 or 8 bytes. -/
def fit (b : Nat) : Nat := if b ≤ 1 then 1 else if b ≤ 2 then 2 else if b ≤ 4 then 4 else 8

/-- One variant that is not recursive: an immediate if it fits one, else its fields' words, else a cell. -/
def record (ss : List Size) : Size :=
  match bytes ss with
  | some b => if b ≤ 8 then .packed (fit b) else flat
  | none => flat
where
  flat : Size := if (joined ss).length ≤ most then .words (joined ss) else reference

/-- Several variants: a tag byte and the largest, if that is an immediate, else a cell. -/
def variants (cases : List (List Size)) : Size :=
  match cases.mapM bytes with
  | some bs => if 1 + bs.foldl max 0 ≤ 8 then .packed (fit (1 + bs.foldl max 0)) else reference
  | none => reference

mutual
/-- A type of code with `n` type parameters. Data that contains itself is a `cell`: see `endless`. -/
inductive Ty (n : Nat) where
  | param (i : Fin n)
  | prim (bytes : Nat)
  | cell
  | record (fields : Fields n)
  | variants (cases : Cases n)
inductive Fields (n : Nat) where
  | nil
  | cons (t : Ty n) (rest : Fields n)
inductive Cases (n : Nat) where
  | nil
  | cons (fields : Fields n) (rest : Cases n)
end

variable {n m : Nat}

mutual
/-- The size of a type, given what the witnesses of its parameters say. -/
def size (ρ : Fin n → Size) : Ty n → Size
  | .param i => ρ i
  | .prim b => .packed b
  | .cell => reference
  | .record fs => record (sizes ρ fs)
  | .variants cs => variants (table ρ cs)
def sizes (ρ : Fin n → Size) : Fields n → List Size
  | .nil => []
  | .cons t fs => size ρ t :: sizes ρ fs
def table (ρ : Fin n → Size) : Cases n → List (List Size)
  | .nil => []
  | .cons fs cs => sizes ρ fs :: table ρ cs
end

mutual
/-- The type at the arguments `σ`. -/
def Ty.at (σ : Fin n → Ty m) : Ty n → Ty m
  | .param i => σ i
  | .prim b => .prim b
  | .cell => .cell
  | .record fs => .record (fs.at σ)
  | .variants cs => .variants (cs.at σ)
def Fields.at (σ : Fin n → Ty m) : Fields n → Fields m
  | .nil => .nil
  | .cons t fs => .cons (t.at σ) (fs.at σ)
def Cases.at (σ : Fin n → Ty m) : Cases n → Cases m
  | .nil => .nil
  | .cons fs cs => .cons (fs.at σ) (cs.at σ)
end

mutual
/-- **One size for all code.** What generic code computes from the witnesses of the arguments is the size at those
    arguments, which code that knows them has as a constant. -/
theorem size_subst (ρ : Fin m → Size) (σ : Fin n → Ty m) : ∀ t : Ty n,
    size ρ (t.at σ) = size (fun i => size ρ (σ i)) t
  | .param _ | .prim _ | .cell => by simp [Ty.at, size]
  | .record fs => by simp [Ty.at, size, sizes_subst ρ σ fs]
  | .variants cs => by simp [Ty.at, size, table_subst ρ σ cs]
theorem sizes_subst (ρ : Fin m → Size) (σ : Fin n → Ty m) : ∀ fs : Fields n,
    sizes ρ (fs.at σ) = sizes (fun i => size ρ (σ i)) fs
  | .nil => by simp [Fields.at, sizes]
  | .cons t fs => by simp [Fields.at, sizes, size_subst ρ σ t, sizes_subst ρ σ fs]
theorem table_subst (ρ : Fin m → Size) (σ : Fin n → Ty m) : ∀ cs : Cases n,
    table ρ (cs.at σ) = table (fun i => size ρ (σ i)) cs
  | .nil => by simp [Cases.at, table]
  | .cons fs cs => by simp [Cases.at, table, sizes_subst ρ σ fs, table_subst ρ σ cs]
end

/-- Why data that contains itself is a cell: laid out in place, its words would be some words and then all of them. -/
theorem endless (w : Bool) (ws all : List Bool) : all ≠ w :: ws ++ all := by
  intro h
  have := congrArg List.length h
  simp at this
  omega

/-- From one word to `most`. -/
def Size.Small (s : Size) : Prop := 1 ≤ s.count ∧ s.count ≤ most

theorem packed_small (b : Nat) : (Size.packed b).Small := by simp [Size.Small, Size.count, Size.map, most]

theorem reference_small : reference.Small := by simp [Size.Small, Size.count, Size.map, reference, most]

theorem joined_pos : ∀ {ss : List Size}, (∀ s ∈ ss, s.Small) → ss ≠ [] → 1 ≤ (joined ss).length
  | s :: ss, h, _ => by
    have := (h s (by simp)).1
    rw [joined_cons]
    omega

theorem record_small {ss : List Size} (h : ∀ s ∈ ss, s.Small) : (record ss).Small := by
  have flat (ne : ss ≠ []) : (record.flat ss).Small := by
    unfold record.flat
    split
    · exact ⟨joined_pos h ne, by assumption⟩
    · exact reference_small
  unfold record
  split
  · split
    · exact packed_small _
    · rename_i b hb big
      exact flat fun e => by subst e; simp [bytes] at hb; omega
  · rename_i hb
    exact flat fun e => by subst e; simp [bytes] at hb

theorem variants_small (cs : List (List Size)) : (variants cs).Small := by
  unfold variants
  split
  · split
    · exact packed_small _
    · exact reference_small
  · exact reference_small

mutual
/-- **Every value has a size**, of at least one word and at most `most`. -/
theorem size_small {ρ : Fin n → Size} (h : ∀ i, (ρ i).Small) : ∀ t : Ty n, (size ρ t).Small
  | .param i => by simpa [size] using h i
  | .prim b => by simpa [size] using packed_small b
  | .cell => by simpa [size] using reference_small
  | .record fs => by simpa [size] using record_small (sizes_small h fs)
  | .variants cs => by simpa [size] using variants_small _
theorem sizes_small {ρ : Fin n → Size} (h : ∀ i, (ρ i).Small) : ∀ fs : Fields n, ∀ s ∈ sizes ρ fs, s.Small
  | .nil => by simp [sizes]
  | .cons t fs => by
    simp only [sizes, List.mem_cons]
    rintro s (rfl | hs)
    · exact size_small h t
    · exact sizes_small h fs s hs
end

/-! ## The words of a cell -/

/-- The words of a cell that its reference map describes (Rule PR3.1). -/
def described : Nat := 32

/-- How a cell with `left` described words stores fields of these sizes: each in place, but behind a pointer where the
    fields after it would not have a word each. -/
def stored : Nat → List Size → List Size
  | _, [] => []
  | left, s :: ss =>
    if s.count + ss.length ≤ left then s :: stored (left - s.count) ss else reference :: stored (left - 1) ss

/-- **No cell passes its map**, whatever its type arguments are, if it has no more fields than the map has words. The
    number of fields is in the declaration, so generic code cannot meet a cell that does not fit. -/
theorem stored_fits : ∀ {left : Nat} {ss : List Size}, ss.length ≤ left → (joined (stored left ss)).length ≤ left
  | _, [], _ => by simp [stored, joined]
  | left, s :: ss, h => by
    simp only [List.length_cons] at h
    unfold stored
    split
    · have := stored_fits (left := left - s.count) (ss := ss) (by omega)
      rw [joined_cons]
      omega
    · have := stored_fits (left := left - 1) (ss := ss) (by omega)
      rw [joined_cons]
      have : reference.count = 1 := rfl
      omega

/-- Where all fields fit, all are in place. -/
theorem stored_in_place : ∀ {left : Nat} {ss : List Size}, (∀ s ∈ ss, s.Small) → (joined ss).length ≤ left →
    stored left ss = ss
  | _, [], _, _ => rfl
  | left, s :: ss, small, h => by
    have rest : ss.length ≤ (joined ss).length := by
      clear h
      induction ss with
      | nil => simp
      | cons t ts ih =>
        have := ih fun u hu => small u (by simp at hu ⊢; rcases hu with rfl | hu <;> simp [*])
        have := (small t (by simp)).1
        rw [joined_cons, List.length_cons]
        omega
    rw [joined_cons] at h
    unfold stored
    rw [ite_eq_left (by omega), stored_in_place (fun t ht => small t (by simp [ht])) (by omega)]

/-- The word at which field `k` starts. -/
def start (ss : List Size) (k : Nat) : Nat := (joined (ss.take k)).length

/-- **A field read gives the field**: its position and length come from the sizes of the fields alone. -/
theorem read_field {α : Type} : ∀ {ss : List Size} {vs : List (List α)}, vs.map List.length = ss.map Size.count →
    ∀ {k : Nat} {s : Size} {v : List α}, ss[k]? = some s → vs[k]? = some v →
    (vs.flatten.drop (start ss k)).take s.count = v
  | [], _, _, k, _, _, hs, _ => by simp at hs
  | t :: ss, [], h, _, _, _, _, _ => by simp at h
  | t :: ss, u :: vs, h, k, s, v, hs, hv => by
    simp only [List.map_cons, List.cons.injEq] at h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hs hv
      subst hs hv
      simp [start, joined, ← h.1]
    | succ k =>
      simp only [List.getElem?_cons_succ] at hs hv
      have ih := read_field h.2 hs hv
      have : start (t :: ss) (k + 1) = u.length + start ss k := by
        simp only [start, List.take_succ_cons, joined_cons, h.1]
      rw [this, List.flatten_cons, ← List.drop_drop, List.drop_left, ih]

/-! ## A generic loop

A value of more than one word that generic code holds has storage of its own in the activation, one for each variable.
The sizes are bound when the function is entered, so the activation has one extent however often it loops. A jump to
the start of the function writes the parameters again. -/

/-- Each `(to, source)` copied in turn. -/
def copied {α : Type} (cs : List (Nat × Nat)) (st : Nat → α) : Nat → α :=
  cs.foldl (fun st c => fun i => if i = c.1 then st c.2 else st i) st

/-- Copied straight to the parameters, `f(b, a)` gives both the value of `b`. -/
theorem straight_wrong : (copied [(0, 1), (1, 0)] id 0, copied [(0, 1), (1, 0)] id 1) = (1, 1) := by decide

theorem copied_other {α : Type} : ∀ {cs : List (Nat × Nat)} {st : Nat → α} {i : Nat}, (∀ c ∈ cs, c.1 ≠ i) →
    copied cs st i = st i
  | [], _, _, _ => rfl
  | c :: cs, st, i, h => by
    have := copied_other (cs := cs) (st := fun j => if j = c.1 then st c.2 else st j) (i := i)
      fun d hd => h d (by simp [hd])
    simp only [copied, List.foldl_cons] at this ⊢
    rw [this, ite_eq_right fun e => h c (by simp) e.symm]

theorem copied_apart {α : Type} (to source : Nat → Nat) (inj : ∀ i j, to i = to j → i = j) :
    ∀ {is : List Nat} {st : Nat → α}, is.Nodup → (∀ i j, i ∈ is → j ∈ is → to i ≠ source j) → ∀ i ∈ is,
    copied (is.map fun i => (to i, source i)) st (to i) = st (source i)
  | [], _, _, _, _, hi => by simp at hi
  | j :: is, st, nd, ap, i, hi => by
    rw [List.nodup_cons] at nd
    simp only [List.map_cons, copied, List.foldl_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · have := copied_other (cs := is.map fun i => (to i, source i)) (i := to i)
        (st := fun k => if k = to i then st (source i) else st k) (by
          simp only [List.mem_map]
          rintro _ ⟨k, hk, rfl⟩ e
          exact nd.1 (inj _ _ e ▸ hk))
      simpa [copied] using this
    · have := copied_apart to source inj (st := fun k => if k = to j then st (source j) else st k) nd.2
        (fun a b ha hb => ap a b (by simp [ha]) (by simp [hb])) i hi
      simp only [copied] at this
      rw [this, ite_eq_right fun e => ap j i (by simp) (by simp [hi]) e.symm]

/-- **Through a second storage each parameter gets its argument**, whichever parameters the arguments are: `n`
    parameters at `0 … n - 1`, the second storage of each at `n + i`. -/
theorem jump_ok {α : Type} (n : Nat) (arg : Nat → Nat) (known : ∀ i, i < n → arg i < n) (st : Nat → α) :
    ∀ i, i < n → copied ((List.range n).map fun i => (i, n + i))
      (copied ((List.range n).map fun i => (n + i, arg i)) st) i = st (arg i) := by
  intro i hi
  have mem : i ∈ List.range n := List.mem_range.mpr hi
  rw [copied_apart (fun i => i) (n + ·) (fun _ _ => id) List.nodup_range (fun a b ha _ => by
      have := List.mem_range.mp ha; omega) i mem]
  exact copied_apart (n + ·) arg (fun a b h => by simp at h; exact h) List.nodup_range (fun a b _ hb => by
      have := known b (List.mem_range.mp hb); omega) i mem

/-! ## Examples -/

def fields : List (Ty n) → Fields n := List.foldr .cons .nil
def u64 : Ty n := .prim 8
def u8 : Ty n := .prim 1
/-- The prelude's `Raster`, a `Grid`: a width, a height and an array. -/
def grid : Ty n := .record (fields [u64, u64, .cell])
/-- `data Wave: Wave(re: Image, im: Image)` of `bench/imaging/mri_sense.fixed`. -/
def wave : Ty n := .record (fields [grid, grid])
/-- `Pair of (A, B)`, for any two types. -/
def pair : Ty 2 := .record (fields [.param 0, .param 1])

def closed : Fin 0 → Size := Fin.elim0
def two (a b : Ty 0) : Fin 2 → Size := fun i => size closed (if i = 0 then a else b)

example : size closed wave = .words [false, false, true, false, false, true] := by decide
example : size (two wave u64) pair = .words [false, false, true, false, false, true, false] := by decide
/-- Two small fields are still an immediate, and a record of one field is that field. -/
example : size (two u8 u8) pair = .packed 2 := by decide
example : size closed (.record (fields [.cell])) = reference := by decide
/-- Two `Wave`s pass the limit: such a pair is a cell, for generic code too. -/
example : size (two wave wave) pair = reference := by decide
/-- Six `Wave`s in one cell, as a closure may hold: the first five in place, the last behind a pointer. -/
example : (stored described (List.replicate 6 (size closed wave))).map Size.count = [6, 6, 6, 6, 6, 1] := by decide

end Fixed.Layout
