/- How many words a value takes, and which of them are counted references (`spec/compilation_model.md` Rules CM3.8 and
   CM3.9).

   A `Size` is what a witness says of a type. `size` gives one for every type, from the sizes of the type parameters in
   scope: it is a total function and `Ty n` can name no other parameter, so a value of unknown size cannot be written
   down. Code that knows a type and code compiled once for all types run the same function (`size_subst`).

   A data type is a sum of products, and two functions follow that form: `count`, the type's cardinality
   (`spec/reports.md` Rule RP4.1), and `size`. They meet in `Spare`: the bit patterns that a type leaves unused because it
   has fewer values than its bits could tell apart. A sum puts its variants there before it takes room for a tag. -/
namespace Fixed.Layout

/-- Patterns that no value of a type has: in the byte at `pos`, the `free` numbers from `first` on. Where `pos` is in a
    word that is a reference, they are marks, static cells of the runtime whose addresses no other value has. -/
structure Spare where
  pos : Nat
  first : Nat
  free : Nat
  deriving DecidableEq, Repr

/-- The same patterns, `o` bytes further on. -/
def Spare.shift (s : Spare) (o : Nat) : Spare := { s with pos := o + s.pos }
/-- What is left after `n` of them are used. -/
def Spare.less (s : Spare) (n : Nat) : Spare := { s with first := s.first + n, free := s.free - n }
def better (a b : Spare) : Spare := if a.free < b.free then b else a

inductive Size where
  /-- No reference, in one word of which it uses `bytes`: an immediate (Rule CM3.5). -/
  | packed (bytes : Nat) (spare : Spare)
  /-- One or more words, each with whether it is a counted reference. -/
  | words (counted : List Bool) (spare : Spare)
  deriving DecidableEq, Repr

/-- A value behind a pointer: a string, a closure, an array, data that contains itself. Any mark may stand in its place. -/
def reference : Size := .words [true] ⟨0, 0, 256⟩

def Size.map : Size → List Bool
  | .packed _ _ => [false]
  | .words m _ => m

def Size.spare : Size → Spare
  | .packed _ s | .words _ s => s

def Size.less (n : Nat) : Size → Size
  | .packed b s => .packed b (s.less n)
  | .words m s => .words m (s.less n)

def Size.count (s : Size) : Nat := s.map.length

/-- The words of `ss`, one after the other. -/
def joined (ss : List Size) : List Bool := ss.flatMap Size.map

theorem joined_cons (s : Size) (ss : List Size) : (joined (s :: ss)).length = s.count + (joined ss).length := by
  simp [joined, Size.count]

/-- The most words of data that is not a cell. -/
def most : Nat := 8

/-- The bytes `ss` take together if none holds a reference and none has more than one word. -/
def bytes : List Size → Option Nat
  | [] => some 0
  | .packed b _ :: ss => (bytes ss).map (b + ·)
  | .words _ _ :: _ => none

/-- The width of an immediate: 1, 2, 4 or 8 bytes. -/
def fit (b : Nat) : Nat := if b ≤ 1 then 1 else if b ≤ 2 then 2 else if b ≤ 4 then 4 else 8

def Size.bytes : Size → Nat
  | .packed b _ => b
  | .words m _ => 8 * m.length

/-- The best spare patterns of fields that lie one after the other from byte `o` on, each taking `width`. -/
def spareIn (width : Size → Nat) : Nat → List Size → Spare
  | _, [] => ⟨0, 0, 0⟩
  | o, s :: ss => better (s.spare.shift o) (spareIn width (o + width s) ss)

/-- **A product adds**: an immediate if the fields fit one, else their words, else a cell. -/
def product (ss : List Size) : Size :=
  match bytes ss with
  | some b => if b ≤ 8 then .packed (fit b) (spareIn Size.bytes 0 ss) else flat
  | none => flat
where
  flat : Size :=
    if (joined ss).length ≤ most then .words (joined ss) (spareIn (8 * Size.count ·) 0 ss) else reference

/-! ### Variants over one another

Two variants are never there at once, so they may use the same words. A word is a reference in all variants or in none,
so that one map serves the type and a `drop` need not know the variant. A field's words stay together. -/

/-- Whether the field `m` can lie over `laid`: each word both have is of the same kind. -/
def over (laid m : List Bool) : Bool := laid.isPrefixOf m || m.isPrefixOf laid

/-- How far into `laid` the field `m` has to go to lie over it; the end always will do. -/
def gap : List Bool → List Bool → Nat
  | [], _ => 0
  | w :: laid, m => if over (w :: laid) m then 0 else gap laid m + 1

/-- The first place from word `o` on where the field `m` can lie. -/
def spot (laid m : List Bool) (o : Nat) : Nat := o + gap (laid.drop o) m

/-- The words with the field `m` at `o`. -/
def lay (laid m : List Bool) (o : Nat) : List Bool := laid ++ m.drop (laid.length - o)

/-- One variant's fields, from word `o` on, over what is laid: the words after it, and where each field is. -/
def place (laid : List Bool) (o : Nat) : List Size → List Bool × List Nat
  | [] => (laid, [])
  | s :: ss =>
    let at' := spot laid s.map o
    let (all, rest) := place (lay laid s.map at') (at' + s.count) ss
    (all, at' :: rest)

/-- Every variant, each from the word after the tag on. -/
def overlaid (cs : List (List Size)) : List Bool := cs.foldl (fun laid ss => (place laid 1 ss).1) [false]

/-- **A sum with a tag takes one more than its largest variant**: a byte more in an immediate, else a word more, else a
    cell. The tag leaves the numbers from `cs.length` on. -/
def tagged (cs : List (List Size)) : Size :=
  if 256 < cs.length then reference
  else match cs.mapM bytes with
    | some bs =>
      if 1 + bs.foldr max 0 ≤ 8 then .packed (fit (1 + bs.foldr max 0)) ⟨0, cs.length, 256 - cs.length⟩ else flat
    | none => flat
where
  flat : Size := if (overlaid cs).length ≤ most then .words (overlaid cs) ⟨0, cs.length, 256 - cs.length⟩ else reference

/-- The number of values of a variant, where they are the numbers from 0 on in one byte: 1 without fields, 2 for a `bool`,
    3 for an `Order`. -/
def few : List Size → Option Nat
  | [] => some 1
  | ss => match product ss with
    | .packed 1 ⟨0, used, free⟩ => if used + free = 256 then some used else none
    | _ => none

/-- The number of values of all such variants together. -/
def small (cs : List (List Size)) : Nat := (cs.filterMap few).sum

/-- **A sum**. Variants with few values are numbered one after the other: in a byte, if that is all of them, or in the
    spare patterns of the one other variant. Only where there is no room for that does the sum take a tag. -/
def sum (cs : List (List Size)) : Size :=
  match cs.filter (few · |>.isNone) with
  | [] => if small cs ≤ 256 then .packed 1 ⟨0, small cs, 256 - small cs⟩ else tagged cs
  | [ss] => if small cs ≤ (product ss).spare.free then (product ss).less (small cs) else tagged cs
  | _ => tagged cs

mutual
/-- A type of code with `n` type parameters. Data that contains itself is a `cell`: see `endless`. -/
inductive Ty (n : Nat) where
  | param (i : Fin n)
  /-- The numbers below `limit`, in `bytes`: `bool` is `prim 1 2`. -/
  | prim (bytes limit : Nat)
  | cell
  | data (cases : Cases n)
inductive Fields (n : Nat) where
  | nil
  | cons (t : Ty n) (rest : Fields n)
inductive Cases (n : Nat) where
  | nil
  | cons (fields : Fields n) (rest : Cases n)
end

/-- What the numbers from `limit` on leave of the highest byte. -/
def unused (bytes limit : Nat) : Spare :=
  let used := (limit - 1) / 256 ^ (bytes - 1) + 1
  ⟨bytes - 1, used, 256 - used⟩

variable {n m : Nat}

mutual
/-- The size of a type, given what the witnesses of its parameters say. -/
def size (ρ : Fin n → Size) : Ty n → Size
  | .param i => ρ i
  | .prim b l => .packed b (unused b l)
  | .cell => reference
  | .data cs => sum (table ρ cs)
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
  | .prim b l => .prim b l
  | .cell => .cell
  | .data cs => .data (cs.at σ)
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
  | .param _ | .prim _ _ | .cell => by simp [Ty.at, size]
  | .data cs => by simp [Ty.at, size, table_subst ρ σ cs]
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

theorem packed_small (b : Nat) (s : Spare) : (Size.packed b s).Small := by simp [Size.Small, Size.count, Size.map, most]

theorem reference_small : reference.Small := by simp [Size.Small, Size.count, Size.map, reference, most]

theorem less_small {s : Size} (h : s.Small) (n : Nat) : (s.less n).Small := by
  cases s <;> exact h

/-- A size that a type can have: an immediate has a width of its own, and data in words is no cell. -/
def Size.Formed : Size → Prop
  | .packed b _ => fit b = b
  | .words m _ => m.length ≤ most

theorem product_one {s : Size} (h : s.Formed) : product [s] = s := by
  cases s with
  | packed b p =>
    have le : b ≤ 8 := by
      have := h; simp only [Size.Formed, fit] at this; (repeat' split at this) <;> omega
    have e : fit b = b := h
    simp [product, bytes, le, e, spareIn, better, Spare.shift, Size.spare]
  | words m p =>
    have le : m.length ≤ most := h
    simp [product, product.flat, bytes, joined, Size.map, le, spareIn, better, Spare.shift, Size.spare]

/-- **A wrapper is free**: data with one variant of one field has the size of the field. -/
theorem wrapper_free {s : Size} (h : s.Formed) : sum [[s]] = s := by
  have p := product_one h
  cases f : few [s] with
  | none => simp [sum, f, small, p]; cases s <;> simp [Size.less, Spare.less]
  | some n =>
    simp only [few, p] at f
    split at f <;> simp_all
    obtain ⟨a, b⟩ := f
    subst b
    rename_i used free
    rw [show free = 256 - used by omega] at p ⊢
    have le : used ≤ 256 := by omega
    simp [sum, few, p, small, le]

theorem joined_pos : ∀ {ss : List Size}, (∀ s ∈ ss, s.Small) → ss ≠ [] → 1 ≤ (joined ss).length
  | s :: ss, h, _ => by
    have := (h s (by simp)).1
    rw [joined_cons]
    omega

theorem product_small {ss : List Size} (h : ∀ s ∈ ss, s.Small) : (product ss).Small := by
  have flat (ne : ss ≠ []) : (product.flat ss).Small := by
    unfold product.flat
    split
    · exact ⟨joined_pos h ne, by assumption⟩
    · exact reference_small
  unfold product
  split
  · split
    · exact packed_small _ _
    · rename_i b hb big
      exact flat fun e => by subst e; simp [bytes] at hb; omega
  · rename_i hb
    exact flat fun e => by subst e; simp [bytes] at hb

theorem lay_prefix (laid m : List Bool) (o : Nat) : laid <+: lay laid m o := List.prefix_append _ _

theorem place_prefix : ∀ (ss : List Size) (laid : List Bool) (o : Nat), laid <+: (place laid o ss).1
  | [], _, _ => List.prefix_refl _
  | s :: ss, laid, _ => (lay_prefix laid s.map _).trans (place_prefix ss _ _)

theorem overlaid_from : ∀ (cs : List (List Size)) (laid : List Bool),
    laid <+: cs.foldl (fun laid ss => (place laid 1 ss).1) laid
  | [], _ => List.prefix_refl _
  | ss :: cs, laid => (place_prefix ss laid 1).trans (overlaid_from cs _)

theorem tagged_small (cs : List (List Size)) : (tagged cs).Small := by
  have flat : (tagged.flat cs).Small := by
    unfold tagged.flat
    split
    · refine ⟨?_, by assumption⟩
      have := (overlaid_from cs [false]).length_le
      simpa [Size.count, Size.map, overlaid] using this
    · exact reference_small
  unfold tagged
  split
  · exact reference_small
  · split
    · split
      · exact packed_small _ _
      · exact flat
    · exact flat

theorem sum_small {cs : List (List Size)} (h : ∀ ss ∈ cs, ∀ s ∈ ss, s.Small) : (sum cs).Small := by
  unfold sum
  split
  · split
    · exact packed_small _ _
    · exact tagged_small cs
  · rename_i ss hs
    have : ss ∈ cs := (List.mem_filter.mp (hs ▸ List.mem_singleton_self ss)).1
    split
    · exact less_small (product_small (h ss this)) _
    · exact tagged_small cs
  · exact tagged_small cs

mutual
/-- **Every value has a size**, of at least one word and at most `most`. -/
theorem size_small {ρ : Fin n → Size} (h : ∀ i, (ρ i).Small) : ∀ t : Ty n, (size ρ t).Small
  | .param i => by simpa [size] using h i
  | .prim b l => by simpa [size] using packed_small b _
  | .cell => by simpa [size] using reference_small
  | .data cs => by simpa [size] using sum_small (table_small h cs)
theorem sizes_small {ρ : Fin n → Size} (h : ∀ i, (ρ i).Small) : ∀ fs : Fields n, ∀ s ∈ sizes ρ fs, s.Small
  | .nil => by simp [sizes]
  | .cons t fs => by
    simp only [sizes, List.mem_cons]
    rintro s (rfl | hs)
    · exact size_small h t
    · exact sizes_small h fs s hs
theorem table_small {ρ : Fin n → Size} (h : ∀ i, (ρ i).Small) : ∀ cs : Cases n, ∀ ss ∈ table ρ cs, ∀ s ∈ ss, s.Small
  | .nil => by simp [table]
  | .cons fs cs => by
    simp only [table, List.mem_cons]
    rintro ss (rfl | hs)
    · exact sizes_small h fs
    · exact table_small h cs ss hs
end

/-! ### A field of a variant has its own words -/

theorem over_cases {laid m : List Bool} (h : over laid m = true) : laid <+: m ∨ m <+: laid := by
  simpa [over] using h

theorem gap_over (m : List Bool) : ∀ laid : List Bool, over (laid.drop (gap laid m)) m = true
  | [] => by simp [over]
  | w :: laid => by
    unfold gap
    split
    · assumption
    · exact gap_over m laid

theorem gap_le (m : List Bool) : ∀ laid : List Bool, gap laid m ≤ laid.length
  | [] => Nat.le_refl _
  | w :: laid => by
    have := gap_le m laid
    unfold gap
    split <;> simp <;> omega

theorem spot_over (laid m : List Bool) (o : Nat) : over (laid.drop (spot laid m o)) m = true := by
  rw [spot, ← List.drop_drop]
  exact gap_over m _

theorem spot_ge (laid m : List Bool) (o : Nat) : o ≤ spot laid m o := Nat.le_add_right _ _

theorem spot_le (laid m : List Bool) (o : Nat) (h : o ≤ laid.length) : spot laid m o ≤ laid.length := by
  have := gap_le m (laid.drop o)
  rw [List.length_drop] at this
  unfold spot
  omega

/-- The words at `o` are the field's. -/
theorem lay_at {laid m : List Bool} {o : Nat} (le : o ≤ laid.length) (h : over (laid.drop o) m = true) :
    m <+: (lay laid m o).drop o := by
  unfold lay
  rw [List.drop_append_of_le_length le]
  rcases over_cases h with ⟨t, ht⟩ | ⟨t, ht⟩
  · have : m.drop (laid.length - o) = t := by
      rw [← ht, ← List.length_drop, List.drop_left]
    rw [this, ht]
    exact List.prefix_refl _
  · rw [← ht, List.append_assoc]
    exact List.prefix_append _ _

theorem prefix_drop {a b : List Bool} (h : a <+: b) (o : Nat) (le : o ≤ a.length) : a.drop o <+: b.drop o := by
  obtain ⟨t, rfl⟩ := h
  rw [List.drop_append_of_le_length le]
  exact List.prefix_append _ _

/-- **Each field of a variant lies on words of its own kinds**, and after the fields before it: with the type's one map
    `all`, whatever variants were laid before or come later. -/
theorem place_ok : ∀ {ss : List Size} {laid all : List Bool} {o : Nat}, o ≤ laid.length → (place laid o ss).1 <+: all →
    ∀ {k : Nat} {s : Size} {q : Nat}, ss[k]? = some s → (place laid o ss).2[k]? = some q →
    o ≤ q ∧ s.map <+: all.drop q ∧ ∀ q', (place laid o ss).2[k + 1]? = some q' → q + s.count ≤ q'
  | [], _, _, _, _, _, k, _, _, hs, _ => by simp at hs
  | t :: ss, laid, all, o, le, sub, k, s, q, hs, hq => by
    let q₀ := spot laid t.map o
    have le₀ : q₀ ≤ laid.length := spot_le _ _ _ le
    have long : q₀ + t.count ≤ (lay laid t.map q₀).length := by
      simp only [lay, List.length_append, List.length_drop, Size.count]
      omega
    have sub' : (place (lay laid t.map q₀) (q₀ + t.count) ss).1 <+: all := sub
    have next : ∀ {q'}, (place (lay laid t.map q₀) (q₀ + t.count) ss).2[0]? = some q' → q₀ + t.count ≤ q' := by
      intro q' h'
      cases ss with
      | nil => simp [place] at h'
      | cons u us => exact (place_ok (k := 0) (s := u) long sub' (by simp) h').1
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
      simp only [place, List.getElem?_cons_zero, Option.some.injEq] at hq
      subst hs hq
      refine ⟨spot_ge _ _ _, ?_, fun q' h' => next (by simpa [place] using h')⟩
      exact (lay_at le₀ (spot_over _ _ _)).trans
        (prefix_drop ((place_prefix ss _ _).trans sub') _ (Nat.le_trans (Nat.le_add_right _ _) long))
    | succ k =>
      simp only [List.getElem?_cons_succ] at hs
      simp only [place, List.getElem?_cons_succ] at hq
      have := place_ok long sub' hs hq
      refine ⟨Nat.le_trans (Nat.le_trans (spot_ge _ _ _) (Nat.le_add_right _ _)) this.1, this.2.1, fun q' h' => ?_⟩
      exact this.2.2 q' (by simpa [place] using h')

/-! ### A variant can be told from the value

A value is seen here as its bytes; at a word that is a reference, as the number of a mark or, from 256 on, an address. -/

/-- `v` has none of the patterns `s`. -/
def Spare.Avoids (s : Spare) (v : Nat → Nat) : Prop := v s.pos < s.first ∨ s.first + s.free ≤ v s.pos

/-- The value with number `k` among those of the other variants, written as a spare pattern of the variant `s` is of. -/
def Spare.write (s : Spare) (k : Nat) (blank : Nat → Nat) : Nat → Nat := fun i => if i = s.pos then s.first + k else blank i

/-- Which of the `n` values of the other variants `v` is, or none of them. -/
def Spare.read (s : Spare) (n : Nat) (v : Nat → Nat) : Option Nat :=
  if s.first ≤ v s.pos ∧ v s.pos < s.first + n then some (v s.pos - s.first) else none

/-- The number of value `b` of variant `i`, where the variants have `ns` values. -/
def number (ns : List Nat) (i b : Nat) : Nat := (ns.take i).sum + b

/-- The variant and its value with number `k`. -/
def locate : List Nat → Nat → Option (Nat × Nat)
  | [], _ => none
  | n :: ns, k => if k < n then some (0, k) else (locate ns (k - n)).map fun (i, b) => (i + 1, b)

/-- **The number says the variant and the value.** -/
theorem locate_number : ∀ {ns : List Nat} {i b n : Nat}, ns[i]? = some n → b < n → locate ns (number ns i b) = some (i, b)
  | [], i, _, _, h, _ => by simp at h
  | n :: ns, 0, b, _, h, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [locate, number, hb]
  | n :: ns, i + 1, b, _, h, hb => by
    have := locate_number (ns := ns) (by simpa using h) hb
    rw [show number (n :: ns) (i + 1) b = n + number ns i b by simp [number, Nat.add_assoc], locate,
      ite_eq_right (by omega), Nat.add_sub_cancel_left, this]
    rfl

theorem number_lt : ∀ {ns : List Nat} {i b n : Nat}, ns[i]? = some n → b < n → number ns i b < ns.sum
  | [], i, _, _, h, _ => by simp at h
  | n :: ns, 0, b, _, h, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [number, List.take_zero, List.sum_nil, List.sum_cons]
    omega
  | n :: ns, i + 1, b, _, h, hb => by
    have := number_lt (ns := ns) (by simpa using h) hb
    simp only [number, List.take_succ_cons, List.sum_cons] at *
    omega

variable {s : Spare} {v : Nat → Nat} {k : Nat}

/-- **No tag is needed**: the large variant is never taken for another, -/
theorem read_full (room : n ≤ s.free) (h : s.Avoids v) : s.read n v = none := by
  unfold Spare.Avoids at h
  unfold Spare.read
  rw [ite_eq_right (by omega)]

/-- and each value of the others is itself. -/
theorem read_empty (hk : k < n) : s.read n (s.write k v) = some k := by
  simp [Spare.read, Spare.write, hk]

/-- What is left can serve the next sum around this one. -/
theorem full_avoids (room : n ≤ s.free) (h : s.Avoids v) : (s.less n).Avoids v := by
  simp only [Spare.Avoids, Spare.less] at *
  omega

theorem empty_avoids (hk : k < n) : (s.less n).Avoids (s.write k v) := by
  simp only [Spare.Avoids, Spare.less, Spare.write, ite_true]
  omega

/-! ### Size and cardinality -/

mutual
/-- The number of values, `spec/reports.md` Rule RP4.1: a sum adds and a product multiplies. Only read for types whose
    size is `packed`; a `cell` has no finite count. -/
def count (κ : Fin n → Nat) : Ty n → Nat
  | .param i => κ i
  | .prim _ l => l
  | .cell => 0
  | .data cs => countSum κ cs
def countProduct (κ : Fin n → Nat) : Fields n → Nat
  | .nil => 1
  | .cons t fs => count κ t * countProduct κ fs
def countSum (κ : Fin n → Nat) : Cases n → Nat
  | .nil => 0
  | .cons fs cs => countProduct κ fs + countSum κ cs
end

/-- `s` has room for `c` values beside its spare patterns: with `free` of the 256 numbers of one byte left out. -/
def Size.Holds (s : Size) (c : Nat) : Prop :=
  match s with
  | .packed b u => 1 ≤ b ∧ u.free ≤ 256 ∧ 256 * c ≤ (256 - u.free) * 256 ^ b
  | .words _ _ => True

/-- Fields of these sizes, with this product of counts. -/
inductive Held : List Size → Nat → Prop where
  | nil : Held [] 1
  | cons {s ss c d} : s.Holds c → Held ss d → Held (s :: ss) (c * d)

/-- Variants of these sizes, with this sum of counts. -/
inductive HeldSum : List (List Size) → Nat → Prop where
  | nil : HeldSum [] 0
  | cons {ss cs c d} : Held ss c → HeldSum cs d → HeldSum (ss :: cs) (c + d)

theorem pow_pos (b : Nat) : 0 < 256 ^ b := Nat.pow_pos (by omega)

theorem pow_mono {a b : Nat} (h : a ≤ b) : 256 ^ a ≤ 256 ^ b := Nat.pow_le_pow_right (by omega) h

theorem fit_ge {b : Nat} (h : b ≤ 8) : b ≤ fit b := by unfold fit; split <;> (try split) <;> (try split) <;> omega
theorem fit_pos (b : Nat) : 1 ≤ fit b := by unfold fit; split <;> (try split) <;> (try split) <;> omega

theorem below_all {c f b : Nat} (h : 256 * c ≤ (256 - f) * 256 ^ b) : c ≤ 256 ^ b := by
  have := Nat.mul_le_mul_right (256 ^ b) (Nat.sub_le 256 f)
  omega

theorem prim_holds {b l : Nat} (hb : 1 ≤ b) (hl : l ≤ 256 ^ b) : (Size.packed b (unused b l)).Holds l := by
  obtain ⟨b, rfl⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
  have pos := pow_pos b
  have used : (l - 1) / 256 ^ b < 256 := by
    rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm, ← Nat.pow_succ]
    have := pow_pos (b + 1)
    omega
  refine ⟨hb, Nat.sub_le _ _, ?_⟩
  simp only [unused, Nat.add_sub_cancel]
  generalize hq : (l - 1) / 256 ^ b = q at *
  rw [show 256 - (256 - (q + 1)) = q + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm 256 l]
  refine Nat.mul_le_mul_right _ ?_
  have := Nat.lt_mul_div_succ (l - 1) pos
  rw [hq, Nat.mul_comm] at this
  omega

theorem better_one (a b : Spare) : better a b = a ∨ better a b = b := by unfold better; split <;> simp

theorem fields_hold {ss : List Size} {c : Nat} (h : Held ss c) : ∀ {b : Nat} (o : Nat), bytes ss = some b →
    (spareIn Size.bytes o ss).free ≤ 256 ∧ 256 * c ≤ (256 - (spareIn Size.bytes o ss).free) * 256 ^ b := by
  induction h with
  | nil => intro b o hb; simp [bytes] at hb; subst hb; simp [spareIn]
  | @cons s ss c d hs _ ih =>
    intro b o hb
    cases s with
    | words m u => simp [bytes] at hb
    | packed a u =>
      simp only [bytes, Option.map_eq_some_iff] at hb
      obtain ⟨b', hb', rfl⟩ := hb
      obtain ⟨_, small, room⟩ := hs
      obtain ⟨small', room'⟩ := ih (o + a) hb'
      show (better (u.shift o) (spareIn Size.bytes (o + a) ss)).free ≤ 256 ∧
        256 * (c * d) ≤ (256 - (better (u.shift o) (spareIn Size.bytes (o + a) ss)).free) * 256 ^ (a + b')
      rw [Nat.pow_add]
      rcases better_one (u.shift o) (spareIn Size.bytes (o + a) ss) with e | e <;> rw [e]
      · have := Nat.mul_le_mul room (below_all room')
        exact ⟨small, by rwa [Nat.mul_assoc, Nat.mul_assoc] at this⟩
      · have := Nat.mul_le_mul (below_all room) room'
        exact ⟨small', by rwa [Nat.mul_left_comm, Nat.mul_left_comm (256 ^ a)] at this⟩

theorem product_holds {ss : List Size} {c : Nat} (h : Held ss c) : (product ss).Holds c := by
  have flat : (product.flat ss).Holds c := by unfold product.flat; split <;> trivial
  unfold product
  split
  · rename_i b hb
    split
    · obtain ⟨small, room⟩ := fields_hold h 0 hb
      exact ⟨fit_pos _, small, Nat.le_trans room (Nat.mul_le_mul_left _ (pow_mono (fit_ge (by assumption))))⟩
    · exact flat
  · exact flat

theorem variants_hold {cs : List (List Size)} {c : Nat} (h : HeldSum cs c) : ∀ {bs : List Nat}, cs.mapM bytes = some bs →
    c ≤ cs.length * 256 ^ bs.foldr max 0 := by
  induction h with
  | nil => simp
  | @cons ss cs c d hs _ ih =>
    intro bs hb
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hb
    obtain ⟨b, hb, bs', hbs, rfl⟩ := hb
    have one := below_all (fields_hold hs 0 hb).2
    have := ih hbs
    have := Nat.mul_le_mul_left cs.length (pow_mono (Nat.le_max_right b (bs'.foldr max 0)))
    have := pow_mono (Nat.le_max_left b (bs'.foldr max 0))
    simp only [List.length_cons, List.foldr_cons, Nat.add_mul]
    omega

theorem tagged_holds {cs : List (List Size)} {c : Nat} (h : HeldSum cs c) : (tagged cs).Holds c := by
  have flat : (tagged.flat cs).Holds c := by unfold tagged.flat; split <;> trivial
  unfold tagged
  split
  · trivial
  · split
    · rename_i bs hb
      split
      · refine ⟨fit_pos _, Nat.sub_le _ _, ?_⟩
        rw [show 256 - (256 - cs.length) = cs.length by omega]
        have := Nat.mul_le_mul_left cs.length (pow_mono (fit_ge (by assumption : 1 + bs.foldr max 0 ≤ 8)))
        refine Nat.le_trans (Nat.mul_le_mul_left 256 (variants_hold h hb)) (Nat.le_trans (Nat.le_of_eq ?_) this)
        rw [Nat.pow_add, Nat.pow_one, Nat.mul_left_comm]
      · exact flat
    · exact flat

theorem few_holds {ss : List Size} {c n : Nat} (h : Held ss c) (hn : few ss = some n) : c ≤ n := by
  unfold few at hn
  split at hn
  · cases h
    simp at hn
    omega
  · have holds := product_holds h
    split at hn
    · rename_i used free e
      rw [e] at holds
      split at hn
      · simp only [Option.some.injEq] at hn
        obtain ⟨_, _, room⟩ := holds
        simp only [Nat.pow_one] at room
        omega
      · cases hn
    · cases hn

theorem all_few {cs : List (List Size)} {c : Nat} (h : HeldSum cs c) : cs.filter (few · |>.isNone) = [] →
    c ≤ small cs := by
  unfold small
  induction h with
  | nil => simp
  | @cons ss cs c d hs _ ih =>
    intro e
    cases hn : few ss with
    | none => simp [hn] at e
    | some n =>
      have := few_holds hs hn
      have := ih (by simpa [hn] using e)
      simp only [List.filterMap_cons, hn, List.sum_cons]
      omega

theorem one_large {cs : List (List Size)} {c : Nat} {ss : List Size} (h : HeldSum cs c) :
    cs.filter (few · |>.isNone) = [ss] → ∃ d, Held ss d ∧ c ≤ d + small cs := by
  unfold small
  induction h with
  | nil => simp
  | @cons ts cs c d hs hcs ih =>
    intro e
    cases hn : few ts with
    | none =>
      simp only [List.filter_cons, hn, Option.isNone_none, ite_true, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      have := all_few hcs e
      unfold small at this
      exact ⟨c, hs, by simp only [List.filterMap_cons, hn]; omega⟩
    | some n =>
      obtain ⟨d', hd, le⟩ := ih (by simpa [hn] using e)
      have := few_holds hs hn
      exact ⟨d', hd, by simp only [List.filterMap_cons, hn, List.sum_cons]; omega⟩

theorem sum_holds {cs : List (List Size)} {c : Nat} (h : HeldSum cs c) : (sum cs).Holds c := by
  unfold sum
  split
  · rename_i hs
    split
    · have := all_few h hs
      refine ⟨Nat.le_refl _, Nat.sub_le _ _, ?_⟩
      simp only [Nat.pow_one]
      omega
    · exact tagged_holds h
  · rename_i ss hs
    split
    · rename_i room
      obtain ⟨d, hd, le⟩ := one_large h hs
      have := product_holds hd
      revert room this
      cases product ss with
      | words => intros; trivial
      | packed b u =>
        rintro room ⟨hb, _, fits⟩
        generalize small cs = t at *
        simp only [Size.spare] at room
        refine ⟨hb, by simp only [Spare.less]; omega, ?_⟩
        have := Nat.mul_le_mul_left t (pow_mono hb)
        simp only [Spare.less]
        rw [show 256 - (u.free - t) = (256 - u.free) + t by omega, Nat.add_mul]
        omega
    · exact tagged_holds h
  · exact tagged_holds h

mutual
/-- Each `prim` in it has as many values as its bytes can tell apart, or fewer. -/
def Ty.Real : Ty n → Prop
  | .prim b l => 1 ≤ b ∧ l ≤ 256 ^ b
  | .data cs => cs.Real
  | _ => True
def Fields.Real : Fields n → Prop
  | .nil => True
  | .cons t fs => t.Real ∧ fs.Real
def Cases.Real : Cases n → Prop
  | .nil => True
  | .cons fs cs => fs.Real ∧ cs.Real
end

mutual
/-- **A size has room for the type's cardinality** beside the patterns it calls spare: a sum of `c` values and `k` more
    fits where the `c` are if `k` are spare. -/
theorem count_fits {ρ : Fin n → Size} {κ : Fin n → Nat} (h : ∀ i, (ρ i).Holds (κ i)) : ∀ t : Ty n, t.Real →
    (size ρ t).Holds (count κ t)
  | .param i, _ => by simpa [size, count] using h i
  | .prim b l, r => by
    simp only [Ty.Real] at r
    simpa [size, count] using prim_holds r.1 r.2
  | .cell, _ => by simp [size, reference, Size.Holds]
  | .data cs, r => by simpa [size, count] using sum_holds (sum_fits h cs (by simpa [Ty.Real] using r))
theorem product_fits {ρ : Fin n → Size} {κ : Fin n → Nat} (h : ∀ i, (ρ i).Holds (κ i)) : ∀ fs : Fields n, fs.Real →
    Held (sizes ρ fs) (countProduct κ fs)
  | .nil, _ => by simpa [sizes, countProduct] using Held.nil
  | .cons t fs, r => by
    simp only [Fields.Real] at r
    simpa [sizes, countProduct] using Held.cons (count_fits h t r.1) (product_fits h fs r.2)
theorem sum_fits {ρ : Fin n → Size} {κ : Fin n → Nat} (h : ∀ i, (ρ i).Holds (κ i)) : ∀ cs : Cases n, cs.Real →
    HeldSum (table ρ cs) (countSum κ cs)
  | .nil, _ => by simpa [table, countSum] using HeldSum.nil
  | .cons fs cs, r => by
    simp only [Cases.Real] at r
    simpa [table, countSum] using HeldSum.cons (product_fits h fs r.1) (sum_fits h cs r.2)
end

/-! ## The words of a cell -/

/-- The words of a cell that its reference map describes (Rule PR3.1). -/
def described : Nat := 32

/-- The most words of a field that are in a cell of `n` fields: all that data has, or an equal part of the described
    words where that is less. -/
def room (n : Nat) : Nat := if n ≤ described then min most (described / n) else 1

/-- A field of size `s` in a cell with room for `r` words of it: in place, or behind a pointer to a cell of its own. -/
def kept (r : Nat) (s : Size) : Size := if s.count ≤ r then s else reference

/-- How a cell stores fields of these sizes. -/
def stored (ss : List Size) : List Size := ss.map (kept (room ss.length))

theorem room_pos {n : Nat} (h : 0 < n) : 1 ≤ room n := by
  unfold room
  split
  · have : 1 ≤ described / n := (Nat.one_le_div_iff h).2 ‹_›
    simp only [most]
    omega
  · omega

theorem kept_count {r : Nat} (h : 1 ≤ r) (s : Size) : (kept r s).count ≤ r := by
  unfold kept
  split
  · assumption
  · exact h

/-- **Whether a field is in place follows from its own size and the number of fields.** Generic code that does not know
    the other fields' types decides it as code that does. -/
theorem stored_alone (ss : List Size) (k : Nat) : (stored ss)[k]? = ss[k]?.map (kept (room ss.length)) := by
  simp [stored]

theorem joined_le {r : Nat} : ∀ {ss : List Size}, (∀ s ∈ ss, s.count ≤ r) → (joined ss).length ≤ ss.length * r
  | [], _ => by simp [joined]
  | s :: ss, h => by
    have := joined_le (ss := ss) fun t ht => h t (by simp [ht])
    have := h s (by simp)
    rw [joined_cons, List.length_cons, Nat.succ_mul]
    omega

/-- **No cell passes its map**, whatever its type arguments are, if it has no more fields than the map has words. The
    number of fields is in the declaration, so generic code cannot meet a cell that does not fit. -/
theorem stored_fits {ss : List Size} (h : ss.length ≤ described) : (joined (stored ss)).length ≤ described := by
  by_cases empty : ss = []
  · subst empty; simp [stored, joined]
  have pos : 0 < ss.length := List.length_pos_iff.2 empty
  have each : ∀ s ∈ stored ss, s.count ≤ room ss.length := by
    intro s hs
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hs
    exact kept_count (room_pos pos) t
  have len : (stored ss).length = ss.length := by simp [stored]
  have := joined_le each
  have small : room ss.length ≤ described / ss.length := by
    unfold room
    rw [ite_eq_left h]
    omega
  have := Nat.mul_le_mul_left ss.length small
  have := Nat.mul_div_le described ss.length
  rw [len] at *
  omega

/-- Where a cell has few fields, all are in place: up to four of them with eight words each. -/
theorem stored_in_place {ss : List Size} (small : ∀ s ∈ ss, s.Small) (few : ss.length ≤ described / most) :
    stored ss = ss := by
  have full : ss ≠ [] → room ss.length = most := by
    intro h
    have pos : 0 < ss.length := List.length_pos_iff.2 h
    have : most ≤ described / ss.length := by
      rw [Nat.le_div_iff_mul_le pos]
      simp only [most, described] at *
      omega
    unfold room
    rw [ite_eq_left (by simp only [most, described] at *; omega)]
    omega
  unfold stored
  conv => rhs; rw [← List.map_id ss]
  apply List.map_congr_left
  intro s hs
  have := (small s hs).2
  unfold kept
  rw [full (List.ne_nil_of_mem hs), ite_eq_left (by simpa [most] using this)]
  rfl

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
def cases : List (List (Ty n)) → Cases n := List.foldr (fun fs cs => .cons (fields fs) cs) .nil
def record (fs : List (Ty n)) : Ty n := .data (cases [fs])
def bool : Ty n := .prim 1 2
def order : Ty n := .data (cases [[], [], []])
def u8 : Ty n := .prim 1 (2 ^ 8)
def char : Ty n := .prim 4 0x110000
def u64 : Ty n := .prim 8 (2 ^ 64)
def string : Ty n := .cell
/-- The prelude's `Raster`, a `Grid`: a width, a height and an array. -/
def grid : Ty n := record [u64, u64, .cell]
/-- `data Wave: Wave(re: Image, im: Image)` of `bench/programs/arrays/mri_sense.fixed`. -/
def wave : Ty n := record [grid, grid]
/-- `Pair of (A, B)`, for any two types. -/
def pair : Ty 2 := record [.param 0, .param 1]
/-- `Maybe of A`. -/
def maybe : Ty 1 := .data (cases [[.param 0], []])
/-- `data Outcome of (A, B): Good(value: A) | Bad(error: B)`. -/
def outcome : Ty 2 := .data (cases [[.param 0], [.param 1]])

def closed : Fin 0 → Size := Fin.elim0
def one (a : Ty 0) : Fin 1 → Size := fun _ => size closed a
def two (a b : Ty 0) : Fin 2 → Size := fun i => size closed (if i = 0 then a else b)

example : (size closed wave).map = [false, false, true, false, false, true] := by decide
example : (size (two wave u64) pair).map = [false, false, true, false, false, true, false] := by decide
/-- Two small fields are still an immediate, and a record of one field is that field. -/
example : (size (two u8 u8) pair).bytes = 2 ∧ size closed (record [string]) = reference := by decide
/-- Two `Wave`s pass the limit: such a pair is a cell, for generic code too. -/
example : size (two wave wave) pair = reference := by decide

/-- `Maybe` of a type without a spare pattern is one more than the type: a byte, or a word. -/
example : (size (one u8) maybe).bytes = 2 ∧ (size (one u64) maybe).map = [false, false] := by decide
/-- Of a type with one it is as large as the type. -/
example : (size (one bool) maybe).bytes = 1 ∧ (size (one char) maybe).bytes = 4 ∧ (size (one string) maybe).map = [true] ∧
    (size (one wave) maybe).map = (size closed wave).map := by decide
/-- `Maybe of Maybe of bool` has four values, and so has its byte: 252 patterns are left. -/
example : size (fun _ => size (one bool) maybe) maybe = .packed 1 ⟨0, 4, 252⟩ := by decide
/-- `Outcome of (bool, Order)` has five values, in one byte. An error of three values needs no tag beside a string. -/
example : size (two bool order) outcome = .packed 1 ⟨0, 5, 251⟩ ∧
    size (two string order) outcome = .words [true] ⟨0, 3, 253⟩ := by decide
/-- Two variants with fields share words where their kinds agree: a tag, a number and a string, or a `Wave` and an error
    that lies on its first array. -/
example : (size (two u64 string) outcome).map = [false, false, true] ∧
    (size (two wave string) outcome).map = [false, false, false, true, false, false, true] ∧
    (place (overlaid [sizes (two wave string) (fields [.param 0])]) 1 [reference]).2 = [3] := by decide

/-- Five `Wave`s in one cell, as a closure may hold, are in place. Of six, which have room for five words each, every one
    is behind a pointer. -/
example : (stored (List.replicate 5 (size closed wave))).map Size.count = [6, 6, 6, 6, 6] ∧
    (stored (List.replicate 6 (size closed wave))).map Size.count = [1, 1, 1, 1, 1, 1] := by decide

end Fixed.Layout
