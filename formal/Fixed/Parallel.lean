/- The result of a forked `tabulate` (spec/quantities.md Q5.13.c): whatever order the lanes take the
   elements in, the join gives what the sequential loop gives, or fails as it fails.

   An element is a function of its index that ends with a value or an abort. That it ends is an
   assumption about the lanes, which a row without `Diverge` gives, and so is that it depends on
   nothing else: `Memory/Runtime/Lanes.lean` proves that no lane touches what another one owns. The
   lanes of a tree `fold` or `unfold` are elements too, numbered in sequential order, and so are the
   arguments of a `par`, whose types differ (`par_same`). -/
namespace Fixed.Parallel

variable {α ε : Type} {f : Nat → Except ε α} {n : Nat}

/-- The sequential loop, for `n` elements from `i`: it stops at the first abort. -/
def sequential (f : Nat → Except ε α) : Nat → Nat → Except ε (List α)
  | _, 0 => .ok []
  | i, n + 1 => match f i with
    | .error e => .error e
    | .ok v => (sequential f (i + 1) n).map (v :: ·)

/-- What the lanes share: the elements written, and the lowest index known to abort. A lane records
    the index only; the join runs that element again, so no abort crosses from a lane. -/
structure Shared (α : Type) where
  elems : Nat → Option α
  failed : Option Nat

def Shared.empty : Shared α := ⟨fun _ => none, none⟩

/-- One element of some lane. It may be skipped once a lower index is known to abort. A lane that has
    not seen the record yet, or never looks, computes it. -/
inductive Event where
  | compute (i : Nat) | skip (i : Nat)
  deriving DecidableEq, Repr

def Event.index : Event → Nat
  | .compute i | .skip i => i

def lower (i : Nat) : Option Nat → Nat
  | none => i
  | some j => min i j

def step (f : Nat → Except ε α) (s : Shared α) : Event → Option (Shared α)
  | .compute i => match f i with
    | .ok v => some { s with elems := fun j => if j = i then some v else s.elems j }
    | .error _ => some { s with failed := some (lower i s.failed) }
  | .skip i => if s.failed.any (· < i) then some s else none

def run (f : Nat → Except ε α) (s : Shared α) : List Event → Option (Shared α)
  | [] => some s
  | e :: es => (step f s e).bind (run f · es)

/-- The join: the element with the lowest recorded index again, or all the elements. -/
def join (f : Nat → Except ε α) (n : Nat) (s : Shared α) : Except ε (List α) :=
  match s.failed with
  | some i => (f i).map fun _ => []
  | none => .ok ((List.range n).filterMap s.elems)

/-- What the record says about the elements `seen` so far. -/
structure Sound (f : Nat → Except ε α) (s : Shared α) (seen : List Nat) : Prop where
  failed : ∀ i, s.failed = some i → i ∈ seen ∧ ∃ e, f i = .error e
  elems : ∀ i v, s.elems i = some v → f i = .ok v
  seen : ∀ i ∈ seen, (∃ v, s.elems i = some v) ∨ ∃ j, s.failed = some j ∧ j ≤ i

theorem step_sound {s s' : Shared α} {seen} {e : Event} (h : Sound f s seen) (hs : step f s e = some s') :
    Sound f s' (e.index :: seen) := by
  cases e with
  | skip i =>
    simp only [step] at hs
    split at hs
    · next ha =>
      cases hs
      obtain ⟨j, hj, lt⟩ := (Option.any_eq_true _ _).mp ha
      refine ⟨fun k hk => ⟨.tail _ (h.failed k hk).1, (h.failed k hk).2⟩, h.elems, fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact .inr ⟨j, hj, Nat.le_of_lt (by simpa [Event.index] using lt)⟩
      · exact h.seen k hk
    · cases hs
  | compute i =>
    simp only [step] at hs
    split at hs <;> cases hs
    · next v hv =>
      refine ⟨fun k hk => ⟨.tail _ (h.failed k hk).1, (h.failed k hk).2⟩, fun k w hw => ?_, fun k hk => ?_⟩
      · by_cases e : k = i
        · subst e; simp only [ite_true, Option.some.injEq] at hw; exact hw ▸ hv
        · simp only [e, ite_false] at hw; exact h.elems k w hw
      · by_cases e : k = i
        · exact .inl ⟨v, by simp [e]⟩
        · rcases List.mem_cons.mp hk with hk | hk
          · exact absurd hk e
          · simpa [e] using h.seen k hk
    · next e he =>
      have le : lower i s.failed ≤ i := by cases s.failed <;> simp [lower]; exact Nat.min_le_left ..
      refine ⟨fun k hk => ?_, h.elems, fun k hk => ?_⟩
      · cases hk
        cases hf : s.failed with
        | none => exact ⟨.head _, e, he⟩
        | some j =>
          simp only [lower]
          rcases Nat.le_total i j with hij | hij
          · rw [Nat.min_eq_left hij]; exact ⟨.head _, e, he⟩
          · rw [Nat.min_eq_right hij]; exact ⟨.tail _ (h.failed j hf).1, (h.failed j hf).2⟩
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact .inr ⟨_, rfl, le⟩
        · refine (h.seen k hk).imp id fun ⟨j, hj, hl⟩ => ⟨_, rfl, ?_⟩
          simp only [hj, lower]; exact Nat.le_trans (Nat.min_le_right ..) hl

theorem run_sound : ∀ (es : List Event) {s s' : Shared α} {seen}, Sound f s seen → run f s es = some s' →
    ∃ seen', Sound f s' seen' ∧ (∀ i ∈ es.map Event.index, i ∈ seen') ∧
      (∀ i ∈ seen, i ∈ seen') ∧ ∀ i ∈ seen', i ∈ seen ∨ i ∈ es.map Event.index
  | [], s, _, seen, h, r => by cases r; exact ⟨seen, h, by simp, fun _ => id, fun _ => .inl⟩
  | e :: es, s, s', seen, h, r => by
    obtain ⟨s1, h1, r⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨seen', h', new, old, only⟩ := run_sound es (step_sound h h1) r
    refine ⟨seen', h', fun i hi => ?_, fun i hi => old i (.tail _ hi), fun i hi => ?_⟩
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact old _ (.head _)
      · exact new i hi
    · rcases only i hi with hi | hi
      · rcases List.mem_cons.mp hi with rfl | hi
        · exact .inr (.head _)
        · exact .inl hi
      · exact .inr (.tail _ hi)

theorem sequential_ok (g : Nat → Option α) : ∀ (n i : Nat),
    (∀ k, i ≤ k → k < i + n → ∃ v, g k = some v ∧ f k = .ok v) →
    sequential f i n = .ok ((List.range' i n).filterMap g)
  | 0, _, _ => rfl
  | n + 1, i, h => by
    obtain ⟨v, hg, hf⟩ := h i (Nat.le_refl i) (by omega)
    have := sequential_ok g n (i + 1) fun k h1 h2 => h k (by omega) (by omega)
    simp [sequential, hf, this, List.range'_succ, hg, Except.map]

theorem sequential_error {e : ε} {j : Nat} (hj : f j = .error e) : ∀ (n i : Nat), i ≤ j → j < i + n →
    (∀ k, i ≤ k → k < j → ∃ v, f k = .ok v) → sequential f i n = .error e
  | 0, _, h1, h2, _ => by omega
  | n + 1, i, h1, h2, h => by
    by_cases he : i = j
    · subst he; simp [sequential, hj]
    · obtain ⟨v, hf⟩ := h i (Nat.le_refl i) (by omega)
      have := sequential_error hj n (i + 1) (by omega) (by omega) fun k h3 h4 => h k (by omega) h4
      simp [sequential, hf, this, Except.map]

/-- What a complete run knows, `n` elements each computed or skipped: every value, or the first abort. -/
theorem run_ends {es : List Event} {s : Shared α} (r : run f .empty es = some s)
    (all : ∀ i, i ∈ es.map Event.index ↔ i < n) :
    (s.failed = none ∧ ∀ k, k < n → ∃ v, s.elems k = some v ∧ f k = .ok v) ∨
      ∃ j e, s.failed = some j ∧ j < n ∧ f j = .error e ∧ ∀ k, k < j → ∃ v, f k = .ok v := by
  obtain ⟨seen, h, new, _, only⟩ := run_sound es
    (⟨by simp [Shared.empty], by simp [Shared.empty], by simp⟩ : Sound f .empty []) r
  cases hf : s.failed with
  | none =>
    refine .inl ⟨rfl, fun k hk => ?_⟩
    rcases h.seen k (new k ((all k).mpr hk)) with ⟨v, hv⟩ | ⟨j, hj, _⟩
    · exact ⟨v, hv, h.elems k v hv⟩
    · simp [hf] at hj
  | some j =>
    obtain ⟨hj, e, he⟩ := h.failed j hf
    have lt : j < n := (all j).mp ((only j hj).resolve_left (by simp))
    refine .inr ⟨j, e, rfl, lt, he, fun k hk => ?_⟩
    rcases h.seen k (new k ((all k).mpr (by omega))) with ⟨v, hv⟩ | ⟨i, hi, le⟩
    · exact ⟨v, h.elems k v hv⟩
    · rw [hf] at hi; cases hi; omega

/-- **Same result.** `es` is what all the lanes did, in the order it happened: any split into chunks,
    any interleaving. If every element below `n`, and no other, was computed or skipped, the join is
    the sequential loop: the same elements in the same places, or the abort of the lowest index. -/
theorem same_result {es : List Event} {s : Shared α} (r : run f .empty es = some s)
    (all : ∀ i, i ∈ es.map Event.index ↔ i < n) : join f n s = sequential f 0 n := by
  rcases run_ends r all with ⟨hf, h⟩ | ⟨j, e, hf, lt, he, h⟩
  · simp only [join, hf]
    rw [sequential_ok s.elems n 0 fun k _ hk => h k (by omega), List.range_eq_range']
  · simp only [join, hf, he, Except.map]
    exact (sequential_error he n 0 (Nat.zero_le j) (by omega) fun k _ hk => h k hk).symm

/-! ## `par`

   `par f(a, b, c)` computes the arguments in lanes and then makes the call (Rule Q5.13.e). Each argument
   has a type of its own. One that is no lane, such as a name, is an element that the parent computes. -/

variable {T : Nat → Type} {β : Type}

/-- The first `n` arguments, from left to right: the first abort ends it. -/
def arguments (arg : ∀ i, Except ε (T i)) : ∀ n, Except ε (∀ i : Fin n, T i)
  | 0 => .ok fun i => i.elim0
  | n + 1 => (arguments arg n).bind fun vs => (arg n).map fun v i =>
      if h : i.val < n then vs ⟨i, h⟩ else (show n = i.val by omega) ▸ v

/-- The call without `par`. -/
def call (arg : ∀ i, Except ε (T i)) (n : Nat) (callee : (∀ i : Fin n, T i) → Except ε β) : Except ε β :=
  (arguments arg n).bind callee

/-- What the lanes compute: argument `i`, and which one it is. -/
def element (arg : ∀ i, Except ε (T i)) (i : Nat) : Except ε (Σ i, T i) := (arg i).map (⟨i, ·⟩)

/-- The slot of argument `i`, read at its type; `none` if it is not filled, or with something else. -/
def slot (s : Shared (Σ i, T i)) (i : Nat) : Option (T i) :=
  (s.elems i).bind fun v => if h : v.1 = i then some (h ▸ v.2) else none

def slots (s : Shared (Σ i, T i)) : ∀ n, Option (∀ i : Fin n, T i)
  | 0 => some fun i => i.elim0
  | n + 1 => (slots s n).bind fun vs => (slot s n).map fun v i =>
      if h : i.val < n then vs ⟨i, h⟩ else (show n = i.val by omega) ▸ v

/-- The join of a `par`: the argument with the lowest recorded index again, or the call with what is in
    the slots. `none` where it has nothing to go on with. -/
def parCall (arg : ∀ i, Except ε (T i)) (n : Nat) (callee : (∀ i : Fin n, T i) → Except ε β)
    (s : Shared (Σ i, T i)) : Option (Except ε β) :=
  match s.failed with
  | some i => match arg i with
    | .error e => some (.error e)
    | .ok _ => none
  | none => (slots s n).map callee

theorem element_ok {arg : ∀ i, Except ε (T i)} {i : Nat} {v} (h : element arg i = .ok v) :
    ∃ w, arg i = .ok w ∧ v = ⟨i, w⟩ := by
  unfold element at h
  cases ha : arg i with
  | error e => simp [ha, Except.map] at h
  | ok w => simp only [ha, Except.map, Except.ok.injEq] at h; exact ⟨w, rfl, h.symm⟩

theorem element_error {arg : ∀ i, Except ε (T i)} {i : Nat} {e} (h : element arg i = .error e) :
    arg i = .error e := by
  unfold element at h
  cases ha : arg i with
  | error e' => simpa [ha, Except.map] using h
  | ok w => simp [ha, Except.map] at h

theorem arguments_ok {arg : ∀ i, Except ε (T i)} {s : Shared (Σ i, T i)} : ∀ n,
    (∀ k, k < n → ∃ v, s.elems k = some v ∧ element arg k = .ok v) →
    ∃ vs, slots s n = some vs ∧ arguments arg n = .ok vs
  | 0, _ => ⟨_, rfl, rfl⟩
  | n + 1, h => by
    obtain ⟨vs, h1, h2⟩ := arguments_ok n fun k hk => h k (by omega)
    obtain ⟨v, hs, he⟩ := h n (by omega)
    obtain ⟨w, hw, rfl⟩ := element_ok he
    exact ⟨_, by simp [slots, h1, slot, hs]; rfl, by simp [arguments, h2, hw, Except.bind, Except.map]⟩

theorem arguments_error {arg : ∀ i, Except ε (T i)} {j : Nat} {e} (he : arg j = .error e) : ∀ n, j < n →
    (∀ k, k < j → ∃ v, arg k = .ok v) → arguments arg n = .error e
  | 0, lt, _ => by omega
  | n + 1, lt, h => by
    by_cases hj : j = n
    · subst hj
      have : ∀ m, m ≤ j → ∃ vs, arguments arg m = .ok vs := fun m => by
        induction m with
        | zero => exact fun _ => ⟨_, rfl⟩
        | succ m ih =>
          intro hm
          obtain ⟨vs, hv⟩ := ih (by omega)
          obtain ⟨w, hw⟩ := h m (by omega)
          exact ⟨_, by simp [arguments, hv, hw, Except.bind, Except.map]; rfl⟩
      obtain ⟨vs, hv⟩ := this j (Nat.le_refl _)
      simp [arguments, hv, he, Except.bind, Except.map]
    · simp [arguments, arguments_error he n (by omega) h, Except.bind]

/-- **`par` changes no result.** Whatever order the lanes ran in, the join has what it needs, and ends as
    the call without `par`: with its result, its abort, or the abort of the first argument that has one. -/
theorem par_same {arg : ∀ i, Except ε (T i)} {callee : (∀ i : Fin n, T i) → Except ε β}
    {es : List Event} {s : Shared (Σ i, T i)} (r : run (element arg) .empty es = some s)
    (all : ∀ i, i ∈ es.map Event.index ↔ i < n) : parCall arg n callee s = some (call arg n callee) := by
  rcases run_ends r all with ⟨hf, h⟩ | ⟨j, e, hf, lt, he, h⟩
  · obtain ⟨vs, h1, h2⟩ := arguments_ok n h
    simp [parCall, hf, h1, call, h2, Except.bind]
  · have he := element_error he
    have := arguments_error he n lt fun k hk => by
      obtain ⟨v, hv⟩ := h k hk
      obtain ⟨w, hw, _⟩ := element_ok hv
      exact ⟨w, hw⟩
    simp [parCall, hf, he, call, this, Except.bind]

/-! ## Examples -/

/-- Elements 2 and 5 abort. -/
def sample (i : Nat) : Except String Nat := if i = 2 ∨ i = 5 then .error s!"at {i}" else .ok (10 * i)

/-- The failed index and the join, for three lanes of two elements. -/
def outcome (es : List Event) : Option (Option Nat × Except String (List Nat)) :=
  (run sample .empty es).map fun s => (s.failed, join sample 6 s)

/- The last lane aborts first, at 5. The lane of 2 has a lower index, so it goes on; 3 may then be
   skipped. The abort is that of 2, as in the loop. -/
example : (outcome [.compute 4, .compute 5, .compute 0, .compute 2, .skip 3, .compute 1]).map Prod.fst =
    some (some 2) := by decide

/- An abort at 5 is no reason to skip 2. -/
example : (run sample .empty [.compute 5, .skip 2]).isNone := by decide

/-- Three arguments of three types; the second aborts if `bad`. -/
def Three : Nat → Type
  | 0 => Nat
  | 1 => Bool
  | _ => String
def three (bad : Bool) : ∀ i, Except String (Three i)
  | 0 => .ok (7 : Nat)
  | 1 => if bad then .error "second" else .ok true
  | n + 2 => if bad then .error "third" else .ok (show Three (n + 2) from "x")
def row (vs : ∀ i : Fin 3, Three i) : Except String (Nat × Bool × String) := .ok (vs 0, vs 1, vs 2)
def ran (bad : Bool) (es : List Event) : Option (Except String (Nat × Bool × String)) :=
  (run (element (three bad)) .empty es).bind (parCall (three bad) 3 row)

example : ran false [.compute 2, .compute 0, .compute 1] = some (.ok (7, true, "x")) := by rfl

/- The third aborts first in time; the abort is that of the second. -/
example : ran true [.compute 2, .compute 0, .compute 1] = some (.error "second") := by rfl

end Fixed.Parallel
