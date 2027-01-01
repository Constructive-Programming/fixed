/- Measures: why a recursion that `spec/type_system.md` Rule 7.4.h accepts ends.

   A state is a function of the cycle with its arguments; `call s t` says that `s` calls `t`. A measure is an integer
   for each state. At a call it falls, or it does not rise, and it has a least value (`finite`). A weight is one, and what a `fold`
   says of it is below. Not modelled: how the prover shows this, and which measures the compiler tries. -/
namespace Fixed.Measure

variable {S : Type}

/-- No endless chain of calls starts anywhere. -/
def Ends (call : S → S → Prop) : Prop := ∀ s, Acc (fun t s => call s t) s

/-- **A measure removes the calls at which it falls.** If it rises at no call, and the calls at which it does not fall
    end by themselves, all calls end. Used once for each measure, this is the check of the rule. -/
theorem remove {call : S → S → Prop} (m : S → Int) (kept : S → S → Prop)
    (steps : ∀ s t, call s t → (0 ≤ m s ∧ m t < m s) ∨ (m t ≤ m s ∧ kept s t)) (rest : Ends kept) : Ends call := by
  suffices h : ∀ (n : Nat) s, (m s + 1).toNat ≤ n → Acc (fun t s => call s t) s from fun s => h _ s (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro s
    induction rest s with
    | intro s _ ih =>
      intro hs
      refine ⟨_, fun t c => ?_⟩
      rcases steps s t c with ⟨h0, _⟩ | ⟨le, k⟩
      · omega
      · exact ih t k (by omega)
  | succ n outer =>
    intro s
    induction rest s with
    | intro s _ ih =>
      intro hs
      refine ⟨_, fun t c => ?_⟩
      rcases steps s t c with ⟨h0, lt⟩ | ⟨le, k⟩
      · exact outer t (by omega)
      · exact ih t k (by omega)

theorem nothing : Ends (fun _ _ : S => False) := fun s => ⟨s, fun _ h => h.elim⟩

/-- One measure that falls at every call. -/
theorem one {call : S → S → Prop} (m : S → Int) (h : ∀ s t, call s t → 0 ≤ m s ∧ m t < m s) : Ends call :=
  remove m _ (fun s t c => .inl (h s t c)) nothing

/-- **An integer made of machine integers needs no 0.** It has finitely many values, so a least one, and may start
    anywhere. This is the check of the rule for each integer; one that rises is `-m`, with its greatest value. -/
theorem finite {call : S → S → Prop} (m : S → Int) (least : Int) (low : ∀ s, least ≤ m s) (kept : S → S → Prop)
    (steps : ∀ s t, call s t → m t < m s ∨ (m t ≤ m s ∧ kept s t)) (rest : Ends kept) : Ends call :=
  remove (fun s => m s - least) kept
    (fun s t c => (steps s t c).imp (fun h => ⟨by have := low s; omega, by omega⟩) (fun h => ⟨by omega, h.2⟩)) rest

/-- A machine integer from `lo` to `hi`. -/
abbrev Machine (lo hi : Int) := { n : Int // lo ≤ n ∧ n ≤ hi }

/-- `spin(n + 1)` with no test: the call is made only where the sum fits, since the addition aborts otherwise. -/
theorem spin_ends (lo hi : Int) : Ends fun (s t : Machine lo hi) => t.1 = s.1 + 1 :=
  finite (fun s => -s.1) (-hi) (fun s => by have := s.2; omega) _ (fun s t h => .inl (by omega)) nothing

/-- `spin(n - 1)`, also from below 0. -/
theorem spin_down_ends (lo hi : Int) : Ends fun (s t : Machine lo hi) => t.1 = s.1 - 1 :=
  finite (fun s => s.1) lo (fun s => s.2.1) _ (fun s t h => .inl (by omega)) nothing

/-- `spin(n.wrappingAdd(1))` goes round for ever, so `T027` is right: here on a type of two values. -/
theorem wrap_spins : ¬Ends fun (s t : Machine 0 1) => t.1 = (s.1 + 1) % 2 := by
  intro e
  have : ∀ s, Acc (fun (t s : Machine 0 1) => t.1 = (s.1 + 1) % 2) s → False := by
    intro s h
    induction h with
    | intro s _ ih => exact ih ⟨(s.1 + 1) % 2, by omega⟩ rfl
  exact this ⟨0, by omega⟩ (e _)

/-- Counting up: `if i >= n: i else: upTo(i + 1, n)`. -/
example : Ends fun (s t : Int × Int) => s.1 < s.2 ∧ t = (s.1 + 1, s.2) :=
  one (fun s => s.2 - s.1) (by rintro ⟨i, n⟩ _ ⟨h, rfl⟩; simp only at *; omega)

/-- Two counters: the next column, or the first of the next row. `h - y` removes the second call. -/
example (w h : Int) : Ends fun (s t : Int × Int) =>
    s.2 < h ∧ ((s.1 < w ∧ t = (s.1 + 1, s.2)) ∨ (w ≤ s.1 ∧ t = (0, s.2 + 1))) :=
  remove (fun s => h - s.2) (fun s t => s.1 < w ∧ t = (s.1 + 1, s.2))
    (by
      rintro ⟨x, y⟩ _ ⟨hy, ⟨hx, rfl⟩ | ⟨_, rfl⟩⟩
      · exact .inr ⟨Int.le_refl _, hx, rfl⟩
      · left; simp only at *; omega)
    (one (fun s => w - s.1) (by rintro ⟨x, y⟩ _ ⟨hx, rfl⟩; simp only at *; omega))

/-- `f(x + 1, 0)` and `f(0, y + 1)` in one function: each call sets the other's counter back, so `T027` is right. -/
theorem resets : ¬Ends fun (s t : Int × Int) => t = (s.1 + 1, 0) ∨ t = (0, s.2 + 1) := by
  intro e
  have : ∀ s, Acc (fun (t s : Int × Int) => t = (s.1 + 1, 0) ∨ t = (0, s.2 + 1)) s → False := by
    intro s h
    induction h with
    | intro s _ ih => exact ih _ (.inl rfl)
  exact this (0, 0) (e _)

/-- **Filling an array.** `f(a.set(i, v), i + 1)` up to `a.size()` ends, given that `set` keeps the size. -/
theorem fill_ends {A : Type} (size : A → Int) (set : A → Int → A) (keeps : ∀ a i, size (set a i) = size a) :
    Ends fun (s t : A × Int) => s.2 < size s.1 ∧ t = (set s.1 s.2, s.2 + 1) :=
  one (fun s => size s.1 - s.2) (by rintro ⟨a, i⟩ _ ⟨h, rfl⟩; simp only [keeps] at *; omega)

/-- A node with a list of children: `data Rose: Rose(kids: List of Rose)`. -/
inductive Rose where
  | node (kids : List Rose)

/-- **Children in a list.** An element of a list that is a part of a value is a part of it too. So a recursion over the
    children ends. -/
theorem kids_end : Ends fun (s t : Rose) => ∃ kids, s = .node kids ∧ t ∈ kids :=
  one (fun s => sizeOf s) (by
    rintro _ t ⟨kids, rfl, h⟩
    have := List.sizeOf_lt_of_mem h
    simp only [Rose.node.sizeOf_spec]; omega)

/-- **The weight of what a `fold` of a list gives.** If the step adds at most one element, the result is no longer than
    the list and the first value together. -/
theorem fold_list {A B : Type} (step : A → List B → List B) (init : List B)
    (adds : ∀ a r, (step a r).length ≤ r.length + 1) (xs : List A) :
    (xs.foldr step init).length ≤ xs.length + init.length := by
  induction xs with
  | nil => simp
  | cons a t ih => have := adds a (t.foldr step init); simp only [List.foldr_cons, List.length_cons]; omega

/-- A quicksort calls itself with elements of the tail. -/
theorem quick_ends (small : Int → Int → Bool) :
    Ends fun (s t : List Int) => ∃ h r, s = h :: r ∧ t = r.foldr (fun x k => if small h x then x :: k else k) [] :=
  one (fun s => s.length) (by
    rintro _ _ ⟨h, r, rfl, rfl⟩
    have := fold_list (fun x k => if small h x then x :: k else k) [] (by intro a k; split <;> simp) r
    simp only [List.length_cons, List.length_nil] at *; omega)

/-- A node weighs as many as it has branches, and what these weigh. -/
inductive Bin where
  | leaf
  | node (l r : Bin)

def Bin.weight : Bin → Nat
  | leaf => 0
  | node l r => 2 + l.weight + r.weight

def Bin.fold {R : Type} (leaf : R) (node : R → R → R) : Bin → R
  | .leaf => leaf
  | .node l r => node (l.fold leaf node) (r.fold leaf node)

/-- **The weight of what a derived `fold` gives.** `more` is what the step for a leaf gives. The one for a node may use
    each result once at most (`p`, `q`), and gives `more` for each it uses and what else it makes, `c`, no more in all
    than a node weighs and `more`. Then the result weighs at most the tree and `more`. -/
theorem fold_tree (atLeaf : Bin) (atNode : Bin → Bin → Bin) (c p q : Nat) (hp : p ≤ 1) (hq : q ≤ 1)
    (gives : ∀ l r, (atNode l r).weight ≤ c + p * l.weight + q * r.weight)
    (fits : c + (p + q) * atLeaf.weight ≤ 2 + atLeaf.weight) (t : Bin) :
    (t.fold atLeaf atNode).weight ≤ t.weight + atLeaf.weight := by
  induction t with
  | leaf => simp [Bin.fold]
  | node l r hl hr =>
    have := gives (l.fold atLeaf atNode) (r.fold atLeaf atNode)
    simp only [Bin.fold, Bin.weight]
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> omega

end Fixed.Measure
