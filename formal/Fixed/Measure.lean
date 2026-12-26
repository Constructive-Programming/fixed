/- Measures: why a recursion that `spec/type_system.md` Rule 7.4.h accepts ends.

   A state is a function of the cycle with its arguments; `call s t` says that `s` calls `t`. A measure is an integer
   for each state. At a call it falls, being 0 or above before, or it does not rise. Not modelled: how the prover
   shows this, and which measures the compiler tries. -/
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

/-- **Filling an array.** `f(a.set(i, v), i + 1)` up to `a.size()` ends, given that `set` keeps the size. The compiler
    refuses it (`T027`, gap 13 of `docs/feature-matrix.md`) as it does not read the size of that argument. -/
theorem fill_ends {A : Type} (size : A → Int) (set : A → Int → A) (keeps : ∀ a i, size (set a i) = size a) :
    Ends fun (s t : A × Int) => s.2 < size s.1 ∧ t = (set s.1 s.2, s.2 + 1) :=
  one (fun s => size s.1 - s.2) (by rintro ⟨a, i⟩ _ ⟨h, rfl⟩; simp only [keeps] at *; omega)

/-- A node with a list of children: `data Rose: Rose(kids: List of Rose)`. -/
inductive Rose where
  | node (kids : List Rose)

/-- **Children in a list.** An element of a list that is a part of a value is a part of it too. So a recursion over the
    children ends, which is `T027` today (gap 10). -/
theorem kids_end : Ends fun (s t : Rose) => ∃ kids, s = .node kids ∧ t ∈ kids :=
  one (fun s => sizeOf s) (by
    rintro _ t ⟨kids, rfl, h⟩
    have := List.sizeOf_lt_of_mem h
    simp only [Rose.node.sizeOf_spec]; omega)

end Fixed.Measure
