/- A fold in runs that lanes compute and `op` combines: site 3 of `spec/quantities.md` Rule Q5.13.a, which is not
   built (gap 18 of `docs/feature-matrix.md`), and its open question of an `op` that may abort (OQ-Q6). -/
namespace Fixed.Reduce

variable {R ε : Type}

/-- Each run from the identity, then the results in order. -/
def inRuns (op : R → R → R) (init : R) (runs : List (List R)) : R :=
  (runs.map (List.foldl op init)).foldl op init

theorem foldl_start {op : R → R → R} {init : R} (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (right : ∀ a, op a init = a) : ∀ (xs : List R) (a : R), xs.foldl op a = op a (xs.foldl op init)
  | [], a => (right a).symm
  | x :: xs, a => by
    rw [List.foldl_cons, List.foldl_cons, foldl_start assoc right xs (op a x),
      foldl_start assoc right xs (op init x), ← assoc, ← assoc, right]

/-- **Same result.** With an associative `op` and its identity, any cut into runs gives the fold. -/
theorem runs_same {op : R → R → R} {init : R} (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (right : ∀ a, op a init = a) (runs : List (List R)) :
    inRuns op init runs = runs.flatten.foldl op init := by
  suffices h : ∀ a, (runs.map (List.foldl op init)).foldl op a = runs.flatten.foldl op a from h init
  induction runs with
  | nil => intro a; rfl
  | cons r rs ih =>
    intro a
    rw [List.map_cons, List.foldl_cons, List.flatten_cons, List.foldl_append, ← foldl_start assoc right r a, ih]

/-- Both premises are needed. -/
example : inRuns (· - ·) (0 : Int) [[1], [2]] ≠ [1, 2].foldl (· - ·) 0 := by decide
example : inRuns (· + ·) (1 : Nat) [[1], [2]] ≠ [1, 2].foldl (· + ·) 1 := by decide

/-! ## An `op` that may abort -/

def foldE (op : R → R → Except ε R) : R → List R → Except ε R
  | a, [] => .ok a
  | a, x :: xs => (op a x).bind (foldE op · xs)

/-- Each run from the identity, the first abort in order counting, and the results combined. -/
def runsE (op : R → R → Except ε R) (init : R) : R → List (List R) → Except ε R
  | a, [] => .ok a
  | a, r :: rs => (foldE op init r).bind fun v => (op a v).bind (runsE op init · rs)

/-- `+` of an unsigned type with values up to `hi`: `Overflow` above. -/
def addU (hi a b : Nat) : Except Unit Nat := if a + b ≤ hi then .ok (a + b) else .error ()

theorem foldU (hi : Nat) : ∀ (xs : List Nat) (a : Nat), a ≤ hi →
    foldE (addU hi) a xs = if a + xs.sum ≤ hi then .ok (a + xs.sum) else .error ()
  | [], a, h => by simp [foldE, h]
  | x :: xs, a, h => by
    by_cases hx : a + x ≤ hi
    · simp only [foldE, addU, hx, ite_true, Except.bind, foldU hi xs (a + x) hx, List.sum_cons, Nat.add_assoc]; rfl
    · have : ¬a + (x + xs.sum) ≤ hi := by omega
      simp [foldE, addU, hx, Except.bind, this]

/-- **A checked sum of unsigned numbers may be cut into runs.** It overflows in runs exactly where it does in order:
    no partial sum is above the whole. -/
theorem unsigned_same (hi : Nat) : ∀ (runs : List (List Nat)) (a : Nat), a ≤ hi →
    runsE (addU hi) 0 a runs = foldE (addU hi) a runs.flatten
  | [], a, h => by simp [runsE, foldE]
  | r :: rs, a, h => by
    rw [foldU hi _ a h, runsE, foldU hi r 0 (Nat.zero_le _), List.flatten_cons, List.sum_append, Nat.zero_add]
    by_cases hr : r.sum ≤ hi
    · simp only [hr, ite_true, Except.bind, addU]
      by_cases ha : a + r.sum ≤ hi
      · simp only [ha, ite_true, unsigned_same hi rs _ ha, foldU hi _ _ ha, Nat.add_assoc]
      · have : ¬a + (r.sum + rs.flatten.sum) ≤ hi := by omega
        simp [ha, this]
    · have : ¬a + (r.sum + rs.flatten.sum) ≤ hi := by omega
      simp [hr, Except.bind, this]

/-- `+` of a signed type. -/
def addI (lo hi a b : Int) : Except Unit Int := if lo ≤ a + b ∧ a + b ≤ hi then .ok (a + b) else .error ()

/-- **One of signed numbers may not**, though `+` is associative: in `i8` the sum of 100, 100 and -100 overflows in
    order, and in the runs `[100]` and `[100, -100]` it does not. The other way it is worse: a sum that returns in
    order aborts in runs. So the props of `Integral` are not enough where `op` may overflow. -/
theorem signed_differs :
    foldE (addI (-128) 127) 0 [100, 100, -100] = .error () ∧
      runsE (addI (-128) 127) 0 0 [[100], [100, -100]] = .ok 100 ∧
      foldE (addI (-128) 127) 0 [-100, 100, 100] = .ok 100 ∧
      runsE (addI (-128) 127) 0 0 [[-100], [100, 100]] = .error () := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

end Fixed.Reduce
