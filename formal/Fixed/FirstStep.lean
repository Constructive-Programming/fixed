/- The first step of a loop as a function of its own (`compiler/src/main/scala/fixed/backend/FirstStep.scala`).
   A loop is a test that ends it with a result, and a step that gives the next state or fails; what a step does to the
   world is part of the state. The compiler gives the rounds after the first a step that leaves out some checks.
   Proves:
   1. `peel_equiv`: if every state that a round makes has a property (`enter`), and on the states with that property the
      two steps do the same (`agree`), then the loop with its first round apart gives the result, or the failure, of the
      loop as it was, and runs without end exactly where it does. The start needs no property. `peel_zero`: with no
      round it gives what it was given.
   2. The ranges the compiler computes hold: `add_range`, `sub_range`, `mul_range`, `div_range`, `rem_range`.
   3. For the loop of `bench/programs/fusion/nat_loop`: the property and that the checks pass on it (`checksum_agree`), the last
      start that does not fail and the first that does (`checksum_boundary`).
   4. `unproved_start_differs`: without the first round apart the same change is wrong.

   Scope: the model of the change, not of the Scala code that makes it or of LLVM. -/
namespace Fixed.FirstStep

/-- At most `fuel` rounds from `s`: a result, a failure, or `none` where there are more. -/
def run (stop : σ → Option α) (step : σ → Except ε σ) : Nat → σ → Option (Except ε α)
  | 0, _ => none
  | n + 1, s =>
    match stop s with
    | some a => some (.ok a)
    | none =>
      match step s with
      | .error e => some (.error e)
      | .ok t => run stop step n t

/-- The first round with `step`, the later ones with `fast`. -/
def peeled (stop : σ → Option α) (step fast : σ → Except ε σ) : Nat → σ → Option (Except ε α)
  | 0, _ => none
  | n + 1, s =>
    match stop s with
    | some a => some (.ok a)
    | none =>
      match step s with
      | .error e => some (.error e)
      | .ok t => run stop fast n t

theorem later_equiv {stop : σ → Option α} {step fast : σ → Except ε σ} {inv : σ → Prop}
    (enter : ∀ s t, stop s = none → step s = .ok t → inv t)
    (agree : ∀ s, inv s → stop s = none → fast s = step s) :
    ∀ n s, inv s → run stop fast n s = run stop step n s := by
  intro n
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s hs
    unfold run
    cases h : stop s with
    | some a => rfl
    | none =>
      simp only [agree s hs h]
      cases k : step s with
      | error e => rfl
      | ok t => exact ih t (enter s t h k)

/-- The loop with its first round apart is the loop. -/
theorem peel_equiv {stop : σ → Option α} {step fast : σ → Except ε σ} {inv : σ → Prop}
    (enter : ∀ s t, stop s = none → step s = .ok t → inv t)
    (agree : ∀ s, inv s → stop s = none → fast s = step s) (n : Nat) (s : σ) :
    peeled stop step fast n s = run stop step n s := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [peeled, run]
    cases h : stop s with
    | some a => rfl
    | none =>
      cases k : step s with
      | error e => rfl
      | ok t => exact later_equiv enter agree n t (enter s t h k)

theorem peel_zero {stop : σ → Option α} {step fast : σ → Except ε σ} (n : Nat) {s : σ} {a : α}
    (h : stop s = some a) : peeled stop step fast (n + 1) s = some (.ok a) := by
  simp [peeled, h]

/-! ### Ranges -/

theorem add_range {a b c d x y : Int} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    a + c ≤ x + y ∧ x + y ≤ b + d := by omega

theorem sub_range {a b c d x y : Int} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    a - d ≤ x - y ∧ x - y ≤ b - c := by omega

/-- A product with one side fixed is between those of the ends of the other. -/
theorem scale_range {a b x : Int} (c : Int) (hx : a ≤ x ∧ x ≤ b) :
    min (a * c) (b * c) ≤ x * c ∧ x * c ≤ max (a * c) (b * c) := by
  rcases Int.le_total 0 c with h | h
  · have l := Int.mul_le_mul_of_nonneg_right hx.1 h
    have r := Int.mul_le_mul_of_nonneg_right hx.2 h
    omega
  · have l := Int.mul_le_mul_of_nonpos_right hx.1 h
    have r := Int.mul_le_mul_of_nonpos_right hx.2 h
    omega

/-- A product is between the least and the greatest of the four products of the ends. -/
theorem mul_range {a b c d x y : Int} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have m := scale_range x hy
  have l := scale_range c hx
  have r := scale_range d hx
  simp only [Int.mul_comm c x, Int.mul_comm d x, Int.mul_comm y x] at m
  omega

/-- Division towards zero by a positive constant keeps the order. -/
theorem div_range {a b x c : Int} (hc : 0 < c) (hx : a ≤ x ∧ x ≤ b) :
    a.tdiv c ≤ x.tdiv c ∧ x.tdiv c ≤ b.tdiv c :=
  ⟨Int.tdiv_le_tdiv hc hx.1, Int.tdiv_le_tdiv hc hx.2⟩

theorem emod_le {x c : Int} (hc : 0 < c) (hx : 0 ≤ x) : x % c ≤ x := by
  have h := Int.mul_nonneg (Int.le_of_lt hc) (Int.ediv_nonneg hx (Int.le_of_lt hc))
  rw [Int.emod_def]
  omega

/-- The remainder by a positive constant has the sign of what is divided, is smaller than the constant and no further
    from zero than what is divided. -/
theorem rem_range {a b x c : Int} (hc : 0 < c) (hx : a ≤ x ∧ x ≤ b) :
    (if 0 ≤ a then 0 else max a (1 - c)) ≤ x.tmod c ∧
      x.tmod c ≤ (if b ≤ 0 then 0 else min b (c - 1)) := by
  rcases Int.le_total 0 x with h | h
  · have e := Int.tmod_eq_emod_of_nonneg (b := c) h
    have p := Int.emod_nonneg x (Int.ne_of_gt hc)
    have q := Int.emod_lt_of_pos x hc
    have s := emod_le hc h
    split <;> split <;> omega
  · have e : x.tmod c = -((-x) % c) := by
      rw [← Int.tmod_eq_emod_of_nonneg (by omega : 0 ≤ -x), Int.neg_tmod, Int.neg_neg]
    have p := Int.emod_nonneg (-x) (Int.ne_of_gt hc)
    have q := Int.emod_lt_of_pos (-x) hc
    have s := emod_le hc (by omega : 0 ≤ -x)
    split <;> split <;> omega

/-! ### The checksum loop -/

deriving instance DecidableEq for Except

def limit : Nat := 2 ^ 64

/-- Rounds left and the sum: `(acc * 31 + 7) % 1000003` on `u64`, both operations checked. -/
def checksum (s : Nat × Nat) : Except Unit (Nat × Nat) :=
  if s.2 * 31 < limit then
    if s.2 * 31 + 7 < limit then .ok (s.1 - 1, (s.2 * 31 + 7) % 1000003) else .error ()
  else .error ()

/-- The same on machine words, without a check. -/
def unchecked (s : Nat × Nat) : Except Unit (Nat × Nat) :=
  .ok (s.1 - 1, ((s.2 * 31 % limit + 7) % limit) % 1000003)

def done (s : Nat × Nat) : Option Nat := if s.1 = 0 then some s.2 else none

theorem checksum_enter (s t : Nat × Nat) (_ : done s = none) (h : checksum s = .ok t) : t.2 ≤ 1000002 := by
  unfold checksum at h
  split at h
  · split at h
    · cases h; show _ % _ ≤ _; omega
    · cases h
  · cases h

theorem checksum_agree (s : Nat × Nat) (hs : s.2 ≤ 1000002) (_ : done s = none) : unchecked s = checksum s := by
  have h : s.2 * 31 < limit := by unfold limit; omega
  have k : s.2 * 31 + 7 < limit := by unfold limit; omega
  simp only [checksum, unchecked, h, k, ite_true, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt k]

theorem checksum_peel (n : Nat) (s : Nat × Nat) :
    peeled done checksum unchecked n s = run done checksum n s :=
  peel_equiv checksum_enter checksum_agree n s

/-- The greatest start that passes both checks, and the next one, which does not. -/
theorem checksum_boundary :
    checksum (1, 595056260442243600) = .ok (0, (595056260442243600 * 31 + 7) % 1000003) ∧
      checksum (1, 595056260442243601) = .error () := by decide

/-- Every round without checks, the first one too, is another program. -/
theorem unproved_start_differs :
    run done unchecked 2 (1, 595056260442243601) ≠ run done checksum 2 (1, 595056260442243601) := by decide

end Fixed.FirstStep
