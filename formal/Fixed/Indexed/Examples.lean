import Fixed.Memory.Resource.Indexed

/- The programs of docs/decisions/P10-indexed-types.md that the model can express. -/
namespace Fixed.Indexed.Examples

/-- A term without names. -/
def constant : Ix → Option Nat
  | .name _ => none
  | .lit k => some k
  | .add s t => (constant s).bind fun a => (constant t).map (a + ·)
  | .mul s t => (constant s).bind fun a => (constant t).map (a * ·)

theorem constant_eval (h : constant s = some k) (ξ : Sizes) : s.eval ξ = k := by
  induction s generalizing k with
  | name n => cases h
  | lit m => cases h; rfl
  | add s t ihs iht | mul s t ihs iht =>
    simp only [constant, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp [Ix.eval, ihs ha, iht hb]

/-- A small prover: premises, equal terms, constants, and a constant below a sum with one. -/
def prove (Φ : List Fact) (g : Fact) : Bool :=
  decide (g ∈ Φ) || match g with
  | .eq s t => decide (s = t) || decide (Fact.eq t s ∈ Φ) ||
      ((constant s).isSome && decide (constant s = constant t))
  | .ne _ _ => false
  | .lt (.lit k) (.add _ (.lit m)) => decide (k < m)
  | .lt s t => match constant s, constant t with
    | some a, some b => decide (a < b)
    | _, _ => false

theorem prove_sound (h : prove Φ g = true) : Proved Φ g := by
  intro ξ hξ
  simp only [prove, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact hξ g h
  split at h
  next s t =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (rfl | h) | ⟨h, he⟩
    · rfl
    · exact (hξ _ h).symm
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
      exact (constant_eval hk ξ).trans (constant_eval (he ▸ hk) ξ).symm
  next => cases h
  next k s m =>
    exact Nat.lt_of_lt_of_le (of_decide_eq_true h) (Nat.le_add_left ..)
  next s t _ =>
    split at h
    next ha hb =>
      simp only [Fact.Holds, constant_eval ha, constant_eval hb]
      exact of_decide_eq_true h
    next => cases h

def small : Prover := ⟨prove, prove_sound⟩

abbrev n : Ix := .name 0
abbrev m : Ix := .name 1

/-- `fn third(v: Vec of (bool, n + 3)) -> bool = v.at(2)`, the read without a check. -/
def third : Fn where
  premises := []
  type := .arr (.vec (.add n (.lit 3))) .bool
  body := .lam (.vec (.add n (.lit 3))) (.read (.var 0) (.idx (.add n (.lit 3)) 2))

def thirdOf (k : Nat) (cs : List Bool) : Term := .app (.call 0 fun _ => .lit k) (.vec cs)

example : accepts small [third] = true := by decide
example : infer small [third] [] closed (thirdOf 0 [false, false, true]) = some .bool := by decide
example : infer small [third] [] closed (thirdOf 1 [false, false, true, false]) = some .bool := by decide

-- Two cells are too few: no solution makes `n + 3` two.
example : infer small [third] [] closed (thirdOf 0 [false, true]) = none := by decide

-- A function may not read at an index that its type does not cover.
example : accepts small [{ third with body := .lam (.vec n) (.read (.var 0) (.idx n 2)) }] = false := by
  decide

/-- `fn both(a: Vec of (bool, n), b: Vec of (bool, n))`: one size, given twice. -/
def both : Fn where
  premises := []
  type := .arr (.vec n) (.arr (.vec n) .unit)
  body := .lam (.vec n) (.lam (.vec n) .unit)

def calls : Term := .app (.app (.call 0 fun _ => n) (.var 1)) (.var 0)

/-- Two sizes with nothing known between them, until a test says that they are one. -/
def tested : Fn where
  premises := []
  type := .arr (.vec n) (.arr (.vec m) .unit)
  body := .lam (.vec n) (.lam (.vec m) (.sameSize (.var 1) (.var 0) calls .unit))

example : accepts small [tested, both] = true := by decide
example : accepts small [{ tested with body := .lam (.vec n) (.lam (.vec m) calls) }, both] = false := by
  decide

-- `Vec of (bool, w * h)` where `Vec of (bool, h * w)` is expected.
example (h : HasType fs Φ Γ e (.vec (.mul n m))) : HasType fs Φ Γ e (.vec (.mul m n)) :=
  .conv h (.vec fun _ _ => Nat.mul_comm ..)

-- The prop `sameSide`: `0 < w && w * h == w * k implies h == k`.
example : Proved [.lt (.lit 0) n, .eq (.mul n m) (.mul n (.name 2))] (.eq m (.name 2)) :=
  fun _ h => Nat.eq_of_mul_eq_mul_left (h _ (.head _)) (h _ (.tail _ (.head _)))

/-- Premises that no size meets: the body reads an empty sequence, and yet it is accepted. -/
def contradictory : Fn where
  premises := [.lt n (.lit 0)]
  type := .bool
  body := .read (.vec []) (.idx (.lit 0) 0)

theorem contradictory_accepted : Accepted [contradictory] :=
  ⟨.read .vec (.idx fun _ h => absurd (h _ (.head _)) (Nat.not_lt_zero _)), trivial⟩

/-- Nothing goes wrong, since no call has a type. This is the rule that a call proves the premises. -/
theorem uncallable : ¬ HasType [contradictory] [] closed (.call 0 θ) a := by
  intro h
  rcases soundness (ξ := fun _ => 0) contradictory_accepted h .refl with v | ⟨_, s⟩
  · cases v
  · cases s with
    | read h => cases h
    | readLeft s => cases s
    | readRight _ s => cases s

section Machine
open Fixed.Memory.Resource

def compiled : RuntimeTerm := ofCore ((thirdOf 0 [false, false, true]).inst (link [third]) fun _ => 0)

-- The machine allocates a closure and a sequence, reads, and frees both.
example : (runSteps initial compiled 5).2 = .value (.bool true) := by decide
example : (runSteps initial compiled 5).1.rc.next = 2 := by decide
example : (runSteps initial compiled 5).1.rc.roots = [] := by decide
example : ((runSteps initial compiled 5).1.rc.cells 0).isNone ∧
    ((runSteps initial compiled 5).1.rc.cells 1).isNone := by decide

example (fuel : Nat) : OutcomeGood (runChecked initial compiled fuel) :=
  indexed_runChecked_good (accepts_sound (P := small) (by decide)) 
    (infer_sound (P := small) (a := .bool) (by decide)) _ fuel

end Machine

end Fixed.Indexed.Examples
