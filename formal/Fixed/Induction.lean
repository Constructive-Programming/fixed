/-!
# Induction in the static prover

`spec/properties.md` Rule P7.2.d: the prover shows a goal of every value of one variable with the goal itself, at any
values of the other variables, as a hypothesis for the smaller values of that one. This file proves the rule for its
three orders: the parts of a data value, the integers below one down to an end of its type, and those above it up to
the other end. The compiler gives the prover some instances of the hypothesis only, so what it shows follows from all
of them.

The values are a model: a data value is a variant with its fields, and finite, as every value of a program is.
-/

namespace Fixed.Induction

/-- A value of a program: an integer (a `bool` as 0 or 1), or a variant with its fields. -/
inductive Value where
  | int (n : Int)
  | data (variant : Nat) (fields : List Value)

/-- `y` is a field of `x`. -/
def Field (y x : Value) : Prop := ∃ v fs, x = .data v fs ∧ y ∈ fs

/-- `y` is a part of `x`: a field, or a part of one. -/
inductive Part : Value → Value → Prop where
  | field {y x} : Field y x → Part y x
  | within {y z x} : Part y z → Field z x → Part y x

theorem field_smaller {y x : Value} (h : Field y x) : sizeOf y < sizeOf x := by
  obtain ⟨v, fs, rfl, mem⟩ := h
  have := List.sizeOf_lt_of_mem mem
  simp only [Value.data.sizeOf_spec]
  omega

theorem part_smaller {y x : Value} (h : Part y x) : sizeOf y < sizeOf x := by
  induction h with
  | field f => exact field_smaller f
  | within _ f ih => exact Nat.lt_trans ih (field_smaller f)

theorem part_ends : WellFounded Part :=
  Subrelation.wf part_smaller (measure sizeOf).wf

/-- `y` is below `x` and not below `lo`. -/
def Below (lo y x : Int) : Prop := lo ≤ y ∧ y < x

/-- `y` is above `x` and not above `hi`. -/
def Above (hi y x : Int) : Prop := x < y ∧ y ≤ hi

theorem below_ends (lo : Int) : WellFounded (Below lo) :=
  Subrelation.wf (r := fun y x => (y - lo).toNat < (x - lo).toNat)
    (fun {y x} (h : Below lo y x) => by obtain ⟨_, _⟩ := h; omega)
    (measure fun x : Int => (x - lo).toNat).wf

theorem above_ends (hi : Int) : WellFounded (Above hi) :=
  Subrelation.wf (r := fun y x => (hi - y).toNat < (hi - x).toNat)
    (fun {y x} (h : Above hi y x) => by obtain ⟨_, _⟩ := h; omega)
    (measure fun x : Int => (hi - x).toNat).wf

/-- The rule: `goal` at `x` and any `others` from `goal` at every smaller `y` and any others. -/
theorem induction {α β : Type} {smaller : α → α → Prop} (ends : WellFounded smaller) {goal : α → β → Prop}
    (step : ∀ x others, (∀ y, smaller y x → ∀ others', goal y others') → goal x others) :
    ∀ x others, goal x others := fun x =>
  ends.induction x fun x ih others => step x others ih

/-- The rule for the parts of a data value. -/
theorem by_parts {β : Type} {goal : Value → β → Prop}
    (step : ∀ x others, (∀ y, Part y x → ∀ others', goal y others') → goal x others) :
    ∀ x others, goal x others := induction part_ends step

/-- The rule for the integers of a type from `lo`. -/
theorem by_below {β : Type} (lo : Int) {goal : Int → β → Prop}
    (step : ∀ x others, (∀ y, Below lo y x → ∀ others', goal y others') → goal x others) :
    ∀ x others, goal x others := induction (below_ends lo) step

/-- The rule for the integers of a type up to `hi`. -/
theorem by_above {β : Type} (hi : Int) {goal : Int → β → Prop}
    (step : ∀ x others, (∀ y, Above hi y x → ∀ others', goal y others') → goal x others) :
    ∀ x others, goal x others := induction (above_ends hi) step

end Fixed.Induction
