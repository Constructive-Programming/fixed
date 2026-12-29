/-!
# Induction in the static prover

`spec/properties.md` Rule P7.2.d: the prover shows a goal of every value of one variable with the goal itself, at any
values of the other variables, as a hypothesis for the smaller values of that one. This file proves the rule for its
three orders: the parts of a data value, the integers below one down to an end of its type, and those above it up to
the other end. Several variables are taken in an order: the first falls, or it stays and the rest falls. The compiler gives the prover some instances of the hypothesis only, so what it shows follows from all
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

/-- Of two values taken in order, the first falls, or it stays and the second falls. -/
def InOrder {α β : Type} (first : α → α → Prop) (rest : β → β → Prop) (y x : α × β) : Prop :=
  first y.1 x.1 ∨ y.1 = x.1 ∧ rest y.2 x.2

theorem in_order_ends {α β : Type} {first : α → α → Prop} {rest : β → β → Prop} (one : WellFounded first)
    (others : WellFounded rest) : WellFounded (InOrder first rest) :=
  Subrelation.wf
    (fun {y x} (h : InOrder first rest y x) => by
      obtain ⟨a, b⟩ := y
      obtain ⟨c, d⟩ := x
      rcases h with h | ⟨h, k⟩
      · exact Prod.Lex.left _ _ h
      · simp only at h k
        subst h
        exact Prod.Lex.right _ k)
    (Prod.lex ⟨first, one⟩ ⟨rest, others⟩).wf

/-- The rule for variables in an order: `rest` is the order of those after the first, which may be `InOrder` again, so
that this is the rule for any number of them. -/
theorem by_order {α β γ : Type} {first : α → α → Prop} {rest : β → β → Prop} (one : WellFounded first)
    (others : WellFounded rest) {goal : α × β → γ → Prop}
    (step : ∀ x more, (∀ y, InOrder first rest y x → ∀ more', goal y more') → goal x more) :
    ∀ x more, goal x more := induction (in_order_ends one others) step

/-- `spec/properties.md` Rule P4.2.c: the calls of `run` with the function `k r` are one function of the other argument
and of what `k` reads, `r`. A goal shown of every function with the equation of `run` where `k r` stands for the
function that `run` takes holds of these calls. -/
theorem passed {α β ρ φ : Type} {run : φ → α → β} {body : (α → β) → φ → α → β}
    (defined : ∀ f x, run f x = body (run f) f x) (k : ρ → φ) {goal : (α → ρ → β) → Prop}
    (shown : ∀ named : α → ρ → β, (∀ x r, named x r = body (fun y => named y r) (k r) x) → goal named) :
    goal (fun x r => run (k r) x) := shown _ fun x r => defined (k r) x

end Fixed.Induction
