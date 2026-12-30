/- What a removed check relies on, in order and in lanes (`spec/effects.md` Rule E3.6.d, `spec/quantities.md`
   Rule Q5.13).

   The prover removes a check where the facts at that place exclude the failure. A fact is a condition that was
   tested, a refinement, an invariant or a prop. Many hold only because something before them *ended*: the code
   after an early abort, or after a call whose result is refined. In order that is enough. A lane starts before
   its left neighbour has ended, so a fact that this neighbour gives does not hold in it yet.

   Not modelled: how the prover finds a proof, and what the memory holds past the end of an array. A step
   whose check was removed and whose condition is false is `wrong`: anything may happen. -/
namespace Fixed.Facts

inductive Out (ε α : Type) where
  | ok (v : α)
  | abort (e : ε)
  /-- An operation ran without its check, and its condition was false. -/
  | wrong
  deriving DecidableEq, Repr

variable {ε α β : Type}

def Out.bind : Out ε α → (α → Out ε β) → Out ε β
  | .ok v, k => k v
  | .abort e, _ => .abort e
  | .wrong, _ => .wrong

/-- An operation that is defined where `p` holds, with its check and without. -/
def checked (p : Prop) [Decidable p] (e : ε) (v : α) : Out ε α := if p then .ok v else .abort e
def unchecked (p : Prop) [Decidable p] (v : α) : Out ε α := if p then .ok v else .wrong

/-- **A check may go where its condition is known.** -/
theorem remove_ok {p : Prop} [Decidable p] (h : p) (e : ε) (v : α) :
    (unchecked p v : Out ε α) = checked p e v := by simp [unchecked, checked, h]

/-- Only a true premise serves. A false `assume` that the prover uses makes the program wrong (Rule P7.7). -/
theorem false_premise {p : Prop} [Decidable p] (h : ¬p) (v : α) : (unchecked p v : Out ε α) = .wrong := by
  simp [unchecked, h]

/-- **After what ended.** `post` is what `x` gives where it returns: the refinement of its result, or the
    condition that an early abort tested. What follows may rely on it. So it is sound to hand such facts to the
    code after an early abort, which the compiler does not do yet (gap 9 of `docs/feature-matrix.md`). -/
theorem after_ok {x : Out ε α} {k : α → Out ε β} {post : α → Prop} (hx : x ≠ .wrong)
    (hp : ∀ v, x = .ok v → post v) (hk : ∀ v, post v → k v ≠ .wrong) : x.bind k ≠ .wrong := by
  cases x with
  | ok v => exact hk v (hp v rfl)
  | abort e => simp [Out.bind]
  | wrong => exact absurd rfl hx

/-! ## Lanes -/

/-- Two independent calls in order: the second runs if the first returned. -/
def inOrder (x : Out ε α) (y : Out ε β) : Out ε (α × β) := x.bind fun v => y.bind fun w => .ok (v, w)

/-- The same in lanes: both run, whatever the other does. If one is wrong, so is the program. The abort that
    counts is the first in order (Rule Q5.13.c). -/
def inLanes : Out ε α → Out ε β → Out ε (α × β)
  | .wrong, _ | _, .wrong => .wrong
  | .abort e, _ => .abort e
  | .ok _, .abort e => .abort e
  | .ok v, .ok w => .ok (v, w)

/-- **What a lane may rely on.** `known` holds before the fork, and each side is right given that alone. Then lanes
    change nothing. -/
theorem lanes_same {known : Prop} {x : Out ε α} {y : Out ε β} (h : known)
    (hx : known → x ≠ .wrong) (hy : known → y ≠ .wrong) :
    inLanes x y = inOrder x y ∧ inLanes x y ≠ .wrong := by
  have hx := hx h
  have hy := hy h
  cases x <;> cases y <;> simp_all [inLanes, inOrder, Out.bind]

/-- The premise is needed, and to use no *value* of the first call is not enough. `x` tests `i < n` and returns 0;
    `y` reads at `i` without a check, by the refinement of the result of `x`. In order this is right for every `i`.
    In lanes `y` reads past the end before `x` aborts. -/
def test (i n : Nat) : Out String Nat := checked (i < n) "outside" 0
def read (i n : Nat) : Out String Nat := unchecked (i < n) i

theorem in_order_right (i n : Nat) : inOrder (test i n) (read i n) ≠ .wrong :=
  after_ok (post := fun _ => i < n) (by unfold test checked; split <;> simp)
    (fun v h => by unfold test checked at h; split at h <;> simp_all)
    (fun _ h => by simp [read, unchecked, h, Out.bind])

theorem lanes_wrong {i n : Nat} (h : n ≤ i) : inLanes (test i n) (read i n) = .wrong := by
  simp [test, read, checked, unchecked, Nat.not_lt.mpr h, inLanes]

/-- The premise shows in what the second call *reads*, not in its value: `i` taken from a box with the result of the first
    call is `i`. So a compiler that puts the one for the other has to note, before it does, what was read
    (`Relied.scala`). -/
theorem same_value (i : Nat) : (fun result : Nat => (i, result).1) = fun _ => i := rfl

/-- **After the call it relies on.** `y` and `z` rely on what `x` gives where it returns. They may share lanes with each
    other once it has, not with `x`. -/
theorem lanes_after {γ : Type} {x : Out ε α} {y : α → Out ε β} {z : α → Out ε γ} {post : α → Prop} (hx : x ≠ .wrong)
    (hp : ∀ v, x = .ok v → post v) (hy : ∀ v, post v → y v ≠ .wrong) (hz : ∀ v, post v → z v ≠ .wrong) :
    (x.bind fun v => inLanes (y v) (z v)) = (x.bind fun v => inOrder (y v) (z v)) ∧
      (x.bind fun v => inLanes (y v) (z v)) ≠ .wrong := by
  cases x with
  | ok v => exact lanes_same (hp v rfl) (hy v) (hz v)
  | abort e => simp [Out.bind]
  | wrong => exact absurd rfl hx

/-- **A lane may repeat a check.** What the first steps between the calls test is known in a lane that runs them
    itself, as each side of `Forks.scala` runs those before it. -/
theorem repeated_ok {p : Prop} [Decidable p] {x : Out ε α} {y : Out ε β} (e : ε) (hx : x ≠ .wrong)
    (hy : p → y ≠ .wrong) :
    inLanes x ((checked p e ()).bind fun _ => y) = inOrder x ((checked p e ()).bind fun _ => y) ∧
      inLanes x ((checked p e ()).bind fun _ => y) ≠ .wrong := by
  refine lanes_same trivial (fun _ => hx) fun _ => ?_
  by_cases h : p <;> simp [checked, h, Out.bind, hy]

/-- **A lane need not wait for a check that it does not rely on.** The check `q` of what the first call gives counts as a
    part of that call: where it fails, its failure is the first, whatever the lane beside it did. That `y` is right
    without `q` is a premise. Of a check of arithmetic it holds, as no proof uses that one passed. -/
theorem ahead_ok {q : α → Prop} [∀ v, Decidable (q v)] {x : Out ε α} {y : Out ε β} (e : ε) (hx : x ≠ .wrong)
    (hy : y ≠ .wrong) :
    let first := x.bind fun v => checked (q v) e v
    inLanes first y = inOrder first y ∧ inLanes first y ≠ .wrong := by
  refine lanes_same trivial (fun _ => ?_) fun _ => hy
  exact after_ok (post := fun _ => True) hx (fun _ _ => trivial) fun v _ => by unfold checked; split <;> simp

end Fixed.Facts
