/- A loop in runs that lanes compute and `op` combines: site 3 of `spec/quantities.md` Rule Q5.13.a. A step may abort,
   and so may `op` (OQ-Q6). The closure properties of `Linear` are what the compiler looks for (`Reductions`). -/
namespace Fixed.Reduce

variable {R ε : Type}

/-- A step of a loop: what it makes of the accumulator. -/
abbrev Step (ε R : Type) := R → Except ε R

/-- `op` is associative as far as it returns: where `a (b c)` does, `(a b) c` does, and gives the same. -/
def Assoc (op : R → R → Except ε R) : Prop :=
  ∀ a b c bc w, op b c = .ok bc → op a bc = .ok w → ∃ ab, op a b = .ok ab ∧ op ab c = .ok w

/-- The step only combines what it gets with values of its own: with `a` in front of its accumulator, it gives what it
    gave with `a` in front of that. -/
def Linear (op : R → R → Except ε R) (s : Step ε R) : Prop :=
  ∀ a b v w, s b = .ok v → op a v = .ok w → ∃ c, op a b = .ok c ∧ s c = .ok w

theorem bind_ok {α β : Type} {m : Except ε α} {f : α → Except ε β} {w : β} (h : m.bind f = .ok w) :
    ∃ v, m = .ok v ∧ f v = .ok w := by
  cases m with
  | error e => cases h
  | ok v => exact ⟨v, rfl, h⟩

/-- A step that leaves the accumulator as it is, as an `if` without an `else` does. -/
theorem linear_keep {op : R → R → Except ε R} : Linear op (fun a => .ok a) := by
  intro a b v w h k
  cases h
  exact ⟨w, k, rfl⟩

/-- One that combines it with a value, which may abort. -/
theorem linear_op {op : R → R → Except ε R} (assoc : Assoc op) (x : Except ε R) :
    Linear op (fun a => x.bind (op a)) := by
  intro a b v w h k
  obtain ⟨e, rfl, he⟩ := bind_ok h
  exact assoc a b e v w he k

/-- One after another. A choice between two that does not look at the accumulator is one of them. -/
theorem linear_then {op : R → R → Except ε R} {s t : Step ε R} (hs : Linear op s) (ht : Linear op t) :
    Linear op (fun a => (s a).bind t) := by
  intro a b v w h k
  obtain ⟨m, hm, hv⟩ := bind_ok h
  obtain ⟨c, hc, hw⟩ := ht a m v w hv k
  obtain ⟨d, hd, hc'⟩ := hs a b m c hm hc
  exact ⟨d, hd, by simp only [hc', Except.bind, hw]⟩

/-- The loop, in order. -/
def loop : List (Step ε R) → Step ε R
  | [], a => .ok a
  | s :: ss, a => (s a).bind (loop ss)

/-- So the loop is such a step of the loop around it. -/
theorem linear_loop {op : R → R → Except ε R} :
    ∀ {steps : List (Step ε R)}, (∀ s ∈ steps, Linear op s) → Linear op (loop steps)
  | [], _ => linear_keep
  | s :: _, h => linear_then (h s (List.mem_cons_self ..)) (linear_loop fun t ht => h t (List.mem_cons_of_mem _ ht))

theorem loop_append : ∀ (ss ts : List (Step ε R)) (a : R), loop (ss ++ ts) a = (loop ss a).bind (loop ts)
  | [], _, _ => rfl
  | s :: ss, ts, a => by
    simp only [List.cons_append, loop]
    cases s a with
    | error e => rfl
    | ok v => exact loop_append ss ts v

/-- How the steps are cut: into halves, and those again. -/
inductive Cut (ε R : Type) where
  | run (steps : List (Step ε R))
  | halves (l r : Cut ε R)

def Cut.steps : Cut ε R → List (Step ε R)
  | .run ss => ss
  | .halves l r => l.steps ++ r.steps

/-- What lanes compute: each run from the identity, and the results combined. -/
def Cut.value (op : R → R → Except ε R) (init : R) : Cut ε R → Except ε R
  | .run ss => loop ss init
  | .halves l r => (l.value op init).bind fun a => (r.value op init).bind (op a)

/-- What the call of a loop does: with the lanes' result if every part of it returned, else all over again in order. -/
def Cut.call (op : R → R → Except ε R) (init a : R) (c : Cut ε R) : Except ε R :=
  match (c.value op init).bind (op a) with
  | .ok v => .ok v
  | .error _ => loop c.steps a

theorem cut_ok {op : R → R → Except ε R} {init : R} (assoc : Assoc op) (right : ∀ a, op a init = .ok a) :
    ∀ (c : Cut ε R), (∀ s ∈ c.steps, Linear op s) → ∀ a v w, c.value op init = .ok v → op a v = .ok w →
      loop c.steps a = .ok w
  | .run ss, h, a, v, w, hv, hw => by
    obtain ⟨c, hc, hl⟩ := linear_loop h a init v w hv hw
    rw [right] at hc
    cases hc
    exact hl
  | .halves l r, h, a, v, w, hv, hw => by
    obtain ⟨x, hx, hv⟩ := bind_ok hv
    obtain ⟨y, hy, hv⟩ := bind_ok hv
    obtain ⟨ax, hax, hw⟩ := assoc a x y v w hv hw
    have hl := cut_ok assoc right l (fun s hs => h s (List.mem_append_left _ hs)) a x ax hx hax
    have hr := cut_ok assoc right r (fun s hs => h s (List.mem_append_right _ hs)) ax y w hy hw
    simp only [Cut.steps, loop_append, hl, Except.bind, hr]

/-- **Same result, same failure.** However the loop is cut, its call gives what the loop gives in order, also where a
    step or `op` aborts. -/
theorem call_same {op : R → R → Except ε R} {init : R} (assoc : Assoc op) (right : ∀ a, op a init = .ok a)
    (c : Cut ε R) (h : ∀ s ∈ c.steps, Linear op s) (a : R) : c.call op init a = loop c.steps a := by
  unfold Cut.call
  split
  · next v hv =>
    obtain ⟨x, hx, hv⟩ := bind_ok hv
    exact (cut_ok assoc right c h a x v hx hv).symm
  · rfl

/-- An `op` that always returns needs the law alone, which for a `Monoid` is its prop. -/
theorem assoc_total {op : R → R → R} (assoc : ∀ a b c, op (op a b) c = op a (op b c)) :
    Assoc (ε := ε) fun a b => .ok (op a b) := by
  intro a b c bc w h k
  cases h
  cases k
  exact ⟨op a b, rfl, congrArg _ (assoc a b c)⟩

/-- `+` of an unsigned type with values up to `hi`: `Overflow` above. -/
def addU (hi a b : Nat) : Except Unit Nat := if a + b ≤ hi then .ok (a + b) else .error ()

/-- **A checked sum of unsigned numbers may be cut**: no partial sum is above the whole. -/
theorem assoc_unsigned (hi : Nat) : Assoc (addU hi) := by
  intro a b c bc w h k
  simp only [addU] at h k ⊢
  split at h <;> cases h
  split at k <;> cases k
  next h =>
    refine ⟨a + b, ?_, ?_⟩
    · simp only [show a + b ≤ hi by omega, ite_true]
    · rw [ite_eq_left (by omega), Nat.add_assoc]

/-- `+` of a signed type. -/
def addI (lo hi a b : Int) : Except Unit Int := if lo ≤ a + b ∧ a + b ≤ hi then .ok (a + b) else .error ()

/-- The loop that combines with each of `xs`, cut into the runs `xs` and `ys`. -/
def two (op : R → R → Except ε R) (xs ys : List R) : Cut ε R :=
  .halves (.run (xs.map fun x a => op a x)) (.run (ys.map fun y a => op a y))

/-- **One of signed numbers may not**, though `+` is associative: in `i8` the sum of 100, 100 and -100 overflows in
    order, and in the runs `[100]` and `[100, -100]` it does not. So the props of `Integral` are not enough where `op`
    may overflow. -/
theorem signed_differs :
    let c := two (addI (-128) 127) [100] [100, -100]
    c.call (addI (-128) 127) 0 0 = .ok 100 ∧ loop c.steps 0 = .error () := ⟨rfl, rfl⟩

/-- `*` of an unsigned type. -/
def mulU (hi a b : Nat) : Except Unit Nat := if a * b ≤ hi then .ok (a * b) else .error ()

/-- **Nor a checked product**: a later zero hides that what comes before it is too large. -/
theorem product_differs :
    let c := two (mulU 255) [100] [100, 0]
    c.call (mulU 255) 1 1 = .ok 0 ∧ loop c.steps 1 = .error () := ⟨rfl, rfl⟩

end Fixed.Reduce
