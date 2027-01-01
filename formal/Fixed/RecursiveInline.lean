/- Bounded recursive inlining and dominating pure-call sharing (`compiler/src/main/scala/fixed/backend/RecursiveInline.scala`).
   Models a small first-order ANF self-recursive language with deterministic pure and trapping
   (checked-overflow / abort) operations and fueled call-by-value evaluation (modelling divergence).
   Proves:
   1. ANF splicing (`splice_equiv`) and continuation splitting across `if` (`split_equiv`) preserve exact
      evaluation outcomes unconditionally.
   2. Once-only ANF self-inlining (`inline_call_equiv`) preserves exact semantic results (values, traps,
      and divergence).
   3. Dominating pure/deterministic call sharing (`share_dominating_equiv`) preserves exact semantic results,
      including traps and divergence, under explicit purity, determinism, and duplicable (non-linear /
      non-resource) value assumptions.
   4. Modular integer affine identities on `BitVec w` (`affine_add_assoc`, `affine_add_sub_cancel`,
      `affine_fib_overlap`), plus counterexamples showing why saturating arithmetic, observable effects,
      linear resources, and trap reordering must be excluded.

   Scope: this proves soundness of the modeled ANF transformations, not a verified translation from the Scala
   compiler or LLVM code generation. -/
namespace Fixed.RecursiveInline

/-- Outcome of fueled call-by-value evaluation: a returned value, a deterministic trap/abort with payload `e`,
    or `timeout` (insufficient fuel, modelling divergence when it holds for all fuel). -/
inductive Outcome (V E : Type) where
  | val (v : V)
  | trap (e : E)
  | timeout
  deriving DecidableEq, Repr

/-- An ANF operand: either a bound variable (natural index into an environment) or a literal. -/
inductive Atom (V : Type) where
  | var (x : Nat)
  | lit (v : V)
  deriving DecidableEq, Repr

/-- First-order ANF expression for a single self-recursive function of one argument (multiple arguments
    encode in `V`). Every call argument is an `Atom`, ensuring once-only argument evaluation. -/
inductive Expr (V E : Type) where
  | ret (a : Atom V)
  | letOp (x : Nat) (op : V → Except E V) (a : Atom V) (rest : Expr V E)
  | letBin (x : Nat) (op : V → V → Except E V) (a b : Atom V) (rest : Expr V E)
  | letMove (x : Nat) (a : Atom V) (rest : Expr V E)
  | letCall (x : Nat) (arg : Atom V) (rest : Expr V E)
  | letIf (x : Nat) (cond : Atom V) (t e : Expr V E) (rest : Expr V E)

abbrev Env (V : Type) := Nat → V

def Env.set (ρ : Env V) (x : Nat) (v : V) : Env V :=
  fun y => if y = x then v else ρ y

def evalAtom (ρ : Env V) : Atom V → V
  | .var x => ρ x
  | .lit v => v

/-- Bind a computed result `o` to a continuation `k`, propagating traps and timeouts. -/
def bindOutcome (o : Outcome V E) (k : V → Outcome V E) : Outcome V E :=
  match o with
  | .val v   => k v
  | .trap e  => .trap e
  | .timeout => .timeout

/-- Structural left-to-right call-by-value evaluation of `e`, parameterized by a deterministic callee `call`. -/
def evalExpr (isTrue : V → Bool) (call : V → Outcome V E) : Expr V E → Env V → Outcome V E
  | .ret a, ρ => .val (evalAtom ρ a)
  | .letOp x op a rest, ρ =>
    match op (evalAtom ρ a) with
    | .ok v    => evalExpr isTrue call rest (ρ.set x v)
    | .error e => .trap e
  | .letBin x op a b rest, ρ =>
    match op (evalAtom ρ a) (evalAtom ρ b) with
    | .ok v    => evalExpr isTrue call rest (ρ.set x v)
    | .error e => .trap e
  | .letMove x a rest, ρ =>
    evalExpr isTrue call rest (ρ.set x (evalAtom ρ a))
  | .letCall x arg rest, ρ =>
    bindOutcome (call (evalAtom ρ arg)) fun r =>
      evalExpr isTrue call rest (ρ.set x r)
  | .letIf x cond t e rest, ρ =>
    bindOutcome (if isTrue (evalAtom ρ cond) then evalExpr isTrue call t ρ else evalExpr isTrue call e ρ) fun r =>
      evalExpr isTrue call rest (ρ.set x r)

/-- Fueled evaluation of `e` for self-recursive function `body` (parameter `param`). -/
def eval (isTrue : V → Bool) (param : Nat) (body : Expr V E) : Nat → Env V → Expr V E → Outcome V E
  | 0, ρ, e     => evalExpr isTrue (fun _ => .timeout) e ρ
  | k + 1, ρ, e => evalExpr isTrue (fun v => eval isTrue param body k (fun _ => v) body) e ρ

theorem evalExpr_ret (isTrue : V → Bool) (call : V → Outcome V E) (a : Atom V) (ρ : Env V) :
    evalExpr isTrue call (.ret a) ρ = .val (evalAtom ρ a) := rfl

theorem evalExpr_letOp (isTrue : V → Bool) (call : V → Outcome V E) (x : Nat)
    (op : V → Except E V) (a : Atom V) (rest : Expr V E) (ρ : Env V) :
    evalExpr isTrue call (.letOp x op a rest) ρ =
      match op (evalAtom ρ a) with
      | .ok v    => evalExpr isTrue call rest (ρ.set x v)
      | .error e => .trap e := rfl

theorem evalExpr_letBin (isTrue : V → Bool) (call : V → Outcome V E) (x : Nat)
    (op : V → V → Except E V) (a b : Atom V) (rest : Expr V E) (ρ : Env V) :
    evalExpr isTrue call (.letBin x op a b rest) ρ =
      match op (evalAtom ρ a) (evalAtom ρ b) with
      | .ok v    => evalExpr isTrue call rest (ρ.set x v)
      | .error e => .trap e := rfl

theorem evalExpr_letMove (isTrue : V → Bool) (call : V → Outcome V E) (x : Nat) (a : Atom V)
    (rest : Expr V E) (ρ : Env V) :
    evalExpr isTrue call (.letMove x a rest) ρ = evalExpr isTrue call rest (ρ.set x (evalAtom ρ a)) := rfl

theorem evalExpr_letCall (isTrue : V → Bool) (call : V → Outcome V E) (x : Nat) (arg : Atom V)
    (rest : Expr V E) (ρ : Env V) :
    evalExpr isTrue call (.letCall x arg rest) ρ =
      bindOutcome (call (evalAtom ρ arg)) (fun r => evalExpr isTrue call rest (ρ.set x r)) := rfl

theorem evalExpr_letIf (isTrue : V → Bool) (call : V → Outcome V E) (x : Nat) (c : Atom V)
    (t e rest : Expr V E) (ρ : Env V) :
    evalExpr isTrue call (.letIf x c t e rest) ρ =
      bindOutcome (if isTrue (evalAtom ρ c) then evalExpr isTrue call t ρ else evalExpr isTrue call e ρ)
        (fun r => evalExpr isTrue call rest (ρ.set x r)) := rfl

/-- Evaluate a call to `body` on argument `v` with `fuel`. -/
def evalCall (isTrue : V → Bool) (param : Nat) (body : Expr V E) (fuel : Nat) (v : V) : Outcome V E :=
  eval isTrue param body fuel (fun _ => v) body

/-- A computation has semantic result `o` (`val` or `trap`) iff it reaches `o` at some fuel;
    otherwise it diverges (`timeout` for all fuel). -/
def HasResult (isTrue : V → Bool) (param : Nat) (body : Expr V E)
    (ρ : Env V) (e : Expr V E) (o : Outcome V E) : Prop :=
  o ≠ .timeout ∧ ∃ fuel, eval isTrue param body fuel ρ e = o

def Diverges (isTrue : V → Bool) (param : Nat) (body : Expr V E)
    (ρ : Env V) (e : Expr V E) : Prop :=
  ∀ fuel, eval isTrue param body fuel ρ e = .timeout

/-! ## Monotonicity and Determinism -/

/-- `evalExpr` is monotone in its callee `call` with respect to replacing `timeout` by a defined outcome. -/
theorem evalExpr_mono (isTrue : V → Bool) {call₁ call₂ : V → Outcome V E}
    (hcall : ∀ v o, o ≠ .timeout → call₁ v = o → call₂ v = o) :
    ∀ {e : Expr V E} {ρ : Env V} {o : Outcome V E},
      o ≠ .timeout →
      evalExpr isTrue call₁ e ρ = o →
      evalExpr isTrue call₂ e ρ = o := by
  intro e ρ o hne heq
  induction e generalizing ρ o with
  | ret a => exact heq
  | letOp x op a rest ih =>
    simp only [evalExpr_letOp] at heq ⊢
    cases ho : op (evalAtom ρ a) with
    | ok v      => rw [ho] at heq; exact ih hne heq
    | error err => rw [ho] at heq; exact heq
  | letBin x op a b rest ih =>
    simp only [evalExpr_letBin] at heq ⊢
    cases ho : op (evalAtom ρ a) (evalAtom ρ b) with
    | ok v      => rw [ho] at heq; exact ih hne heq
    | error err => rw [ho] at heq; exact heq
  | letMove x a rest ih =>
    simp only [evalExpr_letMove] at heq ⊢
    exact ih hne heq
  | letCall x arg rest ih =>
    simp only [evalExpr_letCall] at heq ⊢
    cases hc : call₁ (evalAtom ρ arg) with
    | val r =>
      rw [hc] at heq
      simp only [bindOutcome] at heq ⊢
      rw [hcall _ _ (by simp) hc]
      exact ih hne heq
    | trap err =>
      rw [hc] at heq
      simp only [bindOutcome] at heq ⊢
      rw [hcall _ _ (by simp) hc]
      exact heq
    | timeout =>
      rw [hc] at heq
      simp only [bindOutcome] at heq
      exact absurd heq.symm hne
  | letIf x cond t e rest iht ihe ihr =>
    simp only [evalExpr_letIf] at heq ⊢
    cases hcond : isTrue (evalAtom ρ cond) with
    | false =>
      rw [hcond] at heq
      simp only [Bool.false_eq_true, ite_false] at heq ⊢
      cases hb : evalExpr isTrue call₁ e ρ with
      | val r =>
        rw [hb] at heq
        simp only [bindOutcome] at heq ⊢
        rw [ihe (by simp) hb]
        exact ihr hne heq
      | trap err =>
        rw [hb] at heq
        simp only [bindOutcome] at heq ⊢
        rw [ihe (by simp) hb]
        exact heq
      | timeout =>
        rw [hb] at heq
        simp only [bindOutcome] at heq
        exact absurd heq.symm hne
    | true =>
      rw [hcond] at heq
      simp only [ite_true] at heq ⊢
      cases hb : evalExpr isTrue call₁ t ρ with
      | val r =>
        rw [hb] at heq
        simp only [bindOutcome] at heq ⊢
        rw [iht (by simp) hb]
        exact ihr hne heq
      | trap err =>
        rw [hb] at heq
        simp only [bindOutcome] at heq ⊢
        rw [iht (by simp) hb]
        exact heq
      | timeout =>
        rw [hb] at heq
        simp only [bindOutcome] at heq
        exact absurd heq.symm hne

theorem eval_mono (isTrue : V → Bool) (param : Nat) (body : Expr V E) :
    ∀ {k₁ k₂ : Nat} {ρ : Env V} {e : Expr V E} {o : Outcome V E},
      k₁ ≤ k₂ → o ≠ .timeout →
      eval isTrue param body k₁ ρ e = o →
      eval isTrue param body k₂ ρ e = o := by
  intro k₁
  induction k₁ with
  | zero =>
    intro k₂ ρ e o _ hne heq
    cases k₂ with
    | zero    => exact heq
    | succ k₂ =>
      exact evalExpr_mono isTrue (fun _ _ h h' => absurd h'.symm h) hne heq
  | succ k₁ ih =>
    intro k₂ ρ e o hle hne heq
    cases k₂ with
    | zero    => exact absurd hle (Nat.not_succ_le_zero k₁)
    | succ k₂ =>
      have hle' : k₁ ≤ k₂ := Nat.le_of_succ_le_succ hle
      exact evalExpr_mono isTrue (fun _ _ hn h => ih hle' hn h) hne heq

/-- Determinism of semantic results: two non-timeout evaluations at any fuels agree. -/
theorem eval_deterministic (isTrue : V → Bool) (param : Nat) (body : Expr V E)
    {k₁ k₂ : Nat} {ρ : Env V} {e : Expr V E} {o₁ o₂ : Outcome V E}
    (hn₁ : o₁ ≠ .timeout) (hn₂ : o₂ ≠ .timeout)
    (h₁ : eval isTrue param body k₁ ρ e = o₁)
    (h₂ : eval isTrue param body k₂ ρ e = o₂) : o₁ = o₂ := by
  by_cases hle : k₁ ≤ k₂
  · rw [← h₂, eval_mono isTrue param body hle hn₁ h₁]
  · have hle' : k₂ ≤ k₁ := Nat.le_of_not_le hle
    rw [← h₁, eval_mono isTrue param body hle' hn₂ h₂]

/-! ## 1. ANF Splicing and Continuation Splitting -/

/-- ANF splice: evaluate `pre` and bind its result to `x`, then evaluate `rest`.
    Assumes spine binders of `pre` are alpha-renamed disjoint from variables free in `rest`. -/
def splice (x : Nat) (rest : Expr V E) : Expr V E → Expr V E
  | .ret a              => .letMove x a rest
  | .letOp y op a b     => .letOp y op a (splice x rest b)
  | .letBin y op a c b  => .letBin y op a c (splice x rest b)
  | .letMove y a b      => .letMove y a (splice x rest b)
  | .letCall y arg b    => .letCall y arg (splice x rest b)
  | .letIf y cond t e b => .letIf y cond t e (splice x rest b)

/-- Variables that may be read by an atom. -/
def AtomReads (a : Atom V) (y : Nat) : Prop :=
  match a with
  | .var z => y = z
  | .lit _ => False

/-- Free variables of an expression. -/
def FreeIn : Expr V E → Nat → Prop
  | .ret a, y               => AtomReads a y
  | .letOp x _ a rest, y    => AtomReads a y ∨ (y ≠ x ∧ FreeIn rest y)
  | .letBin x _ a b rest, y => AtomReads a y ∨ AtomReads b y ∨ (y ≠ x ∧ FreeIn rest y)
  | .letMove x a rest, y    => AtomReads a y ∨ (y ≠ x ∧ FreeIn rest y)
  | .letCall x arg rest, y  => AtomReads arg y ∨ (y ≠ x ∧ FreeIn rest y)
  | .letIf x c t e rest, y  => AtomReads c y ∨ FreeIn t y ∨ FreeIn e y ∨ (y ≠ x ∧ FreeIn rest y)

/-- Variables bound along the top-level spine of an expression. -/
def SpineBinds : Expr V E → Nat → Prop
  | .ret _, _               => False
  | .letOp x _ _ rest, y    => y = x ∨ SpineBinds rest y
  | .letBin x _ _ _ rest, y => y = x ∨ SpineBinds rest y
  | .letMove x _ rest, y    => y = x ∨ SpineBinds rest y
  | .letCall x _ rest, y    => y = x ∨ SpineBinds rest y
  | .letIf x _ _ _ rest, y  => y = x ∨ SpineBinds rest y

theorem evalAtom_agree {a : Atom V} {ρ₁ ρ₂ : Env V}
    (h : ∀ y, AtomReads a y → ρ₁ y = ρ₂ y) : evalAtom ρ₁ a = evalAtom ρ₂ a := by
  cases a with
  | var z => exact h z rfl
  | lit _ => rfl

theorem evalExpr_agree (isTrue : V → Bool) (call : V → Outcome V E) (e : Expr V E)
    {ρ₁ ρ₂ : Env V} (h : ∀ y, FreeIn e y → ρ₁ y = ρ₂ y) :
    evalExpr isTrue call e ρ₁ = evalExpr isTrue call e ρ₂ := by
  induction e generalizing ρ₁ ρ₂ with
  | ret a =>
    rw [evalExpr_ret, evalExpr_ret]
    exact congrArg Outcome.val (evalAtom_agree h)
  | letOp x op a rest ih =>
    simp only [evalExpr_letOp]
    rw [evalAtom_agree (fun y hy => h y (Or.inl hy))]
    cases op (evalAtom ρ₂ a) with
    | error err => rfl
    | ok v =>
      apply ih
      intro y hy
      simp only [Env.set]
      by_cases hyx : y = x
      · simp [hyx]
      · simp only [hyx, ite_false]
        exact h y (Or.inr ⟨hyx, hy⟩)
  | letBin x op a b rest ih =>
    simp only [evalExpr_letBin]
    rw [evalAtom_agree (fun y hy => h y (Or.inl hy)),
        evalAtom_agree (fun y hy => h y (Or.inr (Or.inl hy)))]
    cases op (evalAtom ρ₂ a) (evalAtom ρ₂ b) with
    | error err => rfl
    | ok v =>
      apply ih
      intro y hy
      simp only [Env.set]
      by_cases hyx : y = x
      · simp [hyx]
      · simp only [hyx, ite_false]
        exact h y (Or.inr (Or.inr ⟨hyx, hy⟩))
  | letMove x a rest ih =>
    simp only [evalExpr_letMove]
    rw [evalAtom_agree (fun y hy => h y (Or.inl hy))]
    apply ih
    intro y hy
    simp only [Env.set]
    by_cases hyx : y = x
    · simp [hyx]
    · simp only [hyx, ite_false]
      exact h y (Or.inr ⟨hyx, hy⟩)
  | letCall x arg rest ih =>
    simp only [evalExpr_letCall]
    rw [evalAtom_agree (fun y hy => h y (Or.inl hy))]
    cases call (evalAtom ρ₂ arg) with
    | timeout  => rfl
    | trap err => rfl
    | val r =>
      simp only [bindOutcome]
      apply ih
      intro y hy
      simp only [Env.set]
      by_cases hyx : y = x
      · simp [hyx]
      · simp only [hyx, ite_false]
        exact h y (Or.inr ⟨hyx, hy⟩)
  | letIf x c t e rest iht ihe ihr =>
    simp only [evalExpr_letIf]
    rw [evalAtom_agree (fun y hy => h y (Or.inl hy))]
    have hbr :
        (if isTrue (evalAtom ρ₂ c) then evalExpr isTrue call t ρ₁ else evalExpr isTrue call e ρ₁) =
        (if isTrue (evalAtom ρ₂ c) then evalExpr isTrue call t ρ₂ else evalExpr isTrue call e ρ₂) := by
      cases isTrue (evalAtom ρ₂ c)
      · exact ihe (fun y hy => h y (Or.inr (Or.inr (Or.inl hy))))
      · exact iht (fun y hy => h y (Or.inr (Or.inl hy)))
    rw [hbr]
    cases (if isTrue (evalAtom ρ₂ c) then evalExpr isTrue call t ρ₂ else evalExpr isTrue call e ρ₂) with
    | timeout  => rfl
    | trap err => rfl
    | val r =>
      simp only [bindOutcome]
      apply ihr
      intro y hy
      simp only [Env.set]
      by_cases hyx : y = x
      · simp [hyx]
      · simp only [hyx, ite_false]
        exact h y (Or.inr (Or.inr (Or.inr ⟨hyx, hy⟩)))

theorem eval_agree (isTrue : V → Bool) (param : Nat) (body : Expr V E)
    (fuel : Nat) (e : Expr V E) {ρ₁ ρ₂ : Env V}
    (h : ∀ y, FreeIn e y → ρ₁ y = ρ₂ y) :
    eval isTrue param body fuel ρ₁ e = eval isTrue param body fuel ρ₂ e := by
  cases fuel <;> exact evalExpr_agree isTrue _ e h

theorem splice_evalExpr (isTrue : V → Bool) (call : V → Outcome V E)
    (x : Nat) (pre rest : Expr V E) (ρ : Env V)
    (hdisj : ∀ y, FreeIn rest y → y ≠ x → ¬ SpineBinds pre y) :
    evalExpr isTrue call (splice x rest pre) ρ =
      bindOutcome (evalExpr isTrue call pre ρ) fun r =>
        evalExpr isTrue call rest (ρ.set x r) := by
  induction pre generalizing ρ with
  | ret a => simp only [splice, evalExpr_letMove, evalExpr_ret, bindOutcome]
  | letOp y op a b ih =>
    simp only [splice, evalExpr_letOp]
    cases op (evalAtom ρ a) with
    | error err => rfl
    | ok v =>
      dsimp only
      rw [ih (ρ.set y v) (fun z hz hzx hb => hdisj z hz hzx (Or.inr hb))]
      cases evalExpr isTrue call b (ρ.set y v) with
      | timeout  => rfl
      | trap err => rfl
      | val r =>
        simp only [bindOutcome]
        apply evalExpr_agree
        intro z hz
        simp only [Env.set]
        by_cases hzx : z = x
        · simp [hzx]
        · have hzy : z ≠ y := fun h => hdisj z hz hzx (Or.inl h)
          simp [hzx, hzy]
  | letBin y op a c b ih =>
    simp only [splice, evalExpr_letBin]
    cases op (evalAtom ρ a) (evalAtom ρ c) with
    | error err => rfl
    | ok v =>
      dsimp only
      rw [ih (ρ.set y v) (fun z hz hzx hb => hdisj z hz hzx (Or.inr hb))]
      cases evalExpr isTrue call b (ρ.set y v) with
      | timeout  => rfl
      | trap err => rfl
      | val r =>
        simp only [bindOutcome]
        apply evalExpr_agree
        intro z hz
        simp only [Env.set]
        by_cases hzx : z = x
        · simp [hzx]
        · have hzy : z ≠ y := fun h => hdisj z hz hzx (Or.inl h)
          simp [hzx, hzy]
  | letMove y a b ih =>
    simp only [splice, evalExpr_letMove]
    rw [ih (ρ.set y (evalAtom ρ a)) (fun z hz hzx hb => hdisj z hz hzx (Or.inr hb))]
    cases evalExpr isTrue call b (ρ.set y (evalAtom ρ a)) with
    | timeout  => rfl
    | trap err => rfl
    | val r =>
      simp only [bindOutcome]
      apply evalExpr_agree
      intro z hz
      simp only [Env.set]
      by_cases hzx : z = x
      · simp [hzx]
      · have hzy : z ≠ y := fun h => hdisj z hz hzx (Or.inl h)
        simp [hzx, hzy]
  | letCall y arg b ih =>
    simp only [splice, evalExpr_letCall]
    cases call (evalAtom ρ arg) with
    | timeout  => rfl
    | trap err => rfl
    | val v =>
      simp only [bindOutcome]
      rw [ih (ρ.set y v) (fun z hz hzx hb => hdisj z hz hzx (Or.inr hb))]
      cases evalExpr isTrue call b (ρ.set y v) with
      | timeout  => rfl
      | trap err => rfl
      | val r =>
        simp only [bindOutcome]
        apply evalExpr_agree
        intro z hz
        simp only [Env.set]
        by_cases hzx : z = x
        · simp [hzx]
        · have hzy : z ≠ y := fun h => hdisj z hz hzx (Or.inl h)
          simp [hzx, hzy]
  | letIf y c t e b _ _ ihb =>
    simp only [splice, evalExpr_letIf]
    cases (if isTrue (evalAtom ρ c) then evalExpr isTrue call t ρ else evalExpr isTrue call e ρ) with
    | timeout  => rfl
    | trap err => rfl
    | val v =>
      simp only [bindOutcome]
      rw [ihb (ρ.set y v) (fun z hz hzx hb => hdisj z hz hzx (Or.inr hb))]
      cases evalExpr isTrue call b (ρ.set y v) with
      | timeout  => rfl
      | trap err => rfl
      | val r =>
        simp only [bindOutcome]
        apply evalExpr_agree
        intro z hz
        simp only [Env.set]
        by_cases hzx : z = x
        · simp [hzx]
        · have hzy : z ≠ y := fun h => hdisj z hz hzx (Or.inl h)
          simp [hzx, hzy]

/-- **ANF Splice Equivalence**: when `pre` binds no variable free in `rest` (other than `x`),
    splicing `pre` into `x` before `rest` produces the exact same evaluation outcome as binding
    `pre`'s result to `x` and evaluating `rest`. -/
theorem splice_equiv (isTrue : V → Bool) (param : Nat) (body : Expr V E)
    (fuel : Nat) (x : Nat) (pre rest : Expr V E) (ρ : Env V)
    (hdisj : ∀ y, FreeIn rest y → y ≠ x → ¬ SpineBinds pre y) :
    eval isTrue param body fuel ρ (splice x rest pre) =
      bindOutcome (eval isTrue param body fuel ρ pre) fun r =>
        eval isTrue param body fuel (ρ.set x r) rest := by
  cases fuel <;> exact splice_evalExpr isTrue _ x pre rest ρ hdisj

/-- **Continuation Splitting Equivalence**: pushing `rest` into both branches of `letIf x c t e rest`
    preserves exact evaluation outcomes unconditionally (for every fuel, trap, value, or timeout). -/
theorem split_equiv (isTrue : V → Bool) (param : Nat) (body : Expr V E)
    (fuel : Nat) (x out : Nat) (c : Atom V) (t e rest : Expr V E) (ρ : Env V)
    (ht : ∀ y, FreeIn rest y → y ≠ x → ¬ SpineBinds t y)
    (he : ∀ y, FreeIn rest y → y ≠ x → ¬ SpineBinds e y) :
    eval isTrue param body fuel ρ (.letIf out c (splice x rest t) (splice x rest e) (.ret (.var out))) =
      eval isTrue param body fuel ρ (.letIf x c t e rest) := by
  have hsplit : ∀ call,
      evalExpr isTrue call (.letIf out c (splice x rest t) (splice x rest e) (.ret (.var out))) ρ =
        evalExpr isTrue call (.letIf x c t e rest) ρ := by
    intro call
    rw [evalExpr_letIf, evalExpr_letIf]
    cases isTrue (evalAtom ρ c) with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [splice_evalExpr isTrue call x e rest ρ he]
      cases evalExpr isTrue call e ρ with
      | timeout  => rfl
      | trap err => rfl
      | val r =>
        simp only [bindOutcome]
        cases evalExpr isTrue call rest (ρ.set x r) with
        | timeout  => rfl
        | trap err => rfl
        | val res  => simp [evalExpr_ret, evalAtom, Env.set]
    | true =>
      simp only [ite_true]
      rw [splice_evalExpr isTrue call x t rest ρ ht]
      cases evalExpr isTrue call t ρ with
      | timeout  => rfl
      | trap err => rfl
      | val r =>
        simp only [bindOutcome]
        cases evalExpr isTrue call rest (ρ.set x r) with
        | timeout  => rfl
        | trap err => rfl
        | val res  => simp [evalExpr_ret, evalAtom, Env.set]
  cases fuel <;> exact hsplit _

/-! ## 2. Bounded Self-Inlining Equivalence -/

/-- A single self-call `letCall x arg rest` replaced by `letMove param arg (splice x rest body)`
    (with binders of `body` disjoint from `rest` and `body` closed except for `param`). -/
def inlineCall (param x : Nat) (arg : Atom V) (body rest : Expr V E) : Expr V E :=
  .letMove param arg (splice x rest body)

theorem inline_call_forward (isTrue : V → Bool) (param x : Nat) (arg : Atom V)
    (body rest : Expr V E) (ρ : Env V) {k : Nat} {o : Outcome V E}
    (hclosed : ∀ y, FreeIn body y → y = param)
    (hparam : FreeIn rest param → param = x)
    (hdisj : ∀ y, FreeIn rest y → y ≠ x → ¬ SpineBinds body y)
    (hne : o ≠ .timeout)
    (heval : eval isTrue param body (k + 1) ρ (.letCall x arg rest) = o) :
    eval isTrue param body (k + 1) ρ (inlineCall param x arg body rest) = o := by
  simp only [inlineCall, eval, evalExpr_letMove, evalExpr_letCall] at heval ⊢
  rw [splice_evalExpr isTrue _ x body rest (ρ.set param (evalAtom ρ arg)) hdisj]
  have hbody :
      eval isTrue param body k (fun _ => evalAtom ρ arg) body =
      eval isTrue param body k (ρ.set param (evalAtom ρ arg)) body := by
    apply eval_agree
    intro y hy
    have hyp := hclosed y hy
    simp [hyp, Env.set]
  cases hc : eval isTrue param body k (fun _ => evalAtom ρ arg) body with
  | timeout =>
    simp only [hc, bindOutcome] at heval
    exact absurd heval.symm hne
  | trap err =>
    simp only [hc, bindOutcome] at heval
    rw [hbody] at hc
    have hstep := eval_mono isTrue param body (Nat.le_succ k) (by simp) hc
    simp only [eval] at hstep
    rw [hstep]
    exact heval
  | val r =>
    simp only [hc, bindOutcome] at heval
    rw [hbody] at hc
    have hstep := eval_mono isTrue param body (Nat.le_succ k) (by simp) hc
    simp only [eval] at hstep
    rw [hstep]
    simp only [bindOutcome]
    rw [← heval]
    apply evalExpr_agree
    intro y hy
    simp only [Env.set]
    by_cases hyx : y = x
    · simp [hyx]
    · have hyp : y ≠ param := fun h => hyx (h ▸ hparam (h ▸ hy))
      simp [hyx, hyp]

theorem inline_call_backward (isTrue : V → Bool) (param x : Nat) (arg : Atom V)
    (body rest : Expr V E) (ρ : Env V) {k : Nat} {o : Outcome V E}
    (hclosed : ∀ y, FreeIn body y → y = param)
    (hparam : FreeIn rest param → param = x)
    (hdisj : ∀ y, FreeIn rest y → y ≠ x → ¬ SpineBinds body y)
    (hne : o ≠ .timeout)
    (heval : eval isTrue param body k ρ (inlineCall param x arg body rest) = o) :
    eval isTrue param body (k + 1) ρ (.letCall x arg rest) = o := by
  have hmove : eval isTrue param body k (ρ.set param (evalAtom ρ arg)) (splice x rest body) = o := by
    cases k <;> simp only [inlineCall, eval, evalExpr_letMove] at heval ⊢ <;> exact heval
  have heval' :
      (bindOutcome (eval isTrue param body k (ρ.set param (evalAtom ρ arg)) body) fun r =>
        eval isTrue param body k ((ρ.set param (evalAtom ρ arg)).set x r) rest) = o := by
    rw [← splice_equiv isTrue param body k x body rest (ρ.set param (evalAtom ρ arg)) hdisj]
    exact hmove
  simp only [eval, evalExpr_letCall]
  have hbody :
      eval isTrue param body k (fun _ => evalAtom ρ arg) body =
      eval isTrue param body k (ρ.set param (evalAtom ρ arg)) body := by
    apply eval_agree
    intro y hy
    have hyp := hclosed y hy
    simp [hyp, Env.set]
  rw [hbody]
  cases hc : eval isTrue param body k (ρ.set param (evalAtom ρ arg)) body with
  | timeout =>
    simp only [hc, bindOutcome] at heval'
    exact absurd heval'.symm hne
  | trap err =>
    simp only [hc, bindOutcome] at heval'
    exact heval'
  | val r =>
    simp only [hc, bindOutcome] at heval'
    simp only [bindOutcome]
    have hrest :
        eval isTrue param body k (ρ.set x r) rest =
        eval isTrue param body k ((ρ.set param (evalAtom ρ arg)).set x r) rest := by
      apply eval_agree
      intro y hy
      simp only [Env.set]
      by_cases hyx : y = x
      · simp [hyx]
      · have hyp : y ≠ param := fun h => hyx (h ▸ hparam (h ▸ hy))
        simp [hyx, hyp]
    rw [← hrest] at heval'
    exact eval_mono isTrue param body (Nat.le_succ k) hne heval'

/-- **Full Semantic Equivalence of Self-Inlining**: both terminating/trapping outcomes and divergence
    are preserved identically under once-only ANF self-inlining. -/
theorem inline_call_equiv (isTrue : V → Bool) (param x : Nat) (arg : Atom V)
    (body rest : Expr V E) (ρ : Env V)
    (hclosed : ∀ y, FreeIn body y → y = param)
    (hparam : FreeIn rest param → param = x)
    (hdisj : ∀ y, FreeIn rest y → y ≠ x → ¬ SpineBinds body y) :
    (∀ o, HasResult isTrue param body ρ (inlineCall param x arg body rest) o ↔
          HasResult isTrue param body ρ (.letCall x arg rest) o) ∧
    (Diverges isTrue param body ρ (inlineCall param x arg body rest) ↔
     Diverges isTrue param body ρ (.letCall x arg rest)) := by
  have hres : ∀ o, HasResult isTrue param body ρ (inlineCall param x arg body rest) o ↔
                   HasResult isTrue param body ρ (.letCall x arg rest) o := by
    intro o
    constructor
    · rintro ⟨hne, k, hk⟩
      exact ⟨hne, k + 1, inline_call_backward isTrue param x arg body rest ρ hclosed hparam hdisj hne hk⟩
    · rintro ⟨hne, k, hk⟩
      cases k with
      | zero =>
        simp only [eval, evalExpr_letCall, bindOutcome] at hk
        exact absurd hk.symm hne
      | succ k =>
        exact ⟨hne, k + 1, inline_call_forward isTrue param x arg body rest ρ hclosed hparam hdisj hne hk⟩
  refine ⟨hres, ?_⟩
  constructor
  · intro hdiv k
    cases h : eval isTrue param body k ρ (.letCall x arg rest) with
    | timeout => rfl
    | val v =>
      have ⟨_, k', hk'⟩ := (hres (.val v)).mpr ⟨by simp, k, h⟩
      rw [hdiv k'] at hk'
      cases hk'
    | trap err =>
      have ⟨_, k', hk'⟩ := (hres (.trap err)).mpr ⟨by simp, k, h⟩
      rw [hdiv k'] at hk'
      cases hk'
  · intro hdiv k
    cases h : eval isTrue param body k ρ (inlineCall param x arg body rest) with
    | timeout => rfl
    | val v =>
      have ⟨_, k', hk'⟩ := (hres (.val v)).mp ⟨by simp, k, h⟩
      rw [hdiv k'] at hk'
      cases hk'
    | trap err =>
      have ⟨_, k', hk'⟩ := (hres (.trap err)).mp ⟨by simp, k, h⟩
      rw [hdiv k'] at hk'
      cases hk'

/-! ## A Second Function: the Helper of `backend/Rebuilds.scala` -/

/-- A call of another function than the one the code is in: `helper v` says that the argument `v` is for it, and `call`
    then does what its `body` does. One that does not call itself, not through others either, has such a `call`. Its
    body in place of the call gives the same value, trap or lack of an end, whatever `rest` does with it. -/
theorem helper_equiv (isTrue : V → Bool) (call : V → Outcome V E) (helper : V → Prop)
    (param x : Nat) (arg : Atom V) (body rest : Expr V E) (ρ : Env V)
    (hcall : ∀ v, helper v → call v = evalExpr isTrue call body (fun _ => v))
    (harg : helper (evalAtom ρ arg))
    (hclosed : ∀ y, FreeIn body y → y = param)
    (hparam : FreeIn rest param → param = x)
    (hdisj : ∀ y, FreeIn rest y → y ≠ x → ¬ SpineBinds body y) :
    evalExpr isTrue call (inlineCall param x arg body rest) ρ =
      evalExpr isTrue call (.letCall x arg rest) ρ := by
  have hbody : evalExpr isTrue call body (ρ.set param (evalAtom ρ arg)) =
      evalExpr isTrue call body (fun _ => evalAtom ρ arg) := by
    apply evalExpr_agree
    intro y hy
    simp [Env.set, hclosed y hy]
  unfold inlineCall
  rw [evalExpr_letMove, splice_evalExpr isTrue call x body rest _ hdisj, evalExpr_letCall, hcall _ harg, hbody]
  cases evalExpr isTrue call body (fun _ => evalAtom ρ arg) with
  | trap e => rfl
  | timeout => rfl
  | val v =>
    show evalExpr isTrue call rest _ = evalExpr isTrue call rest _
    apply evalExpr_agree
    intro y hy
    simp only [Env.set]
    by_cases hyx : y = x
    · simp [hyx]
    · have hyp : y ≠ param := fun h => hyx (h ▸ hparam (h ▸ hy))
      simp [hyx, hyp]

/-- A helper that calls itself has no body to put in place once and for all: where `call` is not what the body does, the
    result differs. Here the call has no end, and the body has. -/
theorem helper_needs_its_body :
    evalExpr (E := Nat) (fun v => v == 1) (fun _ => .timeout) (inlineCall 0 1 (.lit 7) (.ret (.var 0)) (.ret (.var 1)))
        (fun _ => (0 : Nat)) ≠
      evalExpr (fun v => v == 1) (fun _ => .timeout) (.letCall 1 (.lit 7) (.ret (.var 1))) (fun _ => 0) := by
  simp [inlineCall, splice, evalExpr, bindOutcome, evalAtom]

/-! ## 3. Dominating Pure/Deterministic Call Sharing -/

/-- **Dominating Call Sharing Equivalence**:
    If `x₁` already holds the result of a dominating pure deterministic call `evalCall ... v`
    (which succeeded with value `ρ x₁` without trapping or diverging), then replacing a later
    self-call `letCall x₂ arg rest` where `evalAtom ρ arg = v` with `letMove x₂ (.var x₁) rest`
    preserves exact semantic results (values, traps, and divergence).
    Notice:
    - If the earlier call `x₁` had trapped or diverged, execution never reaches this point.
    - Any intermediate trapping operations between `x₁` and `x₂` remain in place and run before `x₂`.
    - Duplicating `ρ x₁` is valid because `V` models duplicable (non-linear / non-affine) scalar values. -/
theorem share_dominating_equiv (isTrue : V → Bool) (param : Nat) (body : Expr V E)
    (x₁ x₂ : Nat) (arg : Atom V) (rest : Expr V E) (ρ : Env V)
    (hdom : ∃ k₀, evalCall isTrue param body k₀ (evalAtom ρ arg) = .val (ρ x₁)) :
    (∀ o, HasResult isTrue param body ρ (.letMove x₂ (.var x₁) rest) o ↔
          HasResult isTrue param body ρ (.letCall x₂ arg rest) o) ∧
    (Diverges isTrue param body ρ (.letMove x₂ (.var x₁) rest) ↔
     Diverges isTrue param body ρ (.letCall x₂ arg rest)) := by
  obtain ⟨k₀, hk₀⟩ := hdom
  have hres : ∀ o, HasResult isTrue param body ρ (.letMove x₂ (.var x₁) rest) o ↔
                   HasResult isTrue param body ρ (.letCall x₂ arg rest) o := by
    intro o
    constructor
    · rintro ⟨hne, k, hk⟩
      refine ⟨hne, max k k₀ + 1, ?_⟩
      simp only [eval, evalExpr_letCall]
      have hcall : eval isTrue param body (max k k₀) (fun _ => evalAtom ρ arg) body = .val (ρ x₁) :=
        eval_mono isTrue param body (Nat.le_max_right k k₀) (by simp) hk₀
      rw [hcall]
      simp only [bindOutcome]
      have hmove : eval isTrue param body k (ρ.set x₂ (ρ x₁)) rest = o := by
        cases k <;> simp only [eval, evalExpr_letMove, evalAtom] at hk ⊢ <;> exact hk
      have hle : k ≤ max k k₀ + 1 := Nat.le_trans (Nat.le_max_left k k₀) (Nat.le_succ _)
      exact eval_mono isTrue param body hle hne hmove
    · rintro ⟨hne, k, hk⟩
      cases k with
      | zero =>
        simp only [eval, evalExpr_letCall, bindOutcome] at hk
        exact absurd hk.symm hne
      | succ k =>
        simp only [eval, evalExpr_letCall] at hk
        cases hc : eval isTrue param body k (fun _ => evalAtom ρ arg) body with
        | timeout =>
          simp only [hc, bindOutcome] at hk
          exact absurd hk.symm hne
        | trap err =>
          have hcontra := eval_deterministic isTrue param body (by simp) (by simp) hc hk₀
          cases hcontra
        | val r =>
          have heq : r = ρ x₁ := by
            have hdet := eval_deterministic isTrue param body (by simp) (by simp) hc hk₀
            injection hdet
          subst heq
          simp only [hc, bindOutcome] at hk
          refine ⟨hne, k + 1, ?_⟩
          simp only [eval, evalExpr_letMove, evalAtom]
          exact hk
  refine ⟨hres, ?_⟩
  constructor
  · intro hdiv k
    cases h : eval isTrue param body k ρ (.letCall x₂ arg rest) with
    | timeout => rfl
    | val v =>
      have ⟨_, k', hk'⟩ := (hres (.val v)).mpr ⟨by simp, k, h⟩
      rw [hdiv k'] at hk'
      cases hk'
    | trap err =>
      have ⟨_, k', hk'⟩ := (hres (.trap err)).mpr ⟨by simp, k, h⟩
      rw [hdiv k'] at hk'
      cases hk'
  · intro hdiv k
    cases h : eval isTrue param body k ρ (.letMove x₂ (.var x₁) rest) with
    | timeout => rfl
    | val v =>
      have ⟨_, k', hk'⟩ := (hres (.val v)).mp ⟨by simp, k, h⟩
      rw [hdiv k'] at hk'
      cases hk'
    | trap err =>
      have ⟨_, k', hk'⟩ := (hres (.trap err)).mp ⟨by simp, k, h⟩
      rw [hdiv k'] at hk'
      cases hk'

/-! ## 4. Modular Integer Affine Equivalence (and Why Saturating Arithmetic Is Excluded) -/

/-- `(x + c₁) + c₂ = x + (c₁ + c₂)` in `BitVec w` (any bit width, signed or unsigned). -/
theorem affine_add_assoc {w : Nat} (x c₁ c₂ : BitVec w) :
    (x + c₁) + c₂ = x + (c₁ + c₂) :=
  BitVec.add_assoc x c₁ c₂

/-- `(x + c) - c = x` and `(x - c) + c = x` in `BitVec w` (e.g., `(slots + 1) - 1 = slots`). -/
theorem affine_add_sub_cancel {w : Nat} (x c : BitVec w) :
    (x + c) - c = x ∧ (x - c) + c = x :=
  ⟨BitVec.add_sub_cancel x c, BitVec.sub_add_cancel x c⟩

/-- `(x - 1) - 2 = (x - 2) - 1` in `BitVec w` (e.g., `fib(n - 3)` across expanded branches). -/
theorem affine_fib_overlap {w : Nat} (x : BitVec w) :
    (x - 1#w) - 2#w = (x - 2#w) - 1#w := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-1#w)]

/-- Unsigned 8-bit saturating addition and subtraction. -/
def satAddU8 (a b : Nat) : Nat := min 255 (a + b)
def satSubU8 (a b : Nat) : Nat := a - b

/-- **Saturating arithmetic breaks affine cancellation**: `(255 +_sat 1) -_sat 1 = 254 ≠ 255`,
    so `PrimOp.Saturating` must not enter affine value numbering. -/
theorem saturating_not_affine : satSubU8 (satAddU8 255 1) 1 ≠ 255 := by
  decide

/-! ## 5. Necessity of Purity, Non-Linearity, and Trap-Order Assumptions -/

/-- With an observable effect (counting calls), sharing two identical calls observes 1 call instead of 2. -/
def withLog (f : Nat → Nat × Nat) (a : Nat) : Nat × Nat :=
  let (r₁, c₁) := f a
  let (r₂, c₂) := f a
  (r₁ + r₂, c₁ + c₂)

def withLogShared (f : Nat → Nat × Nat) (a : Nat) : Nat × Nat :=
  let (r₁, c₁) := f a
  (r₁ + r₁, c₁)

theorem effectful_share_differs :
    withLog (fun x => (x + 1, 1)) 5 ≠ withLogShared (fun x => (x + 1, 1)) 5 := by
  decide

/-- With a linear/affine resource (each creation consumes 1 token from a supply and produces a unique handle),
    sharing the first handle duplicates a linear resource and consumes only 1 supply unit instead of 2. -/
def makeLinear (supply : Nat) : Option (Nat × Nat) :=
  match supply with
  | 0     => none
  | s + 1 => some (s, s)

def twoLinear (supply : Nat) : Option ((Nat × Nat) × Nat) :=
  match makeLinear supply with
  | none          => none
  | some (h₁, s₁) =>
    match makeLinear s₁ with
    | none          => none
    | some (h₂, s₂) => some ((h₁, h₂), s₂)

def sharedLinear (supply : Nat) : Option ((Nat × Nat) × Nat) :=
  match makeLinear supply with
  | none          => none
  | some (h₁, s₁) => some ((h₁, h₁), s₁)

theorem linear_resource_share_differs : twoLinear 2 ≠ sharedLinear 2 := by
  decide

/-- Reordering two distinct trapping checks changes which trap occurs first, showing why checked
    operations must stay in original evaluation order. -/
def trapSeq (a b : Except Nat Nat) : Except Nat Nat :=
  match a with
  | .error e => .error e
  | .ok x =>
    match b with
    | .error e => .error e
    | .ok y => .ok (x + y)

theorem trap_reorder_differs :
    trapSeq (.error 1) (.error 2) ≠ trapSeq (.error 2) (.error 1) := by
  intro h
  cases h

end Fixed.RecursiveInline
