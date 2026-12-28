/- Multi-prompt delimited multi-shot continuations: direct delimited semantics and
   yield-bubbling lowering agree.

   This is a small core language with pure values, `let` frames, nested handlers with
   distinct prompts, effect operations, clauses that may resume zero, one or many times
   (in tail or non-tail position, including nested handlers), and `abort`.

   Two operational semantics are defined over the same expressions and handlers:

   * `stepD` is the direct delimited-continuation machine. At an operation it searches
     the current continuation frames for the nearest matching prompt, captures the
     delimited context, and invokes the clause directly.
   * `stepY` is the yield-bubbling machine. A normal return is `Ctrl.ok`; an operation
     produces `Ctrl.yield` and unwinds frame by frame, wrapping its continuation into a
     `KFrame` chain; an unrelated inner handler is wrapped in `KFrame.prompt`; reaching
     the matching prompt clears the yield and invokes the clause with `resume` running
     the captured chain reinstalled under that prompt.

   `tail_resume_equiv` says a direct tail `resume(f arg)` clause, run in place with
   no yield and no continuation-frame allocation, is the same as yielding, bubbling to
   the prompt and immediately resuming.  `bubble_equiv` relates the two machines for
   every expression.  `multishot_equiv` gives the general and concrete multi-shot
   results and immutability of the captured chain; `abort_interacts_cleanly` proves
   that an abort in a resumed shot unwinds without building frames and is caught by an
   inner reinstalled handler or by the enclosing handler. -/
namespace Fixed.Continuation

/-- Operation identities for mixed contracts on one handler prompt. -/
inductive OpId where
  | linear
  | multishot
  | abortive
  deriving DecidableEq, Repr

/-- Values of the core language. -/
inductive Val where
  | nat (n : Nat)
  | bool (b : Bool)
  | unit
  | pair (a b : Val)
  | op (id : OpId) (arg : Val)
  | aborted
  deriving DecidableEq, Repr

/-- Per-operation contract of a handler clause. -/
inductive Contract where
  | normal
  | linear (v : Val)
  | abortive
  deriving DecidableEq, Repr

/-- Pairs of values are observations too; a tree is a nested pair. -/
def vadd : Val → Val → Val
  | .nat m, .nat n => .nat (m + n)
  | _, _ => .unit

def vpair : Val → Val → Val := .pair

/- Expressions and handlers. `letE e1 body` binds the result of `e1` by applying `body`.
   A clause receives the operation argument and returns an expression; `resume` runs the
   captured delimited continuation of the matching prompt. `ret` runs on normal completion
   of a handler body (and of each resumed shot). -/
mutual
/-- Expressions of the core language. -/
inductive Expr where
  | val (v : Val)
  | letE (e1 : Expr) (body : Val → Expr)
  | perform (p : Nat) (arg : Val)
  | resume (v : Val)
  | handle (h : Handler) (body : Expr)
  | abort
structure Handler where
  prompt : Nat
  clause : Val → Expr
  ret : Val → Expr
  /-- Present when the whole clause is a direct tail `resume(f arg)`. It is only an
      optimization marker; semantics always reads `clause`. -/
  tail : Option (Val → Val)
  /-- Per-operation contract: linear direct tail resume, abortive, or ordinary. -/
  contract : Val → Contract
end

/-- A handler whose single clause is the direct tail `resume(f arg)`. -/
def tailHandler (p : Nat) (f : Val → Val) (ret : Val → Expr) : Handler :=
  { prompt := p, clause := fun a => .resume (f a), ret := ret, tail := some f,
    contract := fun a => .linear (f a) }

/- Continuation frames captured by yield bubbling. The chain is stored outermost
   context first, with the innermost context at the bottom: `KFrame.frame body res k`
   processes `k` (the context inside the hole), then applies `body`; `KFrame.prompt h
   hres k` finishes `k` and runs `h.ret` (and catches matching operations on the way).
   This is the chain obtained by wrapping the current continuation as frames unwind. -/
mutual
/-- The captured yield continuation chain. -/
inductive KFrame where
  | done
  | frame (body : Val → Expr) (res : Res) (inner : KFrame)
  | prompt (h : Handler) (hres : Res) (inner : KFrame)
/-- The active clause's resume binding. -/
inductive Res where
  | none
  | some (h : Handler) (hres : Res) (kcap : KFrame)
end

/-- Frames of a direct continuation stack, head first (the next action after the hole). -/
inductive Frame where
  | letF (body : Val → Expr) (res : Res)
  | promptF (h : Handler) (hres : Res)

/-- Observations of an expression. -/
inductive Outcome where
  | value (v : Val)
  | aborted
  | uncaught (p : Nat) (arg : Val)
  deriving DecidableEq, Repr

/-- The control mode of the shared machine. `yield` is only reachable from the
    yield-bubbling semantics; in it `k` is the continuation built so far while unwinding
    to the matching prompt. -/
inductive Mode where
  | eval (e : Expr) (res : Res)
  | apply (v : Val)
  | yield (p : Nat) (k : KFrame) (arg : Val)
  | abort
  | done (o : Outcome)

structure Config where
  mode : Mode
  stack : List Frame

/-- The stack actions corresponding to a captured `KFrame` chain, head first. -/
def toStack : KFrame → List Frame
  | .done => []
  | .frame body res inner => toStack inner ++ [.letF body res]
  | .prompt h hres inner => toStack inner ++ [.promptF h hres]

/-- The action of normal completion on a direct/yield stack. -/
def applyStack (v : Val) : List Frame → Option Config
  | [] => some ⟨.done (.value v), []⟩
  | .letF body res :: rest => some ⟨.eval (body v) res, rest⟩
  | .promptF h hres :: rest => some ⟨.eval (h.ret v) hres, rest⟩

/-- Search direct continuation frames for the nearest matching prompt, capturing the
    delimited continuation as a `KFrame` chain. This is the direct capture. -/
def captureK (p : Nat) (k : KFrame) : List Frame → Option (KFrame × Handler × Res × List Frame)
  | [] => none
  | .letF body res :: rest => captureK p (.frame body res k) rest
  | .promptF h hres :: rest =>
      if p = h.prompt then some (k, h, hres, rest)
      else captureK p (.prompt h hres k) rest

/-- The direct target of an operation after capture: either invoke the clause with
    `resume` bound to the captured chain, or report the operation as uncaught. -/
def directPerform (p : Nat) (arg : Val) (stack : List Frame) : Config :=
  match captureK p .done stack with
  | none => ⟨.done (.uncaught p arg), []⟩
  | some (k, h, hres, rest) =>
      ⟨.eval (h.clause arg) (.some h hres k), rest⟩

/-- The target of a pending yield unwinding with already captured chain `k`. -/
def resolveYield (p : Nat) (k : KFrame) (arg : Val) (stack : List Frame) : Config :=
  match captureK p k stack with
  | none => ⟨.done (.uncaught p arg), []⟩
  | some (k', h, hres, rest) =>
      ⟨.eval (h.clause arg) (.some h hres k'), rest⟩

/-- The common evaluation/apply/abort/resume transitions, independent of the operation
    handling choice. -/
def stepCommon (perform : Nat → Val → List Frame → Option Config) (c : Config) : Option Config :=
  match c.mode with
  | .eval e res =>
    match e with
    | .val v => applyStack v c.stack
    | .letE e1 body => some ⟨.eval e1 res, .letF body res :: c.stack⟩
    | .perform p arg => perform p arg c.stack
    | .resume v =>
      match res with
      | .none => none
      | .some h hres kcap =>
        some ⟨.apply v, toStack kcap ++ .promptF h hres :: c.stack⟩
    | .handle h body => some ⟨.eval body res, .promptF h res :: c.stack⟩
    | .abort => some ⟨.abort, c.stack⟩
  | .apply v => applyStack v c.stack
  | .yield p k arg =>
    match c.stack with
    | [] => some ⟨.done (.uncaught p arg), []⟩
    | .letF body res :: rest =>
      some ⟨.yield p (.frame body res k) arg, rest⟩
    | .promptF h hres :: rest =>
      if p = h.prompt then
        some ⟨.eval (h.clause arg) (.some h hres k), rest⟩
      else
        some ⟨.yield p (.prompt h hres k) arg, rest⟩
  | .abort =>
    match c.stack with
    | [] => some ⟨.done .aborted, []⟩
    | .letF _ _ :: rest => some ⟨.abort, rest⟩
    | .promptF _ _ :: rest => applyStack .aborted rest
  | .done _ => none

/-- Direct delimited-continuation machine. -/
def stepD : Config → Option Config :=
  stepCommon fun p arg stack => some (directPerform p arg stack)

/-- Yield-bubbling machine. An operation produces a pending yield; the common yield
    transition unwinds frames and builds the captured `KFrame` chain. -/
def stepY : Config → Option Config :=
  stepCommon fun p arg stack => some ⟨.yield p .done arg, stack⟩

/-- The start configuration of an expression. -/
def start (e : Expr) : Config := ⟨.eval e .none, []⟩

/-- The finish configuration of an observation. -/
def finish (o : Outcome) : Config := ⟨.done o, []⟩

/-- A finite run: reflexive-transitive closure of a step function. -/
inductive Runs {α : Type} (step : α → Option α) : α → α → Prop where
  | refl (x : α) : Runs step x x
  | step {x y z : α} : step x = some y → Runs step y z → Runs step x z

theorem Runs.trans {α : Type} {step : α → Option α} {x y z : α}
    (h1 : Runs step x y) (h2 : Runs step y z) : Runs step x z := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

theorem Runs.of_step {α : Type} {step : α → Option α} {x y : α} (h : step x = some y) :
    Runs step x y :=
  .step h (.refl y)

theorem Runs.suffix_or {α : Type} {step : α → Option α} {a b c : α}
    (h1 : Runs step a b) (h2 : Runs step a c) :
    Runs step b c ∨ Runs step c b := by
  induction h1 generalizing c with
  | refl _ => exact Or.inl h2
  | @step x y z hs htail ih =>
    cases h2 with
    | refl _ => exact Or.inr (.step hs htail)
    | @step _ y' c hs' htail' =>
      have hy : y' = y := Option.some.inj (hs'.symm.trans hs)
      subst hy
      exact ih htail'

/-! ## Tail resume in place -/

/-- Search a stack for the nearest matching prompt, returning the prefix frames without
    building a `KFrame` chain. -/
def capturePrefix (p : Nat) : List Frame → Option (List Frame × Handler × Res × List Frame)
  | [] => none
  | .letF body res :: rest =>
      match capturePrefix p rest with
      | none => none
      | some (pre, h, hres, kOuter) => some (.letF body res :: pre, h, hres, kOuter)
  | .promptF h hres :: rest =>
      if p = h.prompt then some ([], h, hres, rest)
      else match capturePrefix p rest with
        | none => none
        | some (pre, h', hres', kOuter) => some (.promptF h hres :: pre, h', hres', kOuter)

theorem capturePrefix_spec_k (p : Nat) (k : KFrame) : ∀ (stack : List Frame)
    (pre : List Frame) (h : Handler) (hres : Res) (rest : List Frame),
    capturePrefix p stack = some (pre, h, hres, rest) →
    ∃ k', captureK p k stack = some (k', h, hres, rest) ∧
      toStack k' = toStack k ++ pre ∧ stack = pre ++ .promptF h hres :: rest := by
  intro stack
  induction stack generalizing k with
  | nil =>
    intro pre h hres rest hp
    simp [capturePrefix] at hp
  | cons frame rest ih =>
    intro pre h hres kOuter hp
    cases frame with
    | letF body res =>
      simp only [capturePrefix] at hp
      cases hrec : capturePrefix p rest with
      | none => simp [hrec] at hp
      | some triple =>
        obtain ⟨preTail, h', hres', kOuter'⟩ := triple
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
        obtain ⟨k', hck, hts, hsplit⟩ :=
          ih (KFrame.frame body res k) preTail h' hres' kOuter' hrec
        refine ⟨k', ?_, ?_, ?_⟩
        · simp only [captureK, hck]
        · rw [hts]
          simp only [toStack, List.append_assoc, List.singleton_append]
        · simp only [hsplit, List.cons_append]
    | promptF h0 hres0 =>
      by_cases hp0 : p = h0.prompt
      · subst hp0
        simp only [capturePrefix, ite_true, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
        refine ⟨k, ?_, ?_, rfl⟩
        · simp only [captureK, ite_true]
        · simp only [List.append_nil]
      · simp only [capturePrefix, hp0, ite_false] at hp
        cases hrec : capturePrefix p rest with
        | none => simp [hrec] at hp
        | some triple =>
          obtain ⟨preTail, h', hres', kOuter'⟩ := triple
          simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
          obtain ⟨k', hck, hts, hsplit⟩ :=
            ih (KFrame.prompt h0 hres0 k) preTail h' hres' kOuter' hrec
          refine ⟨k', ?_, ?_, ?_⟩
          · simp only [captureK, hp0, ite_false, hck]
          · rw [hts]
            simp only [toStack, List.append_assoc, List.singleton_append]
          · simp only [hsplit, List.cons_append]

/-! ## Concrete examples: multi-shot, return once per leaf, abort -/

def plainHandler (p : Nat) (clause ret : Val → Expr) : Handler :=
  { prompt := p, clause := clause, ret := ret, tail := none,
    contract := fun _ => .normal }

/-- One operation, two shots combined by a clause; the return clause maps each shot's
    value before returning it to the clause. -/
def twoShotExpr (p : Nat) (v1 v2 : Val) (f : Val → Val) : Expr :=
  Expr.handle
    (plainHandler p
      (fun _ =>
        .letE (.resume v1) (fun r1 =>
          .letE (.resume v2) (fun r2 => .val (.pair r1 r2))))
      (fun v => .val (f v)))
    (.letE (.perform p .unit) (fun x => .val x))

/-- Two shots summed by the clause. -/
def twoShotSum : Expr :=
  Expr.handle
    (plainHandler 7
      (fun _ =>
        .letE (.resume (.nat 1)) (fun r1 =>
          .letE (.resume (.nat 2)) (fun r2 => .val (vadd r1 r2))))
      (fun v => .val v))
    (.letE (.perform 7 .unit) (fun x => .val x))

/-- Nested handlers with distinct prompts, each resuming twice: four leaves. -/
def nestedMultiShot : Expr :=
  Expr.handle
    (plainHandler 0
      (fun _ =>
        .letE (.resume (.nat 1)) (fun r1 =>
          .letE (.resume (.nat 2)) (fun r2 => .val (.pair r1 r2))))
      (fun v => .val v))
    (Expr.handle
      (plainHandler 1
        (fun _ =>
          .letE (.resume (.nat 3)) (fun r1 =>
            .letE (.resume (.nat 4)) (fun r2 => .val (.pair r1 r2))))
        (fun v => .val v))
      (.letE (.perform 0 .unit) (fun o =>
        .letE (.perform 1 .unit) (fun y => .val (.pair o y)))))

def expectedTree : Val :=
  .pair (.pair (.pair (.nat 1) (.nat 3)) (.pair (.nat 1) (.nat 4)))
        (.pair (.pair (.nat 2) (.nat 3)) (.pair (.nat 2) (.nat 4)))

/-- The captured continuation chain used by every shot; two shots read the same chain. -/
def shotConfig (h : Handler) (hres : Res) (k : KFrame) (rest : List Frame) (v : Val) : Config :=
  ⟨.apply v, toStack k ++ .promptF h hres :: rest⟩

/-- Abort in a resumed shot with an inner handler crossed by the yield: the inner
    reinstalled handle catches it, and the outer handler's return clause still runs. -/
def abortInnerExpr : Expr :=
  Expr.handle
    (plainHandler 0
      (fun _ => .resume .unit)
      (fun v => .val (.pair (.nat 0) v)))
    (Expr.handle
      (plainHandler 1
        (fun _ => .val (.nat 99))
        (fun v => .val v))
      (.letE (.perform 0 .unit) (fun _ => .abort)))

/-- Abort in a resumed shot with no inner handler: it reaches the enclosing handler. -/
def abortOuterExpr : Expr :=
  Expr.handle
    (plainHandler 0
      (fun _ => .resume .unit)
      (fun v => .val (.pair (.nat 0) v)))
    (.letE (.perform 0 .unit) (fun _ => .abort))

/-! ## Fueled execution (for concrete tests) -/

/-- Iterate a step function for at most `fuel` steps, stopping at `done`. -/
def runWith (step : Config → Option Config) : Nat → Config → Option Outcome
  | 0, c =>
    match c.mode with
    | .done o => some o
    | _ => none
  | n + 1, c =>
    match c.mode with
    | .done o => some o
    | _ =>
      match step c with
      | none => none
      | some c' => runWith step n c'

/-- Fueled direct run. -/
def runD (fuel : Nat) (c : Config) : Option Outcome := runWith stepD fuel c

/-- Fueled yield-bubbling run. -/
def runY (fuel : Nat) (c : Config) : Option Outcome := runWith stepY fuel c

/-! ## Mixed per-operation contracts on one prompt -/

def linearArg (x : Val) : Val := .op .linear x
def multishotArg (x : Val) : Val := .op .multishot x
def abortiveArg : Val := .op .abortive .unit

def mixedSucc (v : Val) : Val := vadd v (.nat 1)

/-- One plain prompt `p` serving three operations:
    * `linear` (`visited`): direct tail `resume(f x)` (in place, no yield);
    * `multishot` (`choose`): non-tail clause resuming twice;
    * `abortive` (`prune -> !`): a clause that aborts without resuming. -/
def mixedHandler (p : Nat) (f : Val → Val) (ret : Val → Expr) : Handler :=
  { prompt := p
    clause := fun arg =>
      match arg with
      | .op .linear x => .resume (f x)
      | .op .multishot x =>
        .letE (.resume x) (fun r1 =>
          .letE (.resume (vadd x (.nat 1))) (fun r2 => .val (.pair r1 r2)))
      | .op .abortive _ => .abort
      | _ => .val .unit
    ret := ret
    tail := none
    contract := fun arg =>
      match arg with
      | .op .linear x => .linear (f x)
      | .op .abortive _ => .abortive
      | _ => .normal }

/-- Optimized mixed-contract machine: a linear operation runs directly in place
    (`apply` on the original stack, no yield, no `KFrame` allocation), an abortive
    operation jumps to the abort mode past the matching prompt without building frames,
    and every other operation bubbles exactly like `stepY`. -/
def stepM : Config → Option Config :=
  stepCommon fun p arg stack =>
    match capturePrefix p stack with
    | some (_, h, _, rest) =>
      match h.contract arg with
      | .linear v => some ⟨.apply v, stack⟩
      | .abortive => some ⟨.abort, rest⟩
      | .normal => some ⟨.yield p .done arg, stack⟩
    | none => some ⟨.yield p .done arg, stack⟩

def runM (fuel : Nat) (c : Config) : Option Outcome := runWith stepM fuel c

/-- Mixed linear-then-multishot program: `let x = linear 2 in let y = multishot 5 in
    val (x, y)`. The linear op returns `f 2 = 3` in place; the multishot op resumes
    with 5 and 6, yielding `((3,5),(3,6))`. -/
def mixedProgram : Expr :=
  Expr.handle (mixedHandler 7 mixedSucc (fun v => .val v))
    (.letE (.perform 7 (.op .linear (.nat 2))) (fun x =>
      .letE (.perform 7 (.op .multishot (.nat 5))) (fun y =>
        .val (.pair x y))))

def mixedExpected : Outcome :=
  .value (.pair (.pair (.nat 3) (.nat 5)) (.pair (.nat 3) (.nat 6)))

/-- Mixed program that runs the linear op then the abortive op. -/
def mixedAbortProgram : Expr :=
  Expr.handle (mixedHandler 7 mixedSucc (fun v => .val v))
    (.letE (.perform 7 (.op .linear (.nat 2))) (fun x =>
      .letE (.perform 7 (.op .abortive .unit)) (fun y =>
        .val (.pair x y))))

/-! ## Yield bubbling reaches the direct capture -/

/-- Unwinding a pending yield through a stack reaches exactly the configuration the
    direct machine jumps to: either an uncaught operation or `eval` of the matching
    clause with the captured `KFrame` chain as its resume context. -/
theorem yield_reaches_direct (p : Nat) (k : KFrame) (arg : Val) (stack : List Frame) :
    Runs stepY ⟨.yield p k arg, stack⟩ (resolveYield p k arg stack) := by
  induction stack generalizing k with
  | nil =>
    refine .step ?_ (.refl _)
    simp only [stepY, stepCommon, resolveYield, captureK]
  | cons frame rest ih =>
    cases frame with
    | letF body res =>
      have hr : resolveYield p k arg (Frame.letF body res :: rest) =
          resolveYield p (.frame body res k) arg rest := by
        simp only [resolveYield, captureK]
      rw [hr]
      exact .step (by simp only [stepY, stepCommon]) (ih (.frame body res k))
    | promptF h hres =>
      by_cases hp : p = h.prompt
      · subst hp
        have hr : resolveYield h.prompt k arg (Frame.promptF h hres :: rest) =
            ⟨.eval (h.clause arg) (.some h hres k), rest⟩ := by
          simp only [resolveYield, captureK, ite_true]
        rw [hr]
        exact .step (by simp only [stepY, stepCommon, ite_true]) (.refl _)
      · have hr : resolveYield p k arg (Frame.promptF h hres :: rest) =
            resolveYield p (.prompt h hres k) arg rest := by
          simp only [resolveYield, captureK, hp, ite_false]
        rw [hr]
        exact .step (by simp only [stepY, stepCommon, hp, ite_false])
          (ih (.prompt h hres k))

/-- Every direct step is simulated by zero or more yield-bubbling steps. -/
theorem stepD_runsY (c c' : Config) (hs : stepD c = some c') :
    Runs stepY c c' := by
  obtain ⟨mode, stack⟩ := c
  cases mode with
  | eval e res =>
    cases e with
    | perform p arg =>
      have hY : stepY ⟨Mode.eval (.perform p arg) res, stack⟩ =
          some ⟨.yield p .done arg, stack⟩ := by
        simp only [stepY, stepCommon]
      have hD : stepD ⟨Mode.eval (.perform p arg) res, stack⟩ =
          some (directPerform p arg stack) := by
        simp only [stepD, stepCommon]
      rw [hD] at hs
      cases hs
      apply Runs.step hY
      exact yield_reaches_direct p .done arg stack
    | val v =>
      have h : stepY ⟨Mode.eval (.val v) res, stack⟩ = stepD ⟨Mode.eval (.val v) res, stack⟩ := by
        simp only [stepY, stepD, stepCommon]
      have hY : stepY ⟨Mode.eval (.val v) res, stack⟩ = some c' := by
        rw [h]; exact hs
      exact Runs.of_step hY
    | letE e1 body =>
      have h : stepY ⟨Mode.eval (.letE e1 body) res, stack⟩ = stepD ⟨Mode.eval (.letE e1 body) res, stack⟩ := by
        simp only [stepY, stepD, stepCommon]
      have hY : stepY ⟨Mode.eval (.letE e1 body) res, stack⟩ = some c' := by
        rw [h]; exact hs
      exact Runs.of_step hY
    | resume v =>
      have h : stepY ⟨Mode.eval (.resume v) res, stack⟩ = stepD ⟨Mode.eval (.resume v) res, stack⟩ := by
        simp only [stepY, stepD, stepCommon]
      have hY : stepY ⟨Mode.eval (.resume v) res, stack⟩ = some c' := by
        rw [h]; exact hs
      exact Runs.of_step hY
    | handle h body =>
      have hEq : stepY ⟨Mode.eval (.handle h body) res, stack⟩ = stepD ⟨Mode.eval (.handle h body) res, stack⟩ := by
        simp only [stepY, stepD, stepCommon]
      have hY : stepY ⟨Mode.eval (.handle h body) res, stack⟩ = some c' := by
        rw [hEq]; exact hs
      exact Runs.of_step hY
    | abort =>
      have h : stepY ⟨Mode.eval .abort res, stack⟩ = stepD ⟨Mode.eval .abort res, stack⟩ := by
        simp only [stepY, stepD, stepCommon]
      have hY : stepY ⟨Mode.eval .abort res, stack⟩ = some c' := by
        rw [h]; exact hs
      exact Runs.of_step hY
  | apply v =>
    have h : stepY ⟨Mode.apply v, stack⟩ = stepD ⟨Mode.apply v, stack⟩ := by
      simp only [stepY, stepD, stepCommon]
    have hY : stepY ⟨Mode.apply v, stack⟩ = some c' := by
      rw [h]; exact hs
    exact Runs.of_step hY
  | abort =>
    have h : stepY ⟨Mode.abort, stack⟩ = stepD ⟨Mode.abort, stack⟩ := by
      simp only [stepY, stepD, stepCommon]
    have hY : stepY ⟨Mode.abort, stack⟩ = some c' := by
      rw [h]; exact hs
    exact Runs.of_step hY
  | yield p k arg =>
    have h : stepY ⟨Mode.yield p k arg, stack⟩ = stepD ⟨Mode.yield p k arg, stack⟩ := by
      simp only [stepY, stepD, stepCommon]
    have hY : stepY ⟨Mode.yield p k arg, stack⟩ = some c' := by
      rw [h]; exact hs
    exact Runs.of_step hY
  | done o =>
    simp only [stepD, stepCommon] at hs
    cases hs

theorem runsD_to_runsY {c d : Config} (h : Runs stepD c d) : Runs stepY c d := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact (stepD_runsY _ _ hs).trans ih

/-! ## Yield bubbling corresponds to a direct run -/

/-- A pending yield is synchronized with the direct configuration it resolves to. -/
def Sync (d y : Config) : Prop :=
  d = y ∨ ∃ (p : Nat) (k : KFrame) (arg : Val) (stack : List Frame),
    y = ⟨.yield p k arg, stack⟩ ∧ d = resolveYield p k arg stack

theorem Sync.of_eq {d y : Config} (h : d = y) : Sync d y := Or.inl h

theorem Sync.eq_of_not_yield {d y : Config} (h : Sync d y)
    (hy : ∀ p k arg, y.mode ≠ Mode.yield p k arg) : d = y := by
  rcases h with h | ⟨p, k, arg, stack, hY, _⟩
  · exact h
  · exfalso
    apply hy p k arg
    rw [hY]

theorem sync_stepY {d y y' : Config} (hsync : Sync d y) (hs : stepY y = some y') :
    ∃ d', Runs stepD d d' ∧ Sync d' y' := by
  obtain ⟨mode, stack⟩ := y
  cases mode with
  | done o =>
    simp only [stepY, stepCommon] at hs
    cases hs
  | abort =>
    have hd : d = ⟨Mode.abort, stack⟩ := hsync.eq_of_not_yield (by simp)
    subst hd
    have hEq : stepD ⟨Mode.abort, stack⟩ = stepY ⟨Mode.abort, stack⟩ := by
      simp only [stepD, stepY, stepCommon]
    have hstep : stepD ⟨Mode.abort, stack⟩ = some y' := by rw [hEq]; exact hs
    exact ⟨y', Runs.of_step hstep, Sync.of_eq rfl⟩
  | apply v =>
    have hd : d = ⟨Mode.apply v, stack⟩ := hsync.eq_of_not_yield (by simp)
    subst hd
    have hEq : stepD ⟨Mode.apply v, stack⟩ = stepY ⟨Mode.apply v, stack⟩ := by
      simp only [stepD, stepY, stepCommon]
    have hstep : stepD ⟨Mode.apply v, stack⟩ = some y' := by rw [hEq]; exact hs
    exact ⟨y', Runs.of_step hstep, Sync.of_eq rfl⟩
  | yield p k arg =>
    rcases hsync with hEq | ⟨p', k', arg', stack', hY, hRes⟩
    · subst hEq
      have hstep : stepD ⟨Mode.yield p k arg, stack⟩ = some y' := by
        have hSD : stepD ⟨Mode.yield p k arg, stack⟩ =
            stepY ⟨Mode.yield p k arg, stack⟩ := by
          simp only [stepD, stepY, stepCommon]
        rw [hSD]; exact hs
      exact ⟨y', Runs.of_step hstep, Sync.of_eq rfl⟩
    · simp only [Config.mk.injEq, Mode.yield.injEq] at hY
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hY
      revert hs hRes
      cases stack with
      | nil =>
        intro hs hRes
        have hr : resolveYield p k arg [] = ⟨.done (.uncaught p arg), []⟩ := by
          simp only [resolveYield, captureK]
        have hs' := hs
        simp only [stepY, stepCommon] at hs'
        cases hs'
        refine ⟨_, Runs.refl _, ?_⟩
        exact Sync.of_eq (by rw [show d = resolveYield p k arg [] from hRes, hr])
      | cons frame rest =>
        intro hs hRes
        cases frame with
        | letF body res =>
          have hs' := hs
          simp only [stepY, stepCommon] at hs'
          cases hs'
          refine ⟨_, Runs.refl _, ?_⟩
          right
          refine ⟨p, .frame body res k, arg, rest, rfl, ?_⟩
          rw [show d = resolveYield p k arg (Frame.letF body res :: rest) from hRes]
          simp [resolveYield, captureK]
        | promptF h hres =>
          by_cases hp : p = h.prompt
          · subst hp
            have hs' := hs
            simp only [stepY, stepCommon, ite_true] at hs'
            cases hs'
            refine ⟨_, Runs.refl _, ?_⟩
            apply Sync.of_eq
            rw [show d = resolveYield h.prompt k arg (Frame.promptF h hres :: rest) from hRes]
            simp [resolveYield, captureK]
          · have hs' := hs
            simp only [stepY, stepCommon, hp, ite_false] at hs'
            cases hs'
            refine ⟨_, Runs.refl _, ?_⟩
            right
            refine ⟨p, .prompt h hres k, arg, rest, rfl, ?_⟩
            rw [show d = resolveYield p k arg (Frame.promptF h hres :: rest) from hRes]
            simp [resolveYield, captureK, hp]
  | eval e res =>
    have hd : d = ⟨Mode.eval e res, stack⟩ := hsync.eq_of_not_yield (by simp)
    subst hd
    cases e with
    | perform p arg =>
      simp only [stepY, stepCommon] at hs
      cases hs
      refine ⟨directPerform p arg stack, Runs.of_step ?_, ?_⟩
      · simp only [stepD, stepCommon]
      · right
        refine ⟨p, .done, arg, stack, rfl, rfl⟩
    | val v =>
      have hEq : stepD ⟨Mode.eval (.val v) res, stack⟩ =
          stepY ⟨Mode.eval (.val v) res, stack⟩ := by
        simp only [stepD, stepY, stepCommon]
      have hstep : stepD ⟨Mode.eval (.val v) res, stack⟩ = some y' := by rw [hEq]; exact hs
      exact ⟨y', Runs.of_step hstep, Sync.of_eq rfl⟩
    | letE e1 body =>
      have hEq : stepD ⟨Mode.eval (.letE e1 body) res, stack⟩ =
          stepY ⟨Mode.eval (.letE e1 body) res, stack⟩ := by
        simp only [stepD, stepY, stepCommon]
      have hstep : stepD ⟨Mode.eval (.letE e1 body) res, stack⟩ = some y' := by rw [hEq]; exact hs
      exact ⟨y', Runs.of_step hstep, Sync.of_eq rfl⟩
    | resume v =>
      have hEq : stepD ⟨Mode.eval (.resume v) res, stack⟩ =
          stepY ⟨Mode.eval (.resume v) res, stack⟩ := by
        simp only [stepD, stepY, stepCommon]
      have hstep : stepD ⟨Mode.eval (.resume v) res, stack⟩ = some y' := by rw [hEq]; exact hs
      exact ⟨y', Runs.of_step hstep, Sync.of_eq rfl⟩
    | handle h body =>
      have hEq : stepD ⟨Mode.eval (.handle h body) res, stack⟩ =
          stepY ⟨Mode.eval (.handle h body) res, stack⟩ := by
        simp only [stepD, stepY, stepCommon]
      have hstep : stepD ⟨Mode.eval (.handle h body) res, stack⟩ = some y' := by rw [hEq]; exact hs
      exact ⟨y', Runs.of_step hstep, Sync.of_eq rfl⟩
    | abort =>
      have hEq : stepD ⟨Mode.eval .abort res, stack⟩ =
          stepY ⟨Mode.eval .abort res, stack⟩ := by
        simp only [stepD, stepY, stepCommon]
      have hstep : stepD ⟨Mode.eval .abort res, stack⟩ = some y' := by rw [hEq]; exact hs
      exact ⟨y', Runs.of_step hstep, Sync.of_eq rfl⟩

theorem runsY_to_runsD_from {c0 y : Config} (hy : Runs stepY c0 y) :
    ∀ d0, Sync d0 c0 → ∃ d, Runs stepD d0 d ∧ Sync d y := by
  induction hy with
  | refl x => intro d0 h0; exact ⟨d0, .refl _, h0⟩
  | step hs _ ih =>
    intro d0 h0
    obtain ⟨d1, hstep, hsync1⟩ := sync_stepY h0 hs
    obtain ⟨d2, hruns, hsync2⟩ := ih d1 hsync1
    exact ⟨d2, hstep.trans hruns, hsync2⟩

theorem runsY_to_runsD_start {e : Expr} {y : Config}
    (hy : Runs stepY (start e) y) :
    ∃ d, Runs stepD (start e) d ∧ Sync d y :=
  runsY_to_runsD_from hy (start e) (Sync.of_eq rfl)

/-- **Yield-bubbling equals direct delimited-continuation semantics.**  For every
    expression and observation, the yield-bubbling machine reaches the observation iff
    the direct machine does. -/
theorem bubble_equiv (e : Expr) (o : Outcome) :
    Runs stepD (start e) (finish o) ↔ Runs stepY (start e) (finish o) := by
  constructor
  · exact runsD_to_runsY
  · intro hy
    obtain ⟨d, hd, hsync⟩ := runsY_to_runsD_start hy
    have hd' : d = finish o :=
      hsync.eq_of_not_yield (by intro p k arg; simp [finish])
    subst hd'
    exact hd

theorem runsY_from_finish {o : Outcome} {y : Config}
    (h : Runs stepY (finish o) y) : y = finish o := by
  cases h with
  | refl _ => rfl
  | step hs _ => simp [stepY, stepCommon, finish] at hs

/-- **Tail resume in place.**  When the nearest matching handler's clause is the direct
    tail `resume(f arg)`, yield bubbling through the prefix frames and the clause reaches
    exactly `apply (f arg)` on the original stack: no `KFrame` chain is allocated in the
    in-place path, and the outcome of the program is unchanged. -/
theorem tail_resume_equiv (p : Nat) (f : Val → Val) (ret : Val → Expr)
    (arg : Val) (res : Res) (stack : List Frame)
    (pre : List Frame) (h : Handler) (hres : Res) (rest : List Frame)
    (hcap : capturePrefix p stack = some (pre, h, hres, rest))
    (htail : h = tailHandler p f ret) :
    Runs stepY ⟨.eval (.perform p arg) res, stack⟩ ⟨.apply (f arg), stack⟩ ∧
      (∀ o : Outcome,
        Runs stepY ⟨.eval (.perform p arg) res, stack⟩ (finish o) ↔
        Runs stepY ⟨.apply (f arg), stack⟩ (finish o)) := by
  obtain ⟨k, hck, hts, hsplit⟩ :=
    capturePrefix_spec_k p .done stack pre h hres rest hcap
  simp only [toStack, List.nil_append] at hts
  have hstepPerform : stepY ⟨.eval (.perform p arg) res, stack⟩ =
      some ⟨.yield p .done arg, stack⟩ := by
    simp only [stepY, stepCommon]
  have hreach : Runs stepY ⟨.yield p .done arg, stack⟩
      ⟨.eval (h.clause arg) (.some h hres k), rest⟩ := by
    have hreachY := yield_reaches_direct p .done arg stack
    have hr : resolveYield p .done arg stack =
        ⟨.eval (h.clause arg) (.some h hres k), rest⟩ := by
      simp only [resolveYield, hck]
    rwa [hr] at hreachY
  have hclause : h.clause arg = .resume (f arg) := by
    subst htail
    rfl
  have hstepResume : stepY ⟨.eval (h.clause arg) (.some h hres k), rest⟩ =
      some ⟨.apply (f arg), stack⟩ := by
    rw [hclause]
    simp only [stepY, stepCommon]
    rw [hts, hsplit]
  have hpath : Runs stepY ⟨.eval (.perform p arg) res, stack⟩
      ⟨.apply (f arg), stack⟩ :=
    .step hstepPerform (hreach.trans (.step hstepResume (.refl _)))
  refine ⟨hpath, fun o => ?_⟩
  constructor
  · intro hrun
    rcases Runs.suffix_or hpath hrun with hbc | hcb
    · exact hbc
    · exfalso
      have he : (⟨.apply (f arg), stack⟩ : Config) = finish o := runsY_from_finish hcb
      have hm : Mode.apply (f arg) = Mode.done o := congrArg Config.mode he
      cases hm
  · intro hrun
    exact hpath.trans hrun

/-- **Return runs once per leaf.**  For any two shot values and any return clause, the
    two-shot clause sees the return-clause image of each shot exactly once. -/
theorem multishot_return_once (v1 v2 : Val) (f : Val → Val) :
    runY 500 (start (twoShotExpr 7 v1 v2 f)) =
      some (.value (.pair (f v1) (f v2))) := by
  rfl

/-- **Captured chains are immutable across shots.**  Two shots start from the same
    continuation stack, and the chain is never modified by either. -/
theorem multishot_chain_immutable (h : Handler) (hres : Res) (k : KFrame)
    (rest : List Frame) (v1 v2 : Val) :
    (shotConfig h hres k rest v1).stack = (shotConfig h hres k rest v2).stack ∧
      (shotConfig h hres k rest v1).stack = toStack k ++ .promptF h hres :: rest := by
  simp [shotConfig]

/-- **Multi-shot resumption.**  General two-shot sum with the return clause per leaf,
    the exact sum, the exact four-leaf nested tree, and immutability of the captured
    continuation chain across shots. -/
theorem multishot_equiv :
    (∀ (v1 v2 : Val) (f : Val → Val),
      runY 500 (start (twoShotExpr 7 v1 v2 f)) =
        some (.value (.pair (f v1) (f v2)))) ∧
    runY 500 (start twoShotSum) = some (.value (.nat 3)) ∧
    runY 2000 (start nestedMultiShot) = some (.value expectedTree) ∧
    (∀ (h : Handler) (hres : Res) (k : KFrame) (rest : List Frame) (v1 v2 : Val),
      (shotConfig h hres k rest v1).stack = (shotConfig h hres k rest v2).stack ∧
        (shotConfig h hres k rest v1).stack = toStack k ++ .promptF h hres :: rest) := by
  refine ⟨multishot_return_once, ?_, ?_, multishot_chain_immutable⟩
  · decide
  · decide

/-- Apply a normal value directly to a stack, always returning a configuration. -/
def applyStackVal (v : Val) : List Frame → Config
  | [] => finish (.value v)
  | .letF body res :: rest => ⟨.eval (body v) res, rest⟩
  | .promptF h hres :: rest => ⟨.eval (h.ret v) hres, rest⟩

theorem applyStack_eq_some (v : Val) (stack : List Frame) :
    applyStack v stack = some (applyStackVal v stack) := by
  cases stack with
  | nil => rfl
  | cons frame rest => cases frame <;> rfl

/-- What an abort unwinds to: frames are discarded without building any `KFrame`, and
    the first prompt catches it by continuing with `.aborted`. -/
def abortTarget : List Frame → Config
  | [] => finish .aborted
  | .letF _ _ :: rest => abortTarget rest
  | .promptF _ _ :: rest => applyStackVal .aborted rest

theorem abort_unwinds (stack : List Frame) :
    Runs stepY ⟨.abort, stack⟩ (abortTarget stack) := by
  induction stack with
  | nil =>
    exact .step (by simp [stepY, stepCommon, abortTarget, finish]) (.refl _)
  | cons frame rest ih =>
    cases frame with
    | letF body res =>
      have hs : stepY ⟨.abort, .letF body res :: rest⟩ = some ⟨.abort, rest⟩ := by
        simp [stepY, stepCommon]
      exact .step hs ih
    | promptF h hres =>
      have hs : stepY ⟨.abort, .promptF h hres :: rest⟩ =
          some (applyStackVal .aborted rest) := by
        simp [stepY, stepCommon, applyStack_eq_some]
      exact .step hs (.refl _)

/-- **Abort interacts cleanly with resumption.**  An abort unwinds without building
    continuation frames, is caught by the first installed handle (including an inner
    handler reinstalled by a captured `.prompt`), and in the concrete nested case the
    inner reinstalled handler catches it while the outer return clause still runs; with
    no inner handler it bubbles out to the enclosing handler. -/
theorem abort_interacts_cleanly :
    (∀ stack : List Frame, Runs stepY ⟨.abort, stack⟩ (abortTarget stack)) ∧
    (∀ (body : Val → Expr) (res : Res) (rest : List Frame),
      stepY ⟨.abort, .letF body res :: rest⟩ = some ⟨.abort, rest⟩) ∧
    (∀ (h : Handler) (hres : Res) (rest : List Frame),
      stepY ⟨.abort, .promptF h hres :: rest⟩ = some (applyStackVal .aborted rest)) ∧
    runY 500 (start abortInnerExpr) =
      some (.value (.pair (.nat 0) .aborted)) ∧
    runY 500 (start abortOuterExpr) = some (.value .aborted) := by
  refine ⟨abort_unwinds, ?_, ?_, ?_, ?_⟩
  · intro body res rest; simp [stepY, stepCommon]
  · intro h hres rest; simp [stepY, stepCommon, applyStack_eq_some]
  · decide
  · decide

/-! ## Mixed per-operation contracts on one prompt -/

theorem mixedHandler_contracts (p : Nat) (f : Val → Val) (ret : Val → Expr) (x : Val) :
    (mixedHandler p f ret).contract (.op .linear x) = .linear (f x) ∧
    (mixedHandler p f ret).clause (.op .linear x) = .resume (f x) ∧
    (mixedHandler p f ret).clause (.op .multishot x) =
      .letE (.resume x) (fun r1 =>
        .letE (.resume (vadd x (.nat 1))) (fun r2 => .val (.pair r1 r2))) ∧
    (mixedHandler p f ret).contract (.op .multishot x) = .normal ∧
    (mixedHandler p f ret).contract (.op .abortive .unit) = .abortive ∧
    (mixedHandler p f ret).clause (.op .abortive .unit) = .abort := by
  simp [mixedHandler]

/-- A linear operation with a direct tail-resume clause runs in place: the optimized
    mixed machine takes one step straight to `apply v` on the original stack (no yield,
    no `KFrame` allocation), and both uniform semantics reach the same configuration. -/
theorem mixed_linear_in_place (p : Nat) (arg : Val) (res : Res) (stack : List Frame)
    (pre : List Frame) (h : Handler) (hres : Res) (rest : List Frame) (v : Val)
    (hcap : capturePrefix p stack = some (pre, h, hres, rest))
    (hcontract : h.contract arg = .linear v)
    (hclause : h.clause arg = .resume v) :
    stepM ⟨.eval (.perform p arg) res, stack⟩ = some ⟨.apply v, stack⟩ ∧
    Runs stepD ⟨.eval (.perform p arg) res, stack⟩ ⟨.apply v, stack⟩ ∧
    Runs stepY ⟨.eval (.perform p arg) res, stack⟩ ⟨.apply v, stack⟩ := by
  obtain ⟨k, hck, hts, hsplit⟩ :=
    capturePrefix_spec_k p .done stack pre h hres rest hcap
  simp only [toStack, List.nil_append] at hts
  have hstepM : stepM ⟨.eval (.perform p arg) res, stack⟩ =
      some ⟨.apply v, stack⟩ := by
    simp only [stepM, stepCommon, hcap, hcontract]
  have hperformD : stepD ⟨.eval (.perform p arg) res, stack⟩ =
      some ⟨.eval (h.clause arg) (.some h hres k), rest⟩ := by
    have hdp : directPerform p arg stack =
        ⟨.eval (h.clause arg) (.some h hres k), rest⟩ := by
      simp only [directPerform, hck]
    simp only [stepD, stepCommon, hdp]
  have hperformY : stepY ⟨.eval (.perform p arg) res, stack⟩ =
      some ⟨.yield p .done arg, stack⟩ := by
    simp only [stepY, stepCommon]
  have hreachY : Runs stepY ⟨.yield p .done arg, stack⟩
      ⟨.eval (h.clause arg) (.some h hres k), rest⟩ := by
    have hreach := yield_reaches_direct p .done arg stack
    have hr : resolveYield p .done arg stack =
        ⟨.eval (h.clause arg) (.some h hres k), rest⟩ := by
      simp only [resolveYield, hck]
    rwa [hr] at hreach
  have hresumeD : stepD ⟨.eval (h.clause arg) (.some h hres k), rest⟩ =
      some ⟨.apply v, stack⟩ := by
    rw [hclause]
    simp only [stepD, stepCommon]
    rw [hts, hsplit]
  have hresumeY : stepY ⟨.eval (h.clause arg) (.some h hres k), rest⟩ =
      some ⟨.apply v, stack⟩ := by
    rw [hclause]
    simp only [stepY, stepCommon]
    rw [hts, hsplit]
  have hD : Runs stepD ⟨.eval (.perform p arg) res, stack⟩ ⟨.apply v, stack⟩ :=
    .step hperformD (.step hresumeD (.refl _))
  have hY : Runs stepY ⟨.eval (.perform p arg) res, stack⟩ ⟨.apply v, stack⟩ :=
    .step hperformY (hreachY.trans (.step hresumeY (.refl _)))
  exact ⟨hstepM, hD, hY⟩

/-- An abortive operation aborts past its matching prompt without building continuation
    frames; the optimized mixed machine jumps straight to abort mode with the outer
    continuation, and both uniform semantics reach the same abort configuration. -/
theorem mixed_abortive_no_frames (p : Nat) (arg : Val) (res : Res) (stack : List Frame)
    (pre : List Frame) (h : Handler) (hres : Res) (rest : List Frame)
    (hcap : capturePrefix p stack = some (pre, h, hres, rest))
    (hcontract : h.contract arg = .abortive)
    (hclause : h.clause arg = .abort) :
    stepM ⟨.eval (.perform p arg) res, stack⟩ = some ⟨.abort, rest⟩ ∧
    Runs stepD ⟨.eval (.perform p arg) res, stack⟩ ⟨.abort, rest⟩ ∧
    Runs stepY ⟨.eval (.perform p arg) res, stack⟩ ⟨.abort, rest⟩ := by
  obtain ⟨k, hck, hts, hsplit⟩ :=
    capturePrefix_spec_k p .done stack pre h hres rest hcap
  simp only [toStack, List.nil_append] at hts
  have hstepM : stepM ⟨.eval (.perform p arg) res, stack⟩ =
      some ⟨.abort, rest⟩ := by
    simp only [stepM, stepCommon, hcap, hcontract]
  have hperformD : stepD ⟨.eval (.perform p arg) res, stack⟩ =
      some ⟨.eval (h.clause arg) (.some h hres k), rest⟩ := by
    have hdp : directPerform p arg stack =
        ⟨.eval (h.clause arg) (.some h hres k), rest⟩ := by
      simp only [directPerform, hck]
    simp only [stepD, stepCommon, hdp]
  have hperformY : stepY ⟨.eval (.perform p arg) res, stack⟩ =
      some ⟨.yield p .done arg, stack⟩ := by
    simp only [stepY, stepCommon]
  have hreachY : Runs stepY ⟨.yield p .done arg, stack⟩
      ⟨.eval (h.clause arg) (.some h hres k), rest⟩ := by
    have hreach := yield_reaches_direct p .done arg stack
    have hr : resolveYield p .done arg stack =
        ⟨.eval (h.clause arg) (.some h hres k), rest⟩ := by
      simp only [resolveYield, hck]
    rwa [hr] at hreach
  have habortD : stepD ⟨.eval (h.clause arg) (.some h hres k), rest⟩ =
      some ⟨.abort, rest⟩ := by
    rw [hclause]
    simp only [stepD, stepCommon]
  have habortY : stepY ⟨.eval (h.clause arg) (.some h hres k), rest⟩ =
      some ⟨.abort, rest⟩ := by
    rw [hclause]
    simp only [stepY, stepCommon]
  have hD : Runs stepD ⟨.eval (.perform p arg) res, stack⟩ ⟨.abort, rest⟩ :=
    .step hperformD (.step habortD (.refl _))
  have hY : Runs stepY ⟨.eval (.perform p arg) res, stack⟩ ⟨.abort, rest⟩ :=
    .step hperformY (hreachY.trans (.step habortY (.refl _)))
  exact ⟨hstepM, hD, hY⟩

/-- **Mixed per-operation contracts on one prompt.**  A single `mixedHandler` prompt
    dispatches `linear`, `multishot` and `abortive` operations by op-id.  Linear runs
    directly in place with zero yield/frame allocation, multishot bubbles and resumes
    twice, and the abortive operation aborts without building frames; the optimized
    mixed machine and the uniform direct and yield-bubbling semantics all agree. -/
theorem mixed_ops_equiv :
    (∀ (p : Nat) (f : Val → Val) (ret : Val → Expr) (x : Val),
      (mixedHandler p f ret).contract (.op .linear x) = .linear (f x) ∧
      (mixedHandler p f ret).clause (.op .linear x) = .resume (f x) ∧
      (mixedHandler p f ret).clause (.op .multishot x) =
        .letE (.resume x) (fun r1 =>
          .letE (.resume (vadd x (.nat 1))) (fun r2 => .val (.pair r1 r2))) ∧
      (mixedHandler p f ret).contract (.op .multishot x) = .normal ∧
      (mixedHandler p f ret).contract (.op .abortive .unit) = .abortive ∧
      (mixedHandler p f ret).clause (.op .abortive .unit) = .abort) ∧
    (∀ (p : Nat) (arg : Val) (res : Res) (stack : List Frame)
        (pre : List Frame) (h : Handler) (hres : Res) (rest : List Frame) (v : Val),
      capturePrefix p stack = some (pre, h, hres, rest) →
      h.contract arg = .linear v → h.clause arg = .resume v →
      stepM ⟨.eval (.perform p arg) res, stack⟩ = some ⟨.apply v, stack⟩ ∧
      Runs stepD ⟨.eval (.perform p arg) res, stack⟩ ⟨.apply v, stack⟩ ∧
      Runs stepY ⟨.eval (.perform p arg) res, stack⟩ ⟨.apply v, stack⟩) ∧
    (∀ (p : Nat) (arg : Val) (res : Res) (stack : List Frame)
        (pre : List Frame) (h : Handler) (hres : Res) (rest : List Frame),
      capturePrefix p stack = some (pre, h, hres, rest) →
      h.contract arg = .abortive → h.clause arg = .abort →
      stepM ⟨.eval (.perform p arg) res, stack⟩ = some ⟨.abort, rest⟩ ∧
      Runs stepD ⟨.eval (.perform p arg) res, stack⟩ ⟨.abort, rest⟩ ∧
      Runs stepY ⟨.eval (.perform p arg) res, stack⟩ ⟨.abort, rest⟩) ∧
    runM 2000 (start mixedProgram) = some mixedExpected ∧
    runD 2000 (start mixedProgram) = some mixedExpected ∧
    runY 2000 (start mixedProgram) = some mixedExpected ∧
    runM 500 (start mixedAbortProgram) = some .aborted ∧
    runD 500 (start mixedAbortProgram) = some .aborted ∧
    runY 500 (start mixedAbortProgram) = some .aborted := by
  refine ⟨mixedHandler_contracts, mixed_linear_in_place, mixed_abortive_no_frames,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide

end Fixed.Continuation
