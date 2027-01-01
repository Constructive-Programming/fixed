/- A handler built with no saved continuation (`backend/LocalClauses.scala`,
   `spec/compilation_model.md` Rule CM5.5), over the machine of `Continuation.lean`.

   `Code` is the subject of a `handle` as the pass finds it: each operation is followed by the
   rest of the subject, as a function of the value resumed with, and nothing follows a call of
   a function that performs one. `Clause` is a clause that resumes any number of times, also
   never, and goes on with each answer, or fails for the handlers around the `handle`.
   `direct` is what the pass builds: no `handle`, no operation, and a call of the rest for each
   `resume`.

   `local_clause_equiv` says that the program does the same with either, on every stack. The
   loops of a program are here as the rounds they make: a run that has no end is not covered. -/
import Fixed.Continuation
import Fixed.Handlers

namespace Fixed.LocalClause
open Fixed.Continuation

inductive Code where
  /-- The subject returns `v`. -/
  | ret (v : Val)
  /-- The subject fails with an effect that the `handle` catches, whose clause gives `aborted`. -/
  | fail
  | op (arg : Val) (rest : Val → Code)

inductive Clause where
  | answer (v : Val)
  /-- The clause fails: the `handle` is left already, and does not catch this. -/
  | fail
  | resume (v : Val) (next : Val → Clause)

/-- The subject in the language of the machine. -/
def Code.subject (p : Nat) : Code → Expr
  | .ret v => .val v
  | .fail => .abort
  | .op arg rest => .letE (.perform p arg) fun v => (rest v).subject p

def Clause.code : Clause → Expr
  | .answer v => .val v
  | .fail => .abort
  | .resume v next => .letE (.resume v) fun a => (next a).code

/-- A handler with clause `c` and return clause `r`. -/
def handler (p : Nat) (c : Val → Clause) (r : Val → Val) : Handler :=
  plainHandler p (fun a => (c a).code) fun v => .val (r v)

/-- The clause with a call of `rest` for each `resume`. -/
def Clause.direct (rest : Val → Expr) : Clause → Expr
  | .answer v => .val v
  | .fail => .abort
  | .resume v next => .letE (rest v) fun a => (next a).direct rest

/-- The copy of the subject that returns the answer of the `handle`. -/
def Code.direct (c : Val → Clause) (r : Val → Val) : Code → Expr
  | .ret v => .val (r v)
  | .fail => .val .aborted
  | .op arg rest => (c arg).direct fun v => (rest v).direct c r

/-- The answer of a clause, or none if it fails, where `rest` gives that of each `resume`. -/
def Clause.result (rest : Val → Option Val) : Clause → Option Val
  | .answer v => some v
  | .fail => none
  | .resume v next => (rest v).bind fun a => (next a).result rest

def Code.result (c : Val → Clause) (r : Val → Val) : Code → Option Val
  | .ret v => some (r v)
  | .fail => some .aborted
  | .op arg rest => (c arg).result fun v => (rest v).result c r

/-- `c` comes to where `stack` is given the answer, or the failure. -/
def Lands (c : Config) (stack : List Frame) : Option Val → Prop
  | some v => ∃ d, Runs stepY c d ∧ stepY d = applyStack v stack
  | none => Runs stepY c ⟨.abort, stack⟩

theorem Lands.after {c d : Config} {stack : List Frame} {a : Option Val}
    (h : Runs stepY c d) (l : Lands d stack a) : Lands c stack a := by
  cases a with
  | none => exact h.trans l
  | some v => obtain ⟨e, he, hs⟩ := l; exact ⟨e, h.trans he, hs⟩

/-- Code goes on with an answer that its first part lands with, or fails as that does. -/
theorem Lands.bind {c : Config} {body : Val → Expr} {res : Res} {stack : List Frame}
    {a : Option Val} {k : Val → Option Val}
    (l : Lands c (.letF body res :: stack) a)
    (next : ∀ v, Lands ⟨.eval (body v) res, stack⟩ stack (k v)) :
    Lands c stack (a.bind k) := by
  cases a with
  | none => exact l.trans (.of_step rfl)
  | some v =>
    obtain ⟨d, hd, hs⟩ := l
    exact Lands.after (hd.trans (.of_step hs)) (next v)

/-- The clause as it is built: what a call of the rest does is what `resume` does. -/
theorem clause_direct (rest : Val → Expr) (ans : Val → Option Val)
    (hr : ∀ v res stack, Lands ⟨.eval (rest v) res, stack⟩ stack (ans v)) :
    ∀ (q : Clause) (res : Res) (stack : List Frame),
      Lands ⟨.eval (q.direct rest) res, stack⟩ stack (q.result ans) := by
  intro q
  induction q with
  | answer v => exact fun res stack => ⟨_, .refl _, rfl⟩
  | fail => exact fun res stack => .of_step rfl
  | resume v next ih =>
    intro res stack
    exact Lands.after (.of_step rfl) (Lands.bind (hr v res _) fun a => ih a res stack)

/-- The clause as the machine runs it, with the rest of the subject saved under the handler. -/
theorem clause_saved (h : Handler) (hres inner : Res) (rest : Val → Expr) (ans : Val → Option Val)
    (hr : ∀ v stack, Lands ⟨.eval (rest v) inner, .promptF h hres :: stack⟩ stack (ans v)) :
    ∀ (q : Clause) (stack : List Frame),
      Lands ⟨.eval q.code (.some h hres (.frame rest inner .done)), stack⟩ stack (q.result ans) := by
  intro q
  induction q with
  | answer v => exact fun stack => ⟨_, .refl _, rfl⟩
  | fail => exact fun stack => .of_step rfl
  | resume v next ih =>
    intro stack
    refine Lands.after (.step rfl (.step rfl (.of_step rfl))) (Lands.bind (hr v _) fun a => ih a stack)

theorem subject_lands (p : Nat) (c : Val → Clause) (r : Val → Val) :
    ∀ (s : Code) (inner res : Res) (stack : List Frame),
      Lands ⟨.eval (s.subject p) inner, .promptF (handler p c r) res :: stack⟩ stack
        (s.result c r) := by
  intro s
  induction s with
  | ret v => exact fun inner res stack => ⟨_, .of_step rfl, rfl⟩
  | fail => exact fun inner res stack => ⟨_, .of_step rfl, rfl⟩
  | op arg rest ih =>
    intro inner res stack
    refine Lands.after (d := ⟨.eval (c arg).code (.some (handler p c r) res
      (.frame (fun v => (rest v).subject p) inner .done)), stack⟩) ?_
      (clause_saved _ _ _ _ _ (fun v stack => ih v inner res stack) (c arg) stack)
    refine .step rfl (.step rfl (.step rfl (.of_step ?_)))
    simp [stepY, stepCommon, handler, plainHandler]

theorem direct_lands (c : Val → Clause) (r : Val → Val) :
    ∀ (s : Code) (res : Res) (stack : List Frame),
      Lands ⟨.eval (s.direct c r) res, stack⟩ stack (s.result c r) := by
  intro s
  induction s with
  | ret v => exact fun res stack => ⟨_, .refl _, rfl⟩
  | fail => exact fun res stack => ⟨_, .refl _, rfl⟩
  | op arg rest ih => exact fun res stack => clause_direct _ _ (fun v res stack => ih v res stack) (c arg) res stack

/-- The machine that gives `stack` the answer, or the failure. -/
def given (stack : List Frame) : Option Val → Config
  | some v => ⟨.apply v, stack⟩
  | none => ⟨.abort, stack⟩

/-- Where a run lands decides what it does. -/
theorem Lands.finish {c : Config} {stack : List Frame} {a : Option Val} (l : Lands c stack a)
    (o : Outcome) :
    Runs stepY c (Continuation.finish o) ↔ Runs stepY (given stack a) (Continuation.finish o) := by
  have onward : ∀ {x y : Config}, Runs stepY x y → y.mode ≠ .done o →
      (Runs stepY x (Continuation.finish o) ↔ Runs stepY y (Continuation.finish o)) := by
    intro x y hxy hy
    refine ⟨fun h => ?_, hxy.trans⟩
    rcases Runs.suffix_or hxy h with h' | h'
    · exact h'
    · exact absurd (congrArg Config.mode (runsY_from_finish h')) hy
  cases a with
  | none => exact onward l (by simp [given])
  | some v =>
    obtain ⟨d, hd, hs⟩ := l
    obtain ⟨e, he⟩ : ∃ e, applyStack v stack = some e := by
      cases stack with
      | nil => exact ⟨_, rfl⟩
      | cons f _ => cases f <;> exact ⟨_, rfl⟩
    have hd' : d.mode ≠ .done o := by
      intro hm
      have : stepY d = none := by simp [stepY, stepCommon, hm]
      simp [this, he] at hs
    have next : ∀ x : Config, stepY x = some e → x.mode ≠ .done o →
        (Runs stepY x (Continuation.finish o) ↔ Runs stepY e (Continuation.finish o)) := by
      intro x hx hne
      refine ⟨fun h => ?_, .step hx⟩
      cases h with
      | refl => exact absurd rfl hne
      | step hs' hr => rw [hx] at hs'; cases hs'; exact hr
    exact (onward hd hd').trans ((next d (hs.trans he) hd').trans (next ⟨.apply v, stack⟩ he (by simp)).symm)

/-- **No saved continuation.** A `handle` whose clause resumes any number of times, between
    failures of the subject and of the clause, does what its copy without a handler does. -/
theorem local_clause_equiv (p : Nat) (c : Val → Clause) (r : Val → Val) (s : Code) (res : Res)
    (stack : List Frame) (o : Outcome) :
    Runs stepY ⟨.eval (.handle (handler p c r) (s.subject p)) res, stack⟩ (finish o) ↔
      Runs stepY ⟨.eval (s.direct c r) res, stack⟩ (finish o) := by
  have saved : Lands ⟨.eval (.handle (handler p c r) (s.subject p)) res, stack⟩ stack (s.result c r) :=
    Lands.after (.of_step rfl) (subject_lands p c r s res res stack)
  exact (saved.finish o).trans ((direct_lands c r s res stack).finish o).symm

/-! ## Clauses that resume never, once and twice -/

/-- One choice and a sum: the first answer fails, and the second is still asked for. -/
def choose : Code :=
  .op .unit fun v => if v = .bool true then .fail else .ret (.nat 5)

def never : Val → Clause := fun _ => .answer (.nat 1)
def once : Val → Clause := fun _ => .resume (.bool false) fun a => .answer (vadd a (.nat 1))
def twice : Val → Clause := fun _ =>
  .resume (.bool true) fun a => .resume (.bool false) fun b => .answer (vpair a b)
/-- A clause that fails after its first `resume`, as a sum that is too large does. -/
def broken : Val → Clause := fun _ => .resume (.bool false) fun _ => .fail

theorem resumptions :
    choose.result never id = some (.nat 1) ∧ choose.result once id = some (.nat 6) ∧
      choose.result twice id = some (.pair .aborted (.nat 5)) ∧ choose.result broken id = none := by
  decide

/-! ## The handlers that the copy finds -/

/-- A lookup of another effect finds the same with and without the handler in the register, so the
    copy, which installs none, finds the handlers that the subject found. -/
theorem uninstalled (h : Handlers.Handler) (now : Handlers.Reg) (e : Nat) (hb : h.border = false)
    (he : h.effect ≠ e) :
    (Handlers.installed h now).find? (·.effect == e) = now.find? (·.effect == e) := by
  have hne : (h.effect == e) = false := beq_eq_false_iff_ne.mpr he
  simp only [Handlers.installed, hb, Bool.false_eq_true, ite_false, List.find?, hne]

/-- Not so at a border, whose register starts anew: the pass leaves it. -/
theorem uninstalled_needs_no_border :
    ∃ (h : Handlers.Handler) (now : Handlers.Reg) (e : Nat), h.effect ≠ e ∧
      (Handlers.installed h now).find? (·.effect == e) ≠ now.find? (·.effect == e) :=
  ⟨⟨0, 0, true⟩, [⟨1, 1, false⟩], 1, by decide, by decide⟩

end Fixed.LocalClause
