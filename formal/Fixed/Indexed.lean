import Fixed.Checker

/- Types indexed by values: sections 3 to 5 of docs/decisions/P10-indexed-types.md, on the core.
   A size is a term with names, and two sizes are equal where that is proved from the premises.
   For any sizes that meet the premises a program becomes a term of `Core.lean` (`inst_typing`),
   where a size is a number and type equality is `=`. So nothing after the typer sees a name.
   Not modeled: recursion, `_`, invariants of data types, refinements, capabilities with an index
   (section 9), and the wrap-around of machine integers: a size is a natural number. -/
namespace Fixed.Indexed

/-- Index terms. A name is one of the function's own index names. -/
inductive Ix where
  | name (n : Nat)
  | lit (k : Nat)
  | add (s t : Ix)
  | mul (s t : Ix)
  deriving DecidableEq, Repr

/-- The size that each name stands for in one call. -/
abbrev Sizes := Nat → Nat

def Ix.eval (ξ : Sizes) : Ix → Nat
  | .name n => ξ n
  | .lit k => k
  | .add s t => s.eval ξ + t.eval ξ
  | .mul s t => s.eval ξ * t.eval ξ

/-- A premise of a place in the code, or a goal there. -/
inductive Fact where
  | eq (s t : Ix)
  | ne (s t : Ix)
  | lt (s t : Ix)
  deriving DecidableEq, Repr

def Fact.Holds (ξ : Sizes) : Fact → Prop
  | .eq s t => s.eval ξ = t.eval ξ
  | .ne s t => s.eval ξ ≠ t.eval ξ
  | .lt s t => s.eval ξ < t.eval ξ

def Meets (ξ : Sizes) (Φ : List Fact) : Prop := ∀ p ∈ Φ, p.Holds ξ

/-- What the status `proved` means: true for all sizes that meet the premises. -/
def Proved (Φ : List Fact) (g : Fact) : Prop := ∀ ξ, Meets ξ Φ → g.Holds ξ

theorem Meets.cons (h : Meets ξ Φ) (hp : p.Holds ξ) : Meets ξ (p :: Φ) := by
  intro q hq
  cases hq with
  | head => exact hp
  | tail _ hq => exact h q hq

inductive Ty where
  | unit | bool | empty
  | arr : Ty → Ty → Ty
  | fin : Ix → Ty
  | vec : Ix → Ty
  deriving DecidableEq, Repr

def Ty.inst (ξ : Sizes) : Ty → Fixed.Ty
  | .unit => .unit
  | .bool => .bool
  | .empty => .empty
  | .arr a b => .arr (a.inst ξ) (b.inst ξ)
  | .fin s => .fin (s.eval ξ)
  | .vec s => .vec (s.eval ξ)

/-- P10 section 5: types are compared part by part, and two index terms are an equation. -/
inductive Same (Φ : List Fact) : Ty → Ty → Prop where
  | unit : Same Φ .unit .unit
  | bool : Same Φ .bool .bool
  | empty : Same Φ .empty .empty
  | arr : Same Φ a a' → Same Φ b b' → Same Φ (.arr a b) (.arr a' b')
  | fin : Proved Φ (.eq s t) → Same Φ (.fin s) (.fin t)
  | vec : Proved Φ (.eq s t) → Same Φ (.vec s) (.vec t)

theorem same_inst (h : Same Φ a b) (hξ : Meets ξ Φ) : a.inst ξ = b.inst ξ := by
  induction h with
  | unit | bool | empty => rfl
  | arr _ _ iha ihb => simp [Ty.inst, iha, ihb]
  | fin h => exact congrArg Fixed.Ty.fin (h ξ hξ)
  | vec h => exact congrArg Fixed.Ty.vec (h ξ hξ)

/-- What a call puts for the index names of the function it calls. -/
abbrev Solution := Nat → Ix

def Ix.sub (θ : Solution) : Ix → Ix
  | .name n => θ n
  | .lit k => .lit k
  | .add s t => .add (s.sub θ) (t.sub θ)
  | .mul s t => .mul (s.sub θ) (t.sub θ)

def Fact.sub (θ : Solution) : Fact → Fact
  | .eq s t => .eq (s.sub θ) (t.sub θ)
  | .ne s t => .ne (s.sub θ) (t.sub θ)
  | .lt s t => .lt (s.sub θ) (t.sub θ)

def Ty.sub (θ : Solution) : Ty → Ty
  | .unit => .unit
  | .bool => .bool
  | .empty => .empty
  | .arr a b => .arr (a.sub θ) (b.sub θ)
  | .fin s => .fin (s.sub θ)
  | .vec s => .vec (s.sub θ)

def Solution.eval (θ : Solution) (ξ : Sizes) : Sizes := fun n => (θ n).eval ξ

theorem Ix.eval_sub (s : Ix) : (s.sub θ).eval ξ = s.eval (θ.eval ξ) := by
  induction s <;> simp_all [Ix.sub, Ix.eval, Solution.eval]

theorem Fact.holds_sub (p : Fact) : (p.sub θ).Holds ξ ↔ p.Holds (θ.eval ξ) := by
  cases p <;> simp [Fact.sub, Fact.Holds, Ix.eval_sub]

theorem Ty.inst_sub (a : Ty) : (a.sub θ).inst ξ = a.inst (θ.eval ξ) := by
  induction a <;> simp_all [Ty.sub, Ty.inst, Ix.eval_sub]

inductive Term where
  | var : Nat → Term
  | unit : Term
  | bool : Bool → Term
  | lam : Ty → Term → Term
  | app : Term → Term → Term
  | ite : Term → Term → Term → Term
  | idx : Ix → Nat → Term
  | vec : List Bool → Term
  | read : Term → Term → Term
  | sameSize : Term → Term → Term → Term → Term
  | absurd : Ty → Term → Term
  /-- A function above this one in the program (0 is the nearest), at a solution. -/
  | call : Nat → Solution → Term

/-- A top-level function: its premises and type may use its index names. -/
structure Fn where
  premises : List Fact
  type : Ty
  body : Term

abbrev Ctx := Nat → Option Ty

def extend (Γ : Ctx) (a : Ty) : Ctx
  | 0 => some a
  | n + 1 => Γ n

def closed : Ctx := fun _ => none

inductive HasType (fs : List Fn) : List Fact → Ctx → Term → Ty → Prop where
  | var : Γ n = some a → HasType fs Φ Γ (.var n) a
  | unit : HasType fs Φ Γ .unit .unit
  | bool : HasType fs Φ Γ (.bool b) .bool
  | lam : HasType fs Φ (extend Γ a) e b → HasType fs Φ Γ (.lam a e) (.arr a b)
  | app : HasType fs Φ Γ f (.arr a b) → HasType fs Φ Γ x a → HasType fs Φ Γ (.app f x) b
  | ite : HasType fs Φ Γ c .bool → HasType fs Φ Γ t a → HasType fs Φ Γ f a →
      HasType fs Φ Γ (.ite c t f) a
  | idx : Proved Φ (.lt (.lit k) s) → HasType fs Φ Γ (.idx s k) (.fin s)
  | vec : HasType fs Φ Γ (.vec cs) (.vec (.lit cs.length))
  | read : HasType fs Φ Γ v (.vec s) → HasType fs Φ Γ i (.fin s) → HasType fs Φ Γ (.read v i) .bool
  /-- A test of two sizes is a premise in its branches. -/
  | sameSize : HasType fs Φ Γ x (.vec s) → HasType fs Φ Γ y (.vec u) →
      HasType fs (.eq s u :: Φ) Γ t a → HasType fs (.ne s u :: Φ) Γ f a →
      HasType fs Φ Γ (.sameSize x y t f) a
  | absurd : HasType fs Φ Γ e .empty → HasType fs Φ Γ (.absurd a e) a
  /-- A call proves the premises of the function. `uncallable` shows what they protect. -/
  | call : nth fs g = some f → (∀ p ∈ f.premises, Proved Φ (p.sub θ)) →
      HasType fs Φ Γ (.call g θ) (f.type.sub θ)
  | conv : HasType fs Φ Γ e a → Same Φ a b → HasType fs Φ Γ e b

/-- A body sees the functions above it, its own premises and no variable. -/
def Accepted : List Fn → Prop
  | [] => True
  | f :: fs => HasType fs f.premises closed f.body f.type ∧ Accepted fs

/-! ## From sizes with names to numbers -/

/-- The core term of each function at given sizes. -/
abbrev Code := Nat → Sizes → Fixed.Term

def Term.inst (code : Code) (ξ : Sizes) : Term → Fixed.Term
  | .var n => .var n
  | .unit => .unit
  | .bool b => .bool b
  | .lam a e => .lam (a.inst ξ) (e.inst code ξ)
  | .app f x => .app (f.inst code ξ) (x.inst code ξ)
  | .ite c t f => .ite (c.inst code ξ) (t.inst code ξ) (f.inst code ξ)
  | .idx s k => .idx (s.eval ξ) k
  | .vec cs => .vec cs
  | .read v i => .read (v.inst code ξ) (i.inst code ξ)
  | .sameSize x y t f =>
    .sameSize (x.inst code ξ) (y.inst code ξ) (t.inst code ξ) (f.inst code ξ)
  | .absurd a e => .absurd (a.inst ξ) (e.inst code ξ)
  | .call g θ => code g (θ.eval ξ)

def link : List Fn → Code
  | [], _, _ => .unit
  | f :: fs, 0, ξ => f.body.inst (link fs) ξ
  | _ :: fs, g + 1, ξ => link fs g ξ

def Ctx.inst (ξ : Sizes) (Γ : Ctx) : Fixed.Ctx := fun n => (Γ n).map (Ty.inst ξ)

theorem inst_extend : Ctx.inst ξ (extend Γ a) = Fixed.extend (Ctx.inst ξ Γ) (a.inst ξ) := by
  funext n
  cases n <;> rfl

/-- Each function has its type at all sizes that meet its premises, and at no others. -/
def Linked (fs : List Fn) (code : Code) : Prop :=
  ∀ g f, nth fs g = some f → ∀ ξ, Meets ξ f.premises →
    Fixed.HasType Fixed.closed (code g ξ) (f.type.inst ξ)

theorem inst_typing (h : HasType fs Φ Γ e a) (hc : Linked fs code) :
    ∀ ξ, Meets ξ Φ → Fixed.HasType (Ctx.inst ξ Γ) (e.inst code ξ) (a.inst ξ) := by
  induction h with
  | var h => exact fun ξ _ => .var (by simp [Ctx.inst, h])
  | unit => exact fun _ _ => .unit
  | bool => exact fun _ _ => .bool
  | lam _ ih => exact fun ξ hξ => .lam (inst_extend ▸ ih ξ hξ)
  | app _ _ ihf ihx => exact fun ξ hξ => .app (ihf ξ hξ) (ihx ξ hξ)
  | ite _ _ _ ihc iht ihf => exact fun ξ hξ => .ite (ihc ξ hξ) (iht ξ hξ) (ihf ξ hξ)
  | idx h => exact fun ξ hξ => .idx (h ξ hξ)
  | vec => exact fun _ _ => .vec
  | read _ _ ihv ihi => exact fun ξ hξ => .read (ihv ξ hξ) (ihi ξ hξ)
  | sameSize _ _ _ _ ihx ihy iht ihf =>
    exact fun ξ hξ => .sameSize (ihx ξ hξ) (ihy ξ hξ)
      (fun e => iht ξ (hξ.cons e)) (fun e => ihf ξ (hξ.cons e))
  | absurd _ ih => exact fun ξ hξ => .absurd (ih ξ hξ)
  | call hg hp =>
    intro ξ hξ
    rw [Ty.inst_sub]
    exact weaken_closed (hc _ _ hg _ fun p hm => (Fact.holds_sub p).mp (hp p hm ξ hξ))
  | conv _ hs ih => exact fun ξ hξ => same_inst hs hξ ▸ ih ξ hξ

theorem closed_inst : Ctx.inst ξ closed = Fixed.closed := rfl

theorem link_typing (h : Accepted fs) : Linked fs (link fs) := by
  induction fs with
  | nil => intro g f hg; cases hg
  | cons f fs ih =>
    intro g f' hg ξ hξ
    cases g with
    | zero =>
      cases hg
      exact inst_typing h.1 (ih h.2) ξ hξ
    | succ g => exact ih h.2 g f' hg ξ hξ

/-- An accepted program is never stuck, so no read without a check is out of bounds. -/
theorem soundness (hfs : Accepted fs) (h : HasType fs [] closed e a)
    (s : Steps (e.inst (link fs) ξ) e') : Value e' ∨ ∃ e'', Step e' e'' :=
  Fixed.soundness (inst_typing h (link_typing hfs) ξ (by intro p hp; cases hp)) s

/-! ## Erasure: one code for all sizes -/

/-- Removes what a type annotation says. `Step` copies annotations and never reads them. -/
def strip : Fixed.Term → Fixed.Term
  | .var n => .var n
  | .unit => .unit
  | .bool b => .bool b
  | .lam _ e => .lam .unit (strip e)
  | .app f x => .app (strip f) (strip x)
  | .ite c t f => .ite (strip c) (strip t) (strip f)
  | .idx _ k => .idx 0 k
  | .vec cs => .vec cs
  | .read v i => .read (strip v) (strip i)
  | .sameSize x y t f => .sameSize (strip x) (strip y) (strip t) (strip f)
  | .absurd _ e => .absurd .unit (strip e)

theorem inst_strip (hc : ∀ g ξ ζ, strip (code g ξ) = strip (code g ζ)) (e : Term) :
    strip (e.inst code ξ) = strip (e.inst code ζ) := by
  induction e <;> simp_all [Term.inst, strip]
  exact hc ..

/-- Two instances of a function differ in annotations only: no copy per size is needed. -/
theorem link_strip (fs : List Fn) : ∀ g ξ ζ, strip (link fs g ξ) = strip (link fs g ζ) := by
  induction fs with
  | nil => intro g ξ ζ; rfl
  | cons f fs ih =>
    intro g ξ ζ
    cases g with
    | zero => exact inst_strip ih f.body
    | succ g => exact ih g ξ ζ

/-! ## A checker for any prover -/

/-- What the typer needs of a prover: that it never proves what is false. `false` means refuted
    or open. This is an assumption about the compiler's prover, not a result about it. -/
structure Prover where
  prove : List Fact → Fact → Bool
  sound : prove Φ g = true → Proved Φ g

def same (P : Prover) (Φ : List Fact) : Ty → Ty → Bool
  | .unit, .unit | .bool, .bool | .empty, .empty => true
  | .arr a b, .arr a' b' => same P Φ a a' && same P Φ b b'
  | .fin s, .fin t | .vec s, .vec t => P.prove Φ (.eq s t)
  | _, _ => false

theorem same_sound (h : same P Φ a b = true) : Same Φ a b := by
  induction a generalizing b with
  | unit | bool | empty => cases b <;> first | constructor | simp [same] at h
  | arr a b iha ihb =>
    cases b <;> simp only [same, Bool.and_eq_true, Bool.false_eq_true] at h
    exact .arr (iha h.1) (ihb h.2)
  | fin s => cases b <;> simp only [same, Bool.false_eq_true] at h; exact .fin (P.sound h)
  | vec s => cases b <;> simp only [same, Bool.false_eq_true] at h; exact .vec (P.sound h)

def infer (P : Prover) (fs : List Fn) (Φ : List Fact) (Γ : Ctx) : Term → Option Ty
  | .var n => Γ n
  | .unit => some .unit
  | .bool _ => some .bool
  | .lam a e => (infer P fs Φ (extend Γ a) e).map (Ty.arr a)
  | .app f x => match infer P fs Φ Γ f, infer P fs Φ Γ x with
    | some (.arr a b), some a' => if same P Φ a' a then some b else none
    | _, _ => none
  | .ite c t f => match infer P fs Φ Γ c, infer P fs Φ Γ t, infer P fs Φ Γ f with
    | some .bool, some a, some b => if same P Φ b a then some a else none
    | _, _, _ => none
  | .idx s k => if P.prove Φ (.lt (.lit k) s) then some (.fin s) else none
  | .vec cs => some (.vec (.lit cs.length))
  | .read v i => match infer P fs Φ Γ v, infer P fs Φ Γ i with
    | some (.vec s), some (.fin t) => if P.prove Φ (.eq t s) then some .bool else none
    | _, _ => none
  | .sameSize x y t f => match infer P fs Φ Γ x, infer P fs Φ Γ y with
    | some (.vec s), some (.vec u) =>
      match infer P fs (.eq s u :: Φ) Γ t, infer P fs (.ne s u :: Φ) Γ f with
      | some a, some b => if same P (.ne s u :: Φ) b a then some a else none
      | _, _ => none
    | _, _ => none
  | .absurd a e => match infer P fs Φ Γ e with
    | some .empty => some a
    | _ => none
  | .call g θ => match nth fs g with
    | some f => if f.premises.all (fun p => P.prove Φ (p.sub θ)) then some (f.type.sub θ) else none
    | none => none

/-- One direction only, unlike `Fixed.infer_iff`: a prover may leave a true equation open. -/
theorem infer_sound (h : infer P fs Φ Γ e = some a) : HasType fs Φ Γ e a := by
  induction e generalizing Φ Γ a with
  | var n => exact .var h
  | unit => cases h; exact .unit
  | bool b => cases h; exact .bool
  | vec cs => cases h; exact .vec
  | lam t e ih =>
    simp only [infer, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, rfl⟩ := h
    exact .lam (ih hb)
  | idx s k =>
    simp only [infer] at h
    split at h
    next hp => cases h; exact .idx (P.sound hp)
    next => contradiction
  | app f x ihf ihx =>
    simp only [infer] at h
    split at h
    next hf hx =>
      split at h
      next hs => cases h; exact .app (ihf hf) (.conv (ihx hx) (same_sound hs))
      next => contradiction
    next => contradiction
  | ite c t f ihc iht ihf =>
    simp only [infer] at h
    split at h
    next hc ht hf =>
      split at h
      next hs => cases h; exact .ite (ihc hc) (iht ht) (.conv (ihf hf) (same_sound hs))
      next => contradiction
    next => contradiction
  | read v i ihv ihi =>
    simp only [infer] at h
    split at h
    next hv hi =>
      split at h
      next hs => cases h; exact .read (ihv hv) (.conv (ihi hi) (.fin (P.sound hs)))
      next => contradiction
    next => contradiction
  | sameSize x y t f ihx ihy iht ihf =>
    simp only [infer] at h
    split at h
    next hx hy =>
      split at h
      next ht hf =>
        split at h
        next hs =>
          cases h
          exact .sameSize (ihx hx) (ihy hy) (iht ht) (.conv (ihf hf) (same_sound hs))
        next => contradiction
      next => contradiction
    next => contradiction
  | absurd t e ih =>
    simp only [infer] at h
    split at h
    next he => cases h; exact .absurd (ih he)
    next => contradiction
  | call g θ =>
    simp only [infer] at h
    split at h
    next f hg =>
      split at h
      next hp =>
        cases h
        exact .call hg fun p hm => P.sound (List.all_eq_true.mp hp p hm)
      next => contradiction
    next => contradiction

def accepts (P : Prover) : List Fn → Bool
  | [] => true
  | f :: fs => (match infer P fs f.premises closed f.body with
    | some a => same P f.premises a f.type
    | none => false) && accepts P fs

theorem accepts_sound (h : accepts P fs = true) : Accepted fs := by
  induction fs with
  | nil => trivial
  | cons f fs ih =>
    simp only [accepts, Bool.and_eq_true] at h
    refine ⟨?_, ih h.2⟩
    have hb := h.1
    split at hb
    next hi => exact .conv (infer_sound hi) (same_sound hb)
    next => contradiction

/-- What the checker accepts runs safely, with any prover that is sound. -/
theorem accepted_safe (hfs : accepts P fs = true) (h : infer P fs [] closed e = some a)
    (s : Steps (e.inst (link fs) ξ) e') : Value e' ∨ ∃ e'', Step e' e'' :=
  soundness (accepts_sound hfs) (infer_sound h) s

end Fixed.Indexed
