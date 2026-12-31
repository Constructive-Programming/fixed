import Fixed.Memory.Runtime.Framed

/- The parameters that Rule PR8.2.c may lend (spec/memory_management.md): `spare` of `Consume.scala`, those that a
   function only reads. That is a result of demand inference (`Demands.scala`), so this file proves the inference right:
   whatever a run does with a parameter, through other names of it, parts read out of it and calls it is given to, its
   inferred need allows (`hits_need`). For a spare parameter (`spare_reads`): no run stores it, returns it or gives it
   to anything that keeps it, and none asks for a part of it to be written in place.

   The code is Core before reference counting, cut down to what the inference looks at:

   - `use`: every right-hand side whose operands are not followed: a primitive, a call of the runtime, through a closure
     or a table, a constructor, a fill. Each operand comes with what is done to it, as `Demands.right` has it; the cell that a
     constructor reuses (`Demands.reuse`) is an operand used exclusively;
   - `call`: a direct call or the subject of a `handle`;
   - `branch`: an `if`; a `match` is several. -/
namespace Fixed.Memory.Runtime.Spare

/-! ## Demands -/

inductive Demand where
  | zero | read | own | excl
  deriving DecidableEq, Repr

namespace Demand

def rank : Demand → Nat
  | zero => 0 | read => 1 | own => 2 | excl => 3

instance : LE Demand := ⟨fun a b => a.rank ≤ b.rank⟩
instance (a b : Demand) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.rank ≤ b.rank))

def join (a b : Demand) : Demand := if b ≤ a then a else b

/-- What the shared version of a function asks for: it tests before it writes in place. -/
def cap : Demand → Demand
  | excl => own
  | d => d

theorem le_trans {a b c : Demand} (h : a ≤ b) (k : b ≤ c) : a ≤ c := Nat.le_trans h k
theorem le_left {a b : Demand} : a ≤ a.join b := by cases a <;> cases b <;> decide
theorem le_right {a b : Demand} : b ≤ a.join b := by cases a <;> cases b <;> decide
theorem le_cap {a b : Demand} (h : a ≤ b) (no : a ≠ excl) : a ≤ b.cap := by
  revert h no; cases a <;> cases b <;> decide

end Demand

open Demand

/-- A field slot of a type, so each cell of a recursive type shares the demands on its slots. -/
abbrev Part := String × Nat

structure Need where
  root : Demand
  parts : Part → Demand

namespace Need

/-- A demand on the value alone. -/
def of (d : Demand) : Need := ⟨d, fun _ => .zero⟩
def join (a b : Need) : Need := ⟨a.root.join b.root, fun p => (a.parts p).join (b.parts p)⟩
def shared (n : Need) : Need := ⟨n.root.cap, fun p => (n.parts p).cap⟩

/-- The demand on what lies at `path` below the value: on the slot that it was last read from. -/
def at_ (n : Need) (path : List Part) : Demand := path.getLast?.elim n.root n.parts

theorem at_left {a b : Need} {u : List Part} : a.at_ u ≤ (a.join b).at_ u := by
  unfold at_ join; cases u.getLast? <;> exact le_left
theorem at_right {a b : Need} {u : List Part} : b.at_ u ≤ (a.join b).at_ u := by
  unfold at_ join; cases u.getLast? <;> exact le_right
theorem at_shared {n : Need} {u : List Part} : n.shared.at_ u = (n.at_ u).cap := by
  unfold at_ shared; cases u.getLast? <;> rfl

end Need

/-! ## Code, and its inferred needs -/

abbrev Var := Nat

/-- `x`: the variable bound. `refs`: whether it holds references; if not, it is a copy. -/
inductive Code (F : Type) where
  | ret (a : Option Var)
  | move (x : Var) (refs : Bool) (v : Var) (rest : Code F)
  /-- `isOpen`: read out of an instance whose type is not known here, which is shared. -/
  | field (x : Var) (refs : Bool) (o : Var) (part : Part) (isOpen : Bool) (rest : Code F)
  | use (x : Var) (as : List (Var × Demand)) (rest : Code F)
  /-- Each argument, if it is a variable, and whether it has no other reference then (`Demands.exclusive`). -/
  | call (x : Var) (g : F) (as : List (Option Var × Bool)) (rest : Code F)
  | branch (x : Var) (on : Option Var) (yes no : Code F) (rest : Code F)

structure Program (F : Type) where
  params : F → List Var
  body : F → Code F

abbrev Needs := Var → Need

def nothing : Needs := fun _ => .of .zero
def one (v : Var) (n : Need) : Needs := fun y => if y = v then n else .of .zero
def both (a b : Needs) : Needs := fun y => (a y).join (b y)
def without (x : Var) (n : Needs) : Needs := fun y => if y = x then .of .zero else n y

/-- What the rest asks of `x`; of a copy, only that it is there. -/
def asked (refs : Bool) (n : Need) : Need := if refs || n.root = .zero then n else .of .read

/-- The need of a value whose `part` has the need `n`. -/
def holding (part : Part) (n : Need) : Need :=
  ⟨.read, fun p => if p = part then n.root.join (n.parts p) else n.parts p⟩

def uses : List (Var × Demand) → Needs
  | [] => nothing
  | (v, d) :: as => both (one v (.of d)) (uses as)

/-- The arguments from the `i`th on, each with its parameter's need, or that of the shared version. -/
def given (sig : Nat → Need) : Nat → List (Option Var × Bool) → Needs
  | _, [] => nothing
  | i, (none, _) :: as => given sig (i + 1) as
  | i, (some v, alone) :: as => both (one v (if alone then sig i else (sig i).shared)) (given sig (i + 1) as)

variable {F : Type}

/-- `Demands.walk`: what code asks of each variable, if the functions ask `sig` of their parameters. -/
def need (sig : F → Nat → Need) : Code F → Needs
  | .ret a => a.elim nothing fun v => one v (.of .own)
  | .move x refs v rest => both (one v (asked refs (need sig rest x))) (without x (need sig rest))
  | .field x refs o part isOpen rest =>
    let n := asked refs (need sig rest x)
    both (one o (holding part (if isOpen then n.shared else n))) (without x (need sig rest))
  | .use x as rest => both (uses as) (without x (need sig rest))
  | .call x g as rest => both (given (sig g) 0 as) (without x (need sig rest))
  | .branch x on yes no rest =>
    both (both (on.elim nothing fun v => one v (.of .read)) (both (need sig yes) (need sig no)))
      (without x (need sig rest))

/-- Where `Demands.fixpoint` stops: one more round changes nothing. -/
def Stable (prog : Program F) (sig : F → Nat → Need) : Prop :=
  ∀ f i v, (prog.params f)[i]? = some v → sig f i = need sig (prog.body f) v

/-! ## Runs -/

/-- What a variable holds of the values followed: the part at `path` below one. `shared`: it was given to a shared
    version of a function, or read out of something that was. -/
structure Tag where
  path : List Part
  shared : Bool

abbrev Env := Var → Option Tag

def Env.set (env : Env) (x : Var) (t : Option Tag) : Env := fun y => if y = x then t else env y

/-- What the parameters hold in a call with the arguments `as`. -/
def enter (env : Env) (params : List Var) (as : List (Option Var × Bool)) : Env := fun v =>
  (params.idxOf? v).bind fun i => as[i]?.bind fun a => a.1.bind fun w =>
    (env w).map fun t => ⟨t.path, t.shared || !a.2⟩

/-- `Hits prog e env path d`: some run of `e` does `d` to what lies at `path`: reads it, keeps it (stores or returns it,
    hands it to code that is not known) or writes it in place. Each branch may be taken and each call may return, so
    every real run is among these. What is kept has an owner of its own from there on, which is not followed: so the results of
    calls and branches, which a `ret` kept, hold nothing here. -/
inductive Hits (prog : Program F) : Code F → Env → List Part → Demand → Prop where
  | ret {v env t} : env v = some t → Hits prog (.ret (some v)) env t.path .own
  | move {x refs v rest env π d} : Hits prog rest (env.set x (if refs then env v else none)) π d →
      Hits prog (.move x refs v rest) env π d
  | field {x refs o part isOpen rest env t} : env o = some t →
      Hits prog (.field x refs o part isOpen rest) env t.path .read
  | fieldRest {x refs o part isOpen rest env π d} :
      Hits prog rest (env.set x (if refs then (env o).map fun t => ⟨t.path ++ [part], t.shared || isOpen⟩ else none))
        π d → Hits prog (.field x refs o part isOpen rest) env π d
  | use {x as rest env v d t} : (v, d) ∈ as → env v = some t →
      Hits prog (.use x as rest) env t.path (if t.shared then d.cap else d)
  | useRest {x as rest env π d} : Hits prog rest (env.set x none) π d → Hits prog (.use x as rest) env π d
  | call {x g as rest env π d} : Hits prog (prog.body g) (enter env (prog.params g) as) π d →
      Hits prog (.call x g as rest) env π d
  | callRest {x g as rest env π d} : Hits prog rest (env.set x none) π d → Hits prog (.call x g as rest) env π d
  | on {x v yes no rest env t} : env v = some t → Hits prog (.branch x (some v) yes no rest) env t.path .read
  | yes {x on yes no rest env π d} : Hits prog yes env π d → Hits prog (.branch x on yes no rest) env π d
  | no {x on yes no rest env π d} : Hits prog no env π d → Hits prog (.branch x on yes no rest) env π d
  | branchRest {x on yes no rest env π d} : Hits prog rest (env.set x none) π d →
      Hits prog (.branch x on yes no rest) env π d

/-- Some variable of `env` holds what lies at `path`, or what that is part of, and its need allows `d`. -/
def Allowed (n : Needs) (env : Env) (path : List Part) (d : Demand) : Prop :=
  ∃ y t u, env y = some t ∧ path = t.path ++ u ∧ d ≤ (n y).at_ u ∧ (t.shared = true → d ≠ .excl)

variable {prog : Program F} {sig : F → Nat → Need} {env : Env} {π : List Part} {d : Demand} {a b n : Needs}

theorem Allowed.left (h : Allowed a env π d) : Allowed (both a b) env π d :=
  have ⟨y, t, u, e, p, l, s⟩ := h; ⟨y, t, u, e, p, le_trans l Need.at_left, s⟩
theorem Allowed.right (h : Allowed b env π d) : Allowed (both a b) env π d :=
  have ⟨y, t, u, e, p, l, s⟩ := h; ⟨y, t, u, e, p, le_trans l Need.at_right, s⟩

/-- What holds of the rest holds before the binding of `x`, if it does for what `x` was made of. -/
theorem Allowed.unset {x : Var} {t : Option Tag} (h : Allowed n (env.set x t) π d)
    (made : ∀ s u, t = some s → π = s.path ++ u → d ≤ (n x).at_ u → (s.shared = true → d ≠ .excl) →
      Allowed a env π d) : Allowed (both a (without x n)) env π d := by
  obtain ⟨y, s, u, e, p, l, c⟩ := h
  by_cases hy : y = x
  · subst hy
    exact (made s u (by simpa [Env.set] using e) p l c).left
  · exact Allowed.right ⟨y, s, u, by simpa [Env.set, hy] using e, p, by simpa [without, hy] using l, c⟩

theorem Allowed.one {v : Var} {m : Need} {t : Tag} {u : List Part} (e : env v = some t) (p : π = t.path ++ u)
    (l : d ≤ m.at_ u) (c : t.shared = true → d ≠ .excl) : Allowed (one v m) env π d :=
  ⟨v, t, u, e, p, by simpa [Spare.one] using l, c⟩

theorem uses_ok {t : Tag} {v : Var} : ∀ {as : List (Var × Demand)}, (v, d) ∈ as → env v = some t →
    Allowed (uses as) env t.path (if t.shared then d.cap else d)
  | (w, k) :: as, hm, e => by
    rcases List.mem_cons.mp hm with h | h
    · cases h
      refine (Allowed.one (u := []) e (by simp) ?_ ?_).left
      · cases t.shared <;> cases d <;> simp [Need.at_, Need.of] <;> decide
      · intro hs; cases d <;> simp [hs, cap]
    · exact (uses_ok h e).right

theorem given_ok {m : Nat → Need} {t : Tag} {w : Var} {alone : Bool} {u : List Part} (e : env w = some t)
    (p : π = t.path ++ u) (c : (t.shared || !alone) = true → d ≠ .excl) :
    ∀ {as : List (Option Var × Bool)} {i j : Nat}, as[j]? = some (some w, alone) → d ≤ (m (i + j)).at_ u →
      Allowed (given m i as) env π d
  | [], _, _, h, _ => by simp at h
  | (v, k) :: as, i, 0, h, l => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine (Allowed.one e p ?_ fun hs => c (by simp [hs])).left
    cases k with
    | true => exact l
    | false => simp only [Bool.false_eq_true, ite_false, Need.at_shared]; exact le_cap l (c (by simp))
  | (v, k) :: as, i, j + 1, h, l => by
    have := given_ok (as := as) (i := i + 1) (j := j) e p c (by simpa using h)
      (by rwa [show i + 1 + j = i + (j + 1) by omega])
    cases v with
    | none => exact this
    | some v => exact this.right

/-- **The inferred needs are right.** Whatever a run does to a value or a part of it, the need of the variable that holds
    it allows, in any program, recursive or not, once a round of the inference changes nothing. -/
theorem hits_need (st : Stable prog sig) {e : Code F} (h : Hits prog e env π d) : Allowed (need sig e) env π d := by
  induction h with
  | ret e => exact .one (u := []) e (by simp) (by simp [Need.at_, Need.of]; decide) (by simp)
  | @move x refs v rest env π d _ ih =>
    refine ih.unset fun s u e p l c => ?_
    cases refs with
    | false => simp at e
    | true => exact .one (by simpa using e) p (by simpa [asked] using l) c
  | field e => exact Allowed.left (.one (u := []) e (by simp) (by simp [Need.at_, holding]; decide) (by simp))
  | @fieldRest x refs o part isOpen rest env π d _ ih =>
    refine ih.unset fun s u e p l c => ?_
    cases refs with
    | false => simp at e
    | true =>
      simp only [ite_true, Option.map_eq_some_iff] at e
      obtain ⟨t, e, rfl⟩ := e
      refine .one (u := part :: u) e (by simpa using p) ?_ fun hs => c (by simp [hs])
      generalize need sig rest x = m at l ⊢
      have l' : d ≤ (if isOpen then (asked true m).shared else asked true m).at_ u := by
        cases isOpen with
        | false => simpa [asked] using l
        | true => simpa [asked, Need.at_shared] using le_cap l (c (by simp))
      generalize (if isOpen then (asked true m).shared else asked true m) = m' at l' ⊢
      cases hu : u.getLast? with
      | none =>
        obtain rfl := List.getLast?_eq_none_iff.mp hu
        simpa [Need.at_, holding] using le_trans l' le_left
      | some q =>
        have : (part :: u).getLast? = some q := by rw [List.getLast?_cons, hu]; rfl
        simp only [Need.at_, this, hu, Option.elim, holding] at l' ⊢
        split
        · exact le_trans l' le_right
        · exact l'
  | use hm e => exact (uses_ok hm e).left
  | useRest _ ih => exact ih.unset fun s u e => by cases e
  | @call x g as rest env π d _ ih =>
    obtain ⟨y, t, u, e, p, l, c⟩ := ih
    simp only [enter, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨i, hi, ⟨w, alone⟩, ha, w', hw, t0, e, rfl⟩ := e
    dsimp only at hw; subst hw
    have hp : (prog.params g)[i]? = some y := by
      obtain ⟨lt, hy, _⟩ := List.idxOf?_eq_some_iff.mp hi
      simp_all
    exact (given_ok (i := 0) e p c ha (by simpa [st g i y hp] using l)).left
  | callRest _ ih => exact ih.unset fun s u e => by cases e
  | on e => exact Allowed.left (Allowed.left (.one (u := []) e (by simp) (by simp [Need.at_, Need.of]; decide) (by simp)))
  | yes _ ih => exact ih.left.right.left
  | no _ ih => exact ih.right.right.left
  | branchRest _ ih => exact ih.unset fun s u e => by cases e

/-! ## Texts that grow -/

def operands (as : List (Option Var × Bool)) : List Var := as.filterMap (·.1)

/-- The variables that code uses but does not bind. -/
def free : Code F → List Var
  | .ret a => a.toList
  | .move x _ v rest => v :: (free rest).filter (· != x)
  | .field x _ o _ _ rest => o :: (free rest).filter (· != x)
  | .use x as rest => as.map (·.1) ++ (free rest).filter (· != x)
  | .call x _ as rest => operands as ++ (free rest).filter (· != x)
  | .branch x on yes no rest => on.toList ++ free yes ++ free no ++ (free rest).filter (· != x)

/-- `ends` of `Consume.growing`: the arguments that nothing uses after the call, and the parameters they are for. -/
def ends : Code F → List Var → List (Var × F × Nat)
  | .ret _, _ => []
  | .move _ _ _ rest, after | .field _ _ _ _ _ rest, after | .use _ _ rest, after => ends rest after
  | .call x g as rest, after =>
    let live := after ++ (free rest).filter (· != x)
    (as.zipIdx.filterMap fun (a, i) => a.1.bind fun v => if live.contains v then none else some (v, g, i)) ++
      ends rest after
  | .branch x _ yes no rest, after =>
    let live := after ++ (free rest).filter (· != x)
    ends yes live ++ ends no live ++ ends rest after

/-- Each parameter that ends as an argument, and the parameter it is for. -/
def handed (prog : Program F) (fns : List F) : List ((F × Nat) × (F × Nat)) :=
  fns.flatMap fun f => (ends (prog.body f) []).filterMap fun (v, to) =>
    ((prog.params f).idxOf? v).map fun i => ((f, i), to)

/-- A parameter that a text ends in as the first of a concatenation (`concat`), there or in a function it is given to. -/
inductive Grows (edges : List ((F × Nat) × (F × Nat))) (concat : F × Nat) : F × Nat → Prop where
  | concat : Grows edges concat concat
  | given {p to : F × Nat} : (p, to) ∈ edges → Grows edges concat to → Grows edges concat p

section Growing
variable [DecidableEq F] {edges : List ((F × Nat) × (F × Nat))} {found : List (F × Nat)} {concat q : F × Nat}

/-- The parameters not found yet that are given to one found. -/
def more (edges : List ((F × Nat) × (F × Nat))) (found : List (F × Nat)) : List (F × Nat) :=
  (edges.filter fun e => found.contains e.2 && !found.contains e.1).map (·.1)

theorem mem_more : q ∈ more edges found ↔ q ∉ found ∧ ∃ to ∈ found, (q, to) ∈ edges := by
  simp only [more, List.mem_map, List.mem_filter, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨p, to⟩, ⟨he, ht, hp⟩, rfl⟩; exact ⟨hp, to, ht, he⟩
  · rintro ⟨hp, to, ht, he⟩; exact ⟨(q, to), ⟨he, ht, hp⟩, rfl⟩

/-- `Consume.growing`, from what is found already. -/
def grow (edges : List ((F × Nat) × (F × Nat))) (found : List (F × Nat)) : List (F × Nat) :=
  if _h : more edges found = [] then found else grow edges (found ++ more edges found)
termination_by (edges.filter fun e => !found.contains e.1).length
decreasing_by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ _h
  obtain ⟨no, to, _, he⟩ := mem_more.mp hp
  have key : edges.filter (fun e => !(found ++ more edges found).contains e.1) =
      (edges.filter fun e => !found.contains e.1).filter fun e => !(more edges found).contains e.1 := by
    rw [List.filter_filter]
    refine List.filter_congr fun e _ => ?_
    simp [List.contains_eq_mem, Bool.and_comm]
  rw [key]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨(p, to), List.mem_filter.mpr ⟨he, by simpa using no⟩, by simpa using hp⟩

theorem grow_iff (hc : concat ∈ found) (sound : ∀ q ∈ found, Grows edges concat q) :
    q ∈ grow edges found ↔ Grows edges concat q := by
  induction found using grow.induct edges with
  | case1 found h =>
    rw [grow, dite_eq_left h]
    refine ⟨sound q, fun g => ?_⟩
    induction g with
    | concat => exact hc
    | @given p to he _ ih =>
      refine Classical.byContradiction fun no => ?_
      have := mem_more.mpr ⟨no, to, ih, he⟩
      simp [h] at this
  | case2 found h ih =>
    rw [grow, dite_eq_right h]
    refine ih (List.mem_append_left _ hc) fun q hq => (List.mem_append.mp hq).elim (sound q) fun hq => ?_
    obtain ⟨_, to, ht, he⟩ := mem_more.mp hq
    exact .given he (sound to ht)

/-- **The search finds the parameters whose text may grow, all of them and no other.** -/
theorem growing_iff : q ∈ grow edges [concat] ↔ Grows edges concat q :=
  grow_iff (by simp) fun q hq => by simp at hq; exact hq ▸ .concat

omit [DecidableEq F] in
/-- To show that a text does not grow: a set that has the concatenation and is closed the other way does not have it. -/
theorem Grows.within {all : List (F × Nat)} (g : Grows edges concat q) (hc : concat ∈ all)
    (closed : ∀ e ∈ edges, e.2 ∈ all → e.1 ∈ all) : q ∈ all := by
  induction g with
  | concat => exact hc
  | given he _ ih => exact closed _ he ih

end Growing

/-! ## The spare parameters -/

/-- The functions that code calls directly (`Regions.direct`). -/
def direct : Code F → List F
  | .ret _ => []
  | .move _ _ _ rest | .field _ _ _ _ _ rest | .use _ _ rest => direct rest
  | .call _ g _ rest => g :: direct rest
  | .branch _ _ yes no rest => direct yes ++ direct no ++ direct rest

/-- What the compiler knows besides the code. `isOpen`: `main`, and what closures and tables hold. `lent`: what Rule PR8.2
    borrows already. `concat`: the first parameter of the runtime's concatenation, here a function like any other. -/
structure Known (F : Type) where
  fns : List F
  isOpen : F → Bool
  fip : F → Bool
  lent : List (F × Nat)
  concat : F × Nat

/-- `spare` of `Consume.apply`, before the erased parameters are taken out of the numbering. -/
structure Spare [DecidableEq F] (prog : Program F) (sig : F → Nat → Need) (k : Known F) (f : F) (i : Nat) : Prop where
  known : f ∈ k.fns
  closed : k.isOpen f = false
  free : k.fip f = false
  calls : ∀ g ∈ direct (prog.body f), k.fip g = false
  reads : (sig f i).root = .read
  parts : ∀ p, (sig f i).parts p ≠ .excl
  kept : (f, i) ∉ k.lent
  short : (f, i) ∉ grow (handed prog k.fns) [k.concat]

/-- What the parameters hold where only `v` is followed. -/
def only (v : Var) : Env := fun y => if y = v then some ⟨[], false⟩ else none

/-- **A spare parameter is only read**, in every run of the function and of all it calls: its value is not stored, not
    returned and not given to anything that keeps it, under any name; and neither it nor a part of it, however deep, is
    written in place on the strength of having one owner. A part may be kept: that takes a `dup` of the part. -/
theorem spare_reads [DecidableEq F] {k : Known F} {f : F} {i : Nat} {v : Var} (s : Spare prog sig k f i)
    (st : Stable prog sig) (hv : (prog.params f)[i]? = some v) (h : Hits prog (prog.body f) (only v) π d) :
    (π = [] → d ≤ .read) ∧ d ≠ .excl := by
  obtain ⟨y, t, u, e, p, l, _⟩ := hits_need st h
  unfold only at e
  split at e
  · next hy =>
    subst hy; cases e
    obtain rfl : π = u := p
    rw [← st f i y hv] at l
    have root := s.reads
    refine ⟨fun e => ?_, fun e => ?_⟩
    · subst e; simpa [Need.at_, root] using l
    · subst e
      unfold Need.at_ at l
      cases hu : π.getLast? with
      | none => rw [hu] at l; simp only [Option.elim, root] at l; exact absurd l (by decide)
      | some q =>
        rw [hu] at l; simp only [Option.elim] at l
        have := s.parts q
        cases hq : (sig f i).parts q <;> rw [hq] at l this <;> first | exact this rfl | exact absurd l (by decide)
  · cases e

/-- **No text that ends in it may grow**, in the function or in one it is given to. -/
theorem spare_short [DecidableEq F] {k : Known F} {f : F} {i : Nat} (s : Spare prog sig k f i) :
    ¬ Grows (handed prog k.fns) k.concat (f, i) := fun g => s.short (growing_iff.mpr g)

/-- An unused parameter is not used: what the inference erases, no run misses (Rule Q6.1.3). -/
theorem zero_unused {f : F} {i : Nat} {v : Var} (st : Stable prog sig) (hv : (prog.params f)[i]? = some v)
    (zero : (sig f i).root = .zero) (h : Hits prog (prog.body f) (only v) [] d) : d = .zero := by
  obtain ⟨y, t, u, e, p, l, _⟩ := hits_need st h
  unfold only at e
  split at e
  · next hy =>
    subst hy; cases e
    obtain rfl : [] = u := p
    rw [← st f i y hv] at l
    simp only [Need.at_, List.getLast?_nil, Option.elim, zero] at l
    revert l; cases d <;> decide
  · cases e

/-- **What Rule PR8.2.c adds.** Each parameter that it lends and Rule PR8.2 did not is spare, and at every call it gets
    a cell of an open frame or a static one. -/
theorem added_right [DecidableEq F] {k : Known F} {passed : List (Framed.Pass F)} {isOpen : F → Bool}
    {spare : List (F × Nat)} {jumps : List (F × Nat) → List (F × Nat)} {f : F} {i : Nat}
    (all : ∀ q ∈ spare, Spare prog sig k q.1 q.2) (less : ∀ l, ∀ q ∈ jumps l, q ∈ l)
    (hq : (f, i) ∈ Framed.onFrames k.lent spare (Framed.framed passed isOpen) jumps) (new : (f, i) ∉ k.lent) :
    Spare prog sig k f i ∧ ∀ (args : Nat → Option Addr) (a : State) (p : Addr),
      Framed.Called passed isOpen f args a → args i = some p → Immortal a.heap p :=
  have ⟨hs, hf⟩ := Framed.onFrames_adds less hq new
  ⟨all _ hs, fun _ _ _ c hp => Framed.framed_lands c hf hp⟩

/-! ## Examples -/

namespace Examples

inductive Name where
  /-- `check(t) = 1 + check(l) + check(r)`; `tail(xs)`, which returns a part of `xs`; `same(x) = x`;
      `bump`, which writes the first field of its parameter in place; `via`, which hands its own to `same`; `join`, the
      concatenation, and `add`, which ends its first text there. -/
  | check | tail | same | bump | via | join | add
  deriving DecidableEq, Repr

def left : Part := ("Tree", 0)
def right : Part := ("Tree", 1)

def code : Program Name where
  params
    | .join | .add => [0, 1]
    | _ => [0]
  body
    | .check => .field 1 true 0 left false <| .field 2 true 0 right false <| .branch 9 (some 0) (.ret none)
        (.call 3 .check [(some 1, true)] <| .call 4 .check [(some 2, true)] <| .use 5 [(3, .read), (4, .read)] <|
          .ret (some 5)) <| .ret (some 9)
    | .tail => .field 1 true 0 right false <| .ret (some 1)
    | .same => .move 1 true 0 <| .ret (some 1)
    | .bump => .field 1 true 0 left false <| .use 2 [(1, .excl)] <| .ret (some 2)
    | .via => .call 1 .same [(some 0, true)] <| .ret none
    | .join => .use 2 [(0, .read), (1, .read)] <| .ret (some 2)
    | .add => .call 2 .join [(some 0, true), (some 1, true)] <| .ret (some 2)

/-- What the inference ends with. -/
def asks : Name → Nat → Need
  | .check, 0 => ⟨.read, fun p => if p = left ∨ p = right then .read else .zero⟩
  | .tail, 0 => ⟨.read, fun p => if p = right then .own else .zero⟩
  | .same, 0 | .via, 0 => .of .own
  | .bump, 0 => ⟨.read, fun p => if p = left then .excl else .zero⟩
  | .join, 0 | .join, 1 | .add, 0 | .add, 1 => .of .read
  | _, _ => .of .zero

theorem stable : Stable code asks := by
  have zero_join : ∀ d : Demand, Demand.join .zero d = d := by intro d; cases d <;> rfl
  have ext : ∀ {a b : Need}, a.root = b.root → (∀ p, a.parts p = b.parts p) → a = b := by
    rintro ⟨_, _⟩ ⟨_, _⟩ rfl h; exact congrArg _ (funext h)
  intro f i v hv
  cases f <;> (rcases i with _ | _ | i) <;> simp [code] at hv <;> subst hv <;> refine ext (by decide) fun p => ?_ <;>
    (by_cases hl : p = left
     · subst hl; decide
     by_cases hr : p = right
     · subst hr; decide
     simp [need, code, asks, both, one, without, nothing, uses, given, asked, holding, Need.join, Need.of, zero_join,
       hl, hr])

def known : Known Name :=
  { fns := [.check, .tail, .same, .bump, .via, .add], isOpen := fun _ => false, fip := fun _ => false, lent := [],
    concat := (.join, 0) }

theorem not_growing {f : Name} (h : (f, 0) ∉ [(Name.join, 0), (Name.add, 0)]) :
    (f, 0) ∉ grow (handed code known.fns) [known.concat] := fun g =>
  h ((growing_iff.mp g).within (by decide) (by decide))

/- `check` is spare. So is `tail`: that it keeps a part takes a `dup` of that part, not of the parameter. -/
example : Spare code asks known .check 0 where
  known := by decide
  closed := rfl
  free := rfl
  calls := by decide
  reads := rfl
  parts p := by simp only [asks]; split <;> decide
  kept := by decide
  short := not_growing (by decide)

theorem tail_spare : Spare code asks known .tail 0 where
  known := by decide
  closed := rfl
  free := rfl
  calls := by decide
  reads := rfl
  parts p := by simp only [asks]; split <;> decide
  kept := by decide
  short := not_growing (by decide)

example : Hits code (code.body .tail) (only 0) [right] .own := .fieldRest (.ret (t := ⟨[right], false⟩) rfl)
example : ¬ Hits code (code.body .tail) (only 0) [] .own := fun h =>
  absurd ((spare_reads tail_spare stable rfl h).1 rfl) (by decide)

/- *Each condition on the need is needed.* `same` returns its parameter and `via` hands it on to be returned; `bump`
   writes a part in place. None is spare, whatever table the inference may end with. -/
example : Hits code (code.body .via) (only 0) [] .own := .call (.move (.ret (t := ⟨[], false⟩) rfl))
example : Hits code (code.body .bump) (only 0) [left] .excl :=
  .fieldRest (.use (t := ⟨[left], false⟩) (.head _) rfl)
example {sig : Name → Nat → Need} (st : Stable code sig) : ¬ Spare code sig known .via 0 := fun s =>
  absurd ((spare_reads s st rfl (.call (.move (.ret (t := ⟨[], false⟩) rfl)))).1 rfl) (by decide)
example {sig : Name → Nat → Need} (st : Stable code sig) : ¬ Spare code sig known .bump 0 := fun s =>
  (spare_reads s st rfl (.fieldRest (.use (t := ⟨[left], false⟩) (.head _) rfl))).2 rfl

/- *Growing texts.* `add` only reads its first text, which ends in a concatenation: it is not spare. Its second is. -/
example : ends (code.body .add) [] = [(0, .join, 0), (1, .join, 1)] := by decide
example {sig : Name → Nat → Need} : ¬ Spare code sig known .add 0 := fun s =>
  spare_short s (.given (to := (.join, 0)) (by decide) .concat)

/- *Calls of a `fip fn`.* If `check` is one, no function that calls it has a spare parameter. -/
example {sig : Name → Nat → Need} : ¬ Spare code sig { known with fip := (· == .check) } .check 0 := fun s =>
  absurd (s.calls .check (by decide)) (by decide)

end Examples

end Fixed.Memory.Runtime.Spare
