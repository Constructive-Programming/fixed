/- `Aborts.total` (compiler/src/main/scala/fixed/backend/Aborts.scala): the functions proved unable to
   abort, whose builders leave the hole marker out (MM7.1, "The marker left out").

   A function is the list of what its `let`s do, branches included, as `Core.lets` gives it. A run
   performs any of them, in any order and number, which covers every path and loop. The runtime's
   abort state is a flag and the failures kept aside while a cleanup runs. -/
namespace Fixed.Memory.Runtime.Abort

inductive Item where
  /-- A direct call, followed by a test of the flag. -/
  | call (f : Nat)
  /-- `Rhs.Catch`: a `handle` subject or a protected scope, with no test after it. -/
  | handle (f : Nat)
  /-- A call of a closure or a table entry. -/
  | unknown
  /-- An operation in `Aborts.records`: it may set the flag. -/
  | records
  /-- `fx_abort_catch`, which may clear the flag. -/
  | catches
  /-- `fx_abort_suspend` and `fx_abort_resume`. -/
  | suspend
  | resume
  /-- Anything else. -/
  | other
  deriving DecidableEq, Repr

structure Flags where
  aborting : Bool
  kept : List Bool
  deriving DecidableEq, Repr

abbrev Program := List (List Item)

/-- `Run ps is a b c`: running some of the items `is` takes the flags from `a` to `b`; `c` says
    whether the function left early, at a test that found an abort. -/
inductive Run (ps : Program) : List Item → Flags → Flags → Prop where
  | done : Run ps is a a
  | call {f : Nat} {body} : .call f ∈ is → ps[f]? = some body → Run ps body a b → b.aborting = false →
      Run ps is b c → Run ps is a c
  | callAborts {f : Nat} {body} : .call f ∈ is → ps[f]? = some body → Run ps body a b → b.aborting = true →
      Run ps is a b
  | handle {f : Nat} {body} : .handle f ∈ is → ps[f]? = some body → Run ps body a b → Run ps is b c → Run ps is a c
  /-- The callee is some function of the program (closed world), or a primitive that aborts. -/
  | unknown {f : Nat} {body} : .unknown ∈ is → ps[f]? = some body → Run ps body a b → Run ps is b c → Run ps is a c
  | records : .records ∈ is → Run ps is ⟨flag, a.kept⟩ c → Run ps is a c
  | catches : .catches ∈ is → Run ps is ⟨false, a.kept⟩ c → Run ps is a c
  | suspend : .suspend ∈ is → Run ps is ⟨false, a.aborting :: a.kept⟩ c → Run ps is a c
  | resume : .resume ∈ is → a.kept = k :: ks → Run ps is ⟨k || a.aborting, ks⟩ c → Run ps is a c

/-- `leaves`: the item may leave an abort pending, given the functions proved so far. -/
def leaves (proved : List Nat) : Item → Bool
  | .call f | .handle f => !proved.contains f
  | .unknown | .records => true
  | _ => false

def pass (ps : Program) (proved : List Nat) : List Nat :=
  proved.filter fun f => (ps[f]?.getD []).all fun i => !leaves proved i

/-- `Core.fix`; each pass that changes the set drops a function, so `length` passes suffice. -/
def fix (ps : Program) : Nat → List Nat → List Nat
  | 0, s => s
  | n + 1, s => fix ps n (pass ps s)

def total (ps : Program) : List Nat :=
  if ps.any (·.contains .records) then fix ps ps.length (List.range ps.length)
  else List.range ps.length

variable {ps : Program} {s : List Nat} {f : Nat} {is body : List Item} {a b : Flags}

theorem pass_length_le : (pass ps s).length ≤ s.length := List.length_filter_le ..

theorem pass_eq_of_length (h : (pass ps s).length = s.length) : pass ps s = s :=
  List.filter_sublist.eq_of_length h

theorem fix_fixed (n : Nat) (s : List Nat) (hn : s.length ≤ n) : pass ps (fix ps n s) = fix ps n s := by
  induction n generalizing s with
  | zero =>
    have : s = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; rfl
  | succ n ih =>
    simp only [fix]
    by_cases e : (pass ps s).length = s.length
    · rw [pass_eq_of_length e]
      have stable : ∀ m, fix ps m s = s := fun m => by
        induction m with
        | zero => rfl
        | succ m ihm => simp only [fix, pass_eq_of_length e, ihm]
      rw [stable, pass_eq_of_length e]
    · have := pass_length_le (ps := ps) (s := s)
      exact ih _ (by omega)

/-- What `total` returns calls and handles only its own members, and records nothing. -/
theorem total_closed (hp : ps.any (·.contains .records) = true) (hf : f ∈ total ps)
    (hb : ps[f]? = some body) : ∀ i ∈ body, leaves (total ps) i = false := by
  have fixed : pass ps (total ps) = total ps := by
    simp only [total, hp, ite_true]
    exact fix_fixed _ _ (by simp)
  rw [← fixed] at hf
  have := (List.mem_filter.mp hf).2
  simp only [hb, Option.getD_some, List.all_eq_true, Bool.not_eq_true'] at this
  exact this

/-- No abort pending, here or kept aside. -/
def Quiet (a : Flags) : Prop := a.aborting = false ∧ ∀ k ∈ a.kept, k = false

theorem run_quiet (safe : ∀ f body, f ∈ s → ps[f]? = some body → ∀ i ∈ body, leaves s i = false)
    (r : Run ps is a b) (hi : ∀ i ∈ is, leaves s i = false) (ha : Quiet a) : Quiet b := by
  induction r with
  | done => exact ha
  | call hm hb _ _ _ ih1 ih2 =>
    have hf := hi _ hm; simp [leaves] at hf
    exact ih2 hi (ih1 (safe _ _ hf hb) ha)
  | callAborts hm hb _ _ ih =>
    have hf := hi _ hm; simp [leaves] at hf
    exact ih (safe _ _ hf hb) ha
  | handle hm hb _ _ ih1 ih2 =>
    have hf := hi _ hm; simp [leaves] at hf
    exact ih2 hi (ih1 (safe _ _ hf hb) ha)
  | unknown hm => simp [leaves] at hi; exact absurd (hi _ hm) (by simp)
  | records hm => exact absurd (hi _ hm) (by simp [leaves])
  | catches _ _ ih => exact ih hi ⟨rfl, ha.2⟩
  | suspend _ _ ih =>
    exact ih hi ⟨rfl, fun k hk => by
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ha.1
      · exact ha.2 k hk⟩
  | resume _ hk _ ih =>
    have kept := ha.2
    rw [hk] at kept
    exact ih hi ⟨by simp [ha.1, kept _ List.mem_cons_self], fun k hm => kept k (List.mem_cons_of_mem _ hm)⟩

/-- Where nothing in the program records an abort, no run leaves one, unknown calls included. -/
theorem run_quiet_silent (silent : ∀ body ∈ ps, .records ∉ body) (r : Run ps is a b)
    (hi : .records ∉ is) (ha : Quiet a) : Quiet b := by
  induction r with
  | done => exact ha
  | call _ hb _ _ _ ih1 ih2 => exact ih2 hi (ih1 (silent _ (List.mem_of_getElem? hb)) ha)
  | callAborts _ hb _ _ ih => exact ih (silent _ (List.mem_of_getElem? hb)) ha
  | handle _ hb _ _ ih1 ih2 => exact ih2 hi (ih1 (silent _ (List.mem_of_getElem? hb)) ha)
  | unknown _ hb _ _ ih1 ih2 => exact ih2 hi (ih1 (silent _ (List.mem_of_getElem? hb)) ha)
  | records hm => exact absurd hm hi
  | catches _ _ ih => exact ih hi ⟨rfl, ha.2⟩
  | suspend _ _ ih =>
    exact ih hi ⟨rfl, fun k hk => by
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ha.1
      · exact ha.2 k hk⟩
  | resume _ hk _ ih =>
    have kept := ha.2
    rw [hk] at kept
    exact ih hi ⟨by simp [ha.1, kept _ List.mem_cons_self], fun k hm => kept k (List.mem_cons_of_mem _ hm)⟩

/-- **Soundness of `total`.** Entered with no abort pending, a function in `total` is never left with
    one, so none of its abort tests is taken and no drop on the way out reaches a hole. -/
theorem total_sound (hf : f ∈ total ps) (hb : ps[f]? = some body) (r : Run ps body a b)
    (ha : Quiet a) : Quiet b := by
  by_cases hp : ps.any (·.contains .records) = true
  · exact run_quiet (fun _ _ hf hb => total_closed hp hf hb) r (total_closed hp hf hb) ha
  · have silent : ∀ body ∈ ps, Item.records ∉ body := fun body hm hr => hp (by
      simp only [List.any_eq_true, List.contains_iff_mem]; exact ⟨body, hm, hr⟩)
    exact run_quiet_silent silent r (silent _ (List.mem_of_getElem? hb)) ha

/-- The premise is needed: entered while an abort is pending, a function in `total` still leaves
    early, at the test after its first call. `Cleanups.scala` keeps to it by suspending the pending
    failure before a cleanup, and `FX_CHECK_FREE` stops on an allocation that breaks it. -/
example : 0 ∈ total [[.call 1], [.other], [.records]] ∧
    Run [[.call 1], [.other], [.records]] [.call 1] ⟨true, []⟩ ⟨true, []⟩ :=
  ⟨by decide, .callAborts (f := 1) (body := [.other]) (by simp) rfl .done rfl⟩

/- 0 maps with a step that cannot abort, 1 with one that can, 2 calls a closure it is passed, 3
   recurses, 4 aborts, 5 handles a subject that aborts, which may let it pass. -/
example : total [[.call 3], [.call 4], [.unknown], [.call 3, .other], [.records], [.handle 4, .catches]]
    = [0, 3] := by decide

/- Nothing aborts anywhere: every function, one that calls a closure included. -/
example : total [[.unknown], [.call 0, .handle 1]] = [0, 1] := by decide

end Fixed.Memory.Runtime.Abort
