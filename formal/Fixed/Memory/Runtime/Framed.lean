import Fixed.Memory.Runtime.Borrow

/- Which parameters surely get a value on a frame at every call (spec/memory_management.md Rule PR8.2.c):
   `Frames.framed` of `Frames.scala`, as the greatest set that agrees with itself (`framed_fixed`, `framed_most`), and
   what it means at run time (`framed_lands`): whatever legal calls the program makes in between, a call of the function
   finds a frame cell or a static one there. So its owner would free nothing (`framed_free`).

   The input is a list of the arguments of the direct calls, each with where its value may come from. That
   `Facts.origins` finds every such place, and that a cell placed in its function's own area is there, is what `Comes`
   assumes. Lanes of a `par` are not in it. -/
namespace Fixed.Memory.Runtime.Framed

open Borrow

/-! ## The analysis -/

/-- Where a value may come from, or be read out of, static cells aside (`Facts.origins`). -/
inductive Origin where
  | param (i : Nat)
  /-- A cell or a call's result in the function's own area, or the result of a call that returns static cells only. -/
  | own
  /-- Anything else that is known: a cell of the heap, or of a destination, which may be the heap. -/
  | other
  deriving DecidableEq, Repr

/-- An argument of a direct call: the parameter it is for, the caller, and its origins, `none` where they are not
    known. -/
structure Pass (F : Type) where
  to : F × Nat
  caller : F
  origins : Option (List Origin)

variable {F : Type} [DecidableEq F]

/-- Whether the argument surely is on a frame, if the parameters `now` are. -/
def Pass.fits (now : List (F × Nat)) (x : Pass F) : Bool :=
  x.origins.any (·.all fun
    | .param i => now.contains (x.caller, i)
    | .own => true
    | .other => false)

/-- One round: without the parameters that some call may give another value. -/
def round (passed : List (Pass F)) (now : List (F × Nat)) : List (F × Nat) :=
  now.filter fun q => passed.all fun x => x.to != q || x.fits now

/-- `Core.fix`, which ends because each round but the last takes something away. -/
def fix (passed : List (Pass F)) (now : List (F × Nat)) : List (F × Nat) :=
  if (round passed now).length < now.length then fix passed (round passed now) else now
termination_by now.length

/-- `isOpen`: what code outside the direct calls may call, or a `fip fn` reaches. -/
def framed (passed : List (Pass F)) (isOpen : F → Bool) : List (F × Nat) :=
  fix passed ((passed.map (·.to)).filter fun q => !isOpen q.1)

variable {passed : List (Pass F)} {isOpen : F → Bool} {now : List (F × Nat)} {q : F × Nat} {x : Pass F}

theorem fix_sub (hq : q ∈ fix passed now) : q ∈ now := by
  induction now using fix.induct passed with
  | case1 now lt ih => rw [fix, ite_eq_left lt] at hq; exact (List.mem_filter.mp (ih hq)).1
  | case2 now lt => rwa [fix, ite_eq_right lt] at hq

theorem fix_fixed : round passed (fix passed now) = fix passed now := by
  induction now using fix.induct passed with
  | case1 now lt ih => rw [fix, ite_eq_left lt]; exact ih
  | case2 now lt =>
    rw [fix, ite_eq_right lt]
    exact List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp
      (Nat.le_antisymm (List.length_filter_le _ _) (Nat.le_of_not_lt lt)))

/-- **The set agrees with itself**: no function in it is open, and every call of one gives the parameter a value that is
    on a frame if the set is right. -/
theorem framed_fixed (hq : q ∈ framed passed isOpen) :
    isOpen q.1 = false ∧ ∀ x ∈ passed, x.to = q → x.fits (framed passed isOpen) = true := by
  refine ⟨by simpa using (List.mem_filter.mp (fix_sub hq)).2, fun x hx e => ?_⟩
  rw [framed, ← fix_fixed] at hq
  have := List.all_eq_true.mp (List.mem_filter.mp hq).2 x hx
  simpa [e, framed] using this

/-- What a set gives, a larger one gives. -/
theorem Pass.fits_mono {a b : List (F × Nat)} (sub : ∀ q ∈ a, q ∈ b) (hx : x.fits a = true) : x.fits b = true := by
  simp only [Pass.fits, Option.any_eq_true, List.all_eq_true] at *
  obtain ⟨os, ho, all⟩ := hx
  refine ⟨os, ho, fun o hm => ?_⟩
  have := all o hm
  cases o <;> simp_all

/-- **It is the greatest such set**: the compiler leaves out no parameter that this test could keep. -/
theorem framed_most {good : List (F × Nat)} (called : ∀ q ∈ good, ∃ x ∈ passed, x.to = q)
    (closed : ∀ q ∈ good, isOpen q.1 = false)
    (fits : ∀ q ∈ good, ∀ x ∈ passed, x.to = q → x.fits good = true) :
    ∀ q ∈ good, q ∈ framed passed isOpen := by
  suffices ∀ now : List (F × Nat), (∀ q ∈ good, q ∈ now) → ∀ q ∈ good, q ∈ fix passed now from
    this _ fun q hq => List.mem_filter.mpr
      ⟨by simpa using called q hq, by simpa using closed q hq⟩
  intro now
  induction now using fix.induct passed with
  | case1 now lt ih =>
    intro sub
    rw [fix, ite_eq_left lt]
    refine ih fun q hq => List.mem_filter.mpr ⟨sub q hq, List.all_eq_true.mpr fun x hx => ?_⟩
    by_cases e : x.to = q
    · simp [Pass.fits_mono sub (fits q hq x hx e)]
    · simp [e]
  | case2 now lt => intro sub; rwa [fix, ite_eq_right lt]

/-- **One call is enough to be left out**: one whose argument may be on the heap, or come from anywhere. -/
theorem framed_not (hx : x ∈ passed) (no : x.origins = none ∨ ∃ os, x.origins = some os ∧ .other ∈ os) :
    x.to ∉ framed passed isOpen := fun hq => by
  have := (framed_fixed hq).2 x hx rfl
  rcases no with e | ⟨os, e, hm⟩
  · simp [Pass.fits, e] at this
  · simp only [Pass.fits, e, Option.any_some, List.all_eq_true] at this
    simpa using this _ hm

/-! ## A cell of a caller's frame stays -/

/-- Each activation's destinations are scopes of its callers. -/
def Sunk : List (List Nat) → Prop
  | [] => True
  | ds :: rest => (∀ d ∈ ds, d ≤ rest.length) ∧ Sunk rest

/-- What holds between the calls of a legal program: also, that no cell belongs to a scope that is not open. -/
structure Sound (st : State) : Prop where
  good : Good st
  sunk : Sunk st.dests
  within : ∀ p s ss, st.heap.cells p = some ⟨.frame s, ss⟩ → s ≤ st.scope

theorem empty_sound : Sound .empty := ⟨empty_good, trivial, fun p s ss h => by simp [State.empty, Heap.empty] at h⟩

variable {st st' a b c : State} {o : Op} {d : Nat} {h h' : Heap} {p r : Addr}

theorem Sunk.head (s : Sunk st.dests) : ∀ d ∈ st.dests.headD [], d ≤ st.scope := by
  intro d hd
  unfold State.scope
  cases h : st.dests with
  | nil => simp [h] at hd
  | cons ds rest =>
    rw [h] at s hd
    have := s.1 d hd
    simp only [List.length_cons]; omega

theorem step_dests (r : step st o = some st') : st'.dests =
    match o with | .enter ds => ds :: st.dests | .leave => st.dests.tail | _ => st.dests := by
  revert r
  cases o <;> simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  case read => rintro ⟨_, _, _, _, rfl⟩; rfl
  case alloc | static | frame | result | enter | leave => rintro rfl; rfl
  all_goals rintro ⟨_, _, rfl⟩; rfl

theorem step_sound (s : Sound st) (hl : legal st o = true) (r : step st o = some st') : Sound st' := by
  obtain ⟨st1, r1, g, k⟩ := step_ok s.good o hl
  rw [r] at r1; cases r1
  have ds := step_dests r
  have old : ∀ p t ss, st'.heap.cells p = some ⟨.frame t, ss⟩ → t ≤ st.scope := fun p t ss hp => by
    rcases k.cells p _ hp with ⟨⟨kd, s0⟩, hc, hk⟩ | ⟨_, hk⟩
    · cases kd <;> simp [Count.kind] at hk
      exact hk ▸ s.within p _ _ hc
    · cases o <;> simp [placed, Count.kind] at hk
      · omega
      · simp only [legal, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hl
        exact hk ▸ s.sunk.head _ hl.1
  refine ⟨g, ?_, fun p t ss hp => ?_⟩
  · rw [ds]
    cases o with
    | enter ds =>
      refine ⟨fun d hd => ?_, s.sunk⟩
      have := List.all_eq_true.mp hl d hd
      simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at this
      exact this.elim (fun e => Nat.le_of_eq e) (s.sunk.head d)
    | leave => cases h : st.dests with
      | nil => exact trivial
      | cons _ _ => have := s.sunk; rw [h] at this; exact this.2
    | _ => exact s.sunk
  · have := old p t ss hp
    unfold State.scope at *
    rw [ds]
    cases o with
    | leave =>
      cases r
      obtain ⟨hc, this⟩ := reset_get hp
      simp only [hc, inScope, State.scope] at this
      have := of_decide_eq_false this
      show t ≤ st.dests.tail.length
      simp only [List.length_tail]; omega
    | enter ds => simp only [List.length_cons]; omega
    | _ => exact this

/-- On a frame of a scope up to `d`, or static. -/
def Rests (d : Nat) (h : Heap) (p : Addr) : Prop := Immortal h p ∧ inScope (d + 1) (h.cells p) = false

theorem Rests.same (e : h'.cells p = h.cells p) (l : Rests d h p) : Rests d h' p := by
  simpa only [Rests, Immortal, e] using l

theorem Rests.of (e : ∀ q c, h.cells q = some c → c.count.kind ≠ .heap → h'.cells q = some c) (l : Rests d h p) :
    Rests d h' p :=
  have ⟨c, hc, hk⟩ := l.1; l.same ((e p c hc hk).trans hc.symm)

theorem Rests.less (e : Less h h') (l : Rests d h p) : Rests d h' p := l.of e.immortal
theorem Rests.but {q : Addr} (e : But q h h') (l : Rests d h p) : Rests d h' p := l.of e.immortal

/-- Every cell there is, is on a frame that is open. -/
theorem Sound.rests (s : Sound st) (hp : Immortal st.heap p) : Rests st.scope st.heap p := by
  refine ⟨hp, ?_⟩
  obtain ⟨⟨k, ss⟩, hc, _⟩ := hp
  cases k with
  | frame t => have := s.within p t ss hc; simp only [hc, inScope, decide_eq_false_iff_not]; omega
  | _ => simp [hc, inScope]

/-- And so is what it reaches (Rule MM4.2 as built). -/
theorem Rests.deep (v : Valid h rs) (l : Rests d h p) (hq : Held h [p] r) : Rests d h r := by
  induction hq with
  | root e => simp at e; exact e ▸ l
  | @field q r c _ hc hm ih =>
    refine ⟨ih.1.deep v.toExact hc hm, ?_⟩
    obtain ⟨⟨k, ss⟩, hd, hk⟩ := v.points _ _ hc _ hm
    have hi := ih.2
    obtain ⟨kc, sc⟩ := c
    rw [hc] at hi; rw [hd]
    cases kc <;> cases k <;> simp [inScope, Count.kind, Kind.mayPoint] at hi hk ⊢
    omega

/-- No legal call frees or moves it, but the end of its own activation. -/
theorem step_rests (s : Sound st) (hl : legal st o = true) (hd : o = .leave → d < st.dests.length)
    (r : step st o = some st') (l : Rests d st.heap p) : Rests d st'.heap p := by
  have fresh : p ≠ st.heap.next := Nat.ne_of_lt (l.1.old s.good.valid.toExact)
  have single : ∀ {q}, unique st.heap q = true → p ≠ q := fun hu e => by
    obtain ⟨c, hc, hk⟩ := l.1
    rw [e, unique_ok hu] at hc; cases hc; exact hk rfl
  revert r
  cases o <;> simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  case alloc | static | frame | result => rintro rfl; exact l.same (by simp [alloc, fresh])
  case enter => rintro rfl; exact l
  case leave =>
    rintro rfl
    have := hd rfl
    refine l.same ?_
    have hs := l.2
    simp only [reset, State.scope]
    obtain ⟨⟨k, ss⟩, hc, _⟩ := l.1
    rw [hc] at hs ⊢
    cases k <;> simp [inScope] at hs ⊢
    omega
  case read => rintro ⟨_, _, _, r, rfl⟩; exact l.less (dup_less r)
  case dup => rintro ⟨_, r, rfl⟩; exact l.less (dup_less r)
  case drop => rintro ⟨_, r, rfl⟩; exact l.less (drop_less r)
  case dropMoved => rintro ⟨_, r, rfl⟩; exact l.less (dropMoved_less r)
  case reuse =>
    rintro ⟨⟨_, _⟩, r, rfl⟩
    rcases reuse_less r with ⟨_, e⟩ | ⟨_, _, e⟩
    · exact l.less e
    · exact l.but e
  case reuseExcl q mask =>
    rintro ⟨h1, r, rfl⟩
    simp only [legal, Bool.and_eq_true] at hl
    have hu := unique_ok hl.2
    simp only [reuseExcl, hu] at r
    exact l.but (reclaim_except hu r)
  case allocAt q ss =>
    rintro ⟨h1, r, rfl⟩
    simp only [legal, Bool.and_eq_true] at hl
    have hu := hl.1.1.2
    simp only [allocAt, unique_ok hu] at r
    split at r <;> cases r
    exact l.same (put_other (single hu))
  case fill head path i v =>
    rintro ⟨h1, r, rfl⟩
    unfold fill at r
    split at r
    · next k ss hc =>
      split at r <;> cases r
      by_cases e : p = path.getLastD head
      · obtain ⟨⟨c, hc', hk⟩, hs⟩ := l
        rw [e] at hc' hs ⊢; rw [hc] at hc' hs; cases hc'
        refine ⟨⟨_, put_same, hk⟩, ?_⟩
        rw [put_same]; cases k <;> simp_all [inScope]
      · exact l.same (put_other e)
    · cases r

/-! ## Runs and calls -/

/-- Any legal calls of the whole program while an activation is open that found `d` others open: its own, those of the
    functions it calls, and `dup`s of parts of what somebody owns. `d` activations stay open. -/
inductive Runs (d : Nat) : State → State → Prop where
  | none {a : State} : Runs d a a
  | op {a b c : State} {o : Op} : Runs d a b → legal b o = true → (o = .leave → d < b.dests.length) →
      step b o = some c → Runs d a c
  | take {a b : State} {r : Addr} {h : Heap} : Runs d a b → Held b.heap b.roots r → dup b.heap r = some h →
      Runs d a ⟨h, r :: b.roots, b.dests⟩

theorem runs_ok (s : Sound a) (l : Runs d a b) : Sound b ∧ ∀ p, Rests d a.heap p → Rests d b.heap p := by
  induction l with
  | none => exact ⟨s, fun _ h => h⟩
  | op _ hl hd r ih => exact ⟨step_sound ih.1 hl r, fun p h => step_rests ih.1 hl hd r (ih.2 p h)⟩
  | take _ hh r ih =>
    obtain ⟨h1, r1, v1, s1⟩ := dup_ok ih.1.good.valid (held_live ih.1.good.valid hh)
    rw [r] at r1; cases r1
    refine ⟨⟨⟨v1, ih.1.good.written.shape s1, s1.shrinks.thins.acyclic ih.1.good.acyclic⟩, ih.1.sunk, ?_⟩,
      fun p h => (ih.2 p h).less (dup_less r)⟩
    intro p t ss hp
    obtain ⟨⟨k, ss'⟩, hc, _, hk⟩ := (dup_less r).cells p _ hp
    cases k <;> simp [Count.kind] at hk
    exact hk ▸ ih.1.within p _ _ hc

theorem runs_exec : ∀ (ops : List Op) {a : State}, exec a ops = some b → .leave ∉ ops → Runs d a b := by
  suffices ∀ (ops : List Op) {a b c : State}, Runs d a b → exec b ops = some c → .leave ∉ ops → Runs d a c from
    fun ops _ => this ops .none
  intro ops
  induction ops with
  | nil => intro a b c l r _; cases r; exact l
  | cons o ops ih =>
    intro a b c l r no
    simp only [exec] at r
    split at r
    · next hl =>
      obtain ⟨b1, r1, r2⟩ := Option.bind_eq_some_iff.mp r
      simp only [List.mem_cons, not_or] at no
      exact ih (.op l hl (fun e => absurd e.symm no.1) r1) r2 no.2
    · cases r

/-- What the compiler's origins of an argument say of its value `r`, given in the state `now` by a function that was
    itself called with `args` in `then_`: it is, or was read out of, a static cell or a cell of one of the origins. A
    part of a parameter may have been read at any time before. -/
def Comes (args : Nat → Option Addr) (then_ now : State) (os : List Origin) (r : Addr) : Prop :=
  (∃ s, Immortal now.heap s ∧ Held now.heap [s] r ∧ (.own ∈ os ∨ ∃ ss, now.heap.cells s = some ⟨.static, ss⟩)) ∨
  (∃ i s mid, .param i ∈ os ∧ args i = some s ∧ Runs then_.scope then_ mid ∧ Runs then_.scope mid now ∧
    Held mid.heap [s] r) ∨
  .other ∈ os

/-- The calls that a program may make: function, reference arguments, and the state at the call. -/
inductive Called (passed : List (Pass F)) (isOpen : F → Bool) : F → (Nat → Option Addr) → State → Prop where
  /-- From outside the direct calls: only an open function, with any arguments. -/
  | entry {f : F} {a : State} {args : Nat → Option Addr} : isOpen f = true → Sound a → Called passed isOpen f args a
  /-- A direct call, at any point of an activation of `f`. -/
  | call {f g : F} {a b : State} {args args' : Nat → Option Addr} : Called passed isOpen f args a → Runs a.scope a b →
      (∀ i r, args' i = some r → ∃ x ∈ passed, x.to = (g, i) ∧ x.caller = f ∧
        ∀ os, x.origins = some os → Comes args a b os r) →
      Called passed isOpen g args' b

omit [DecidableEq F] in
theorem Called.sound {f : F} {args : Nat → Option Addr} (k : Called passed isOpen f args st) : Sound st := by
  induction k with
  | entry _ s => exact s
  | call _ l _ ih => exact (runs_ok ih l).1

/-- **What the analysis says is so.** At every call of a function, a parameter that it found gets a cell of a frame that
    is open, or a static one, whatever the program did before. -/
theorem framed_lands {f : F} {args : Nat → Option Addr} {i : Nat} (k : Called passed isOpen f args st)
    (hq : (f, i) ∈ framed passed isOpen) (hp : args i = some p) : Immortal st.heap p := by
  induction k generalizing i p with
  | entry ho _ => rw [(framed_fixed hq).1] at ho; cases ho
  | @call f g a b args args' k l from_ ih =>
    obtain ⟨x, hx, ht, hc, comes⟩ := from_ i p hp
    have fits := (framed_fixed hq).2 x hx ht
    simp only [Pass.fits, Option.any_eq_true, List.all_eq_true, hc] at fits
    obtain ⟨os, ho, all⟩ := fits
    have sound := (runs_ok k.sound l).1
    rcases comes os ho with ⟨s, hs, hr, _⟩ | ⟨j, s, mid, hj, hs, l1, l2, hr⟩ | bad
    · exact frame_deep sound.good.valid hs hr
    · have m := runs_ok k.sound l1
      have rest := m.2 s (k.sound.rests (ih (by simpa using all _ hj) hs))
      exact ((runs_ok m.1 l2).2 p (rest.deep m.1.good.valid hr)).1
    · simpa using all _ bad

/-! ## What the rule adds -/

/-- `Consume.onFrames`: `jumps` takes away what a round of a loop would have to drop. -/
def onFrames (lent spare on : List (F × Nat)) (jumps : List (F × Nat) → List (F × Nat)) : List (F × Nat) :=
  jumps (lent ++ spare.filter on.contains)

/-- It adds only parameters that the function only reads and that surely are on a frame. -/
theorem onFrames_adds {lent spare on : List (F × Nat)} {jumps : List (F × Nat) → List (F × Nat)}
    (less : ∀ l, ∀ q ∈ jumps l, q ∈ l) (hq : q ∈ onFrames lent spare on jumps) (new : q ∉ lent) :
    q ∈ spare ∧ q ∈ on := by
  simpa [new] using less _ q hq

/-- **To borrow there costs nothing.** For a reader (`Borrow.lean`) of such a parameter, at any call: the owning code
    would have ended alike and left the heap as it is, so it frees no cell that the borrowing code holds longer. -/
theorem framed_free {A D V E : Type} {fn : A → Borrow.Walk A D V E} {data : Addr → D} {n : Nat} {arg : A} {f : F}
    {args : Nat → Option Addr} {i : Nat} (k : Called passed isOpen f args st)
    (hq : (f, i) ∈ framed passed isOpen) (hp : args i = some p) (own : p ∈ st.roots)
    (over : (owned fn data n arg p st.heap).1.over = true) :
    lent fn data st.heap n arg p = (owned fn data n arg p st.heap).1 ∧ (owned fn data n arg p st.heap).2 = st.heap := by
  have g : Good ⟨st.heap, p :: st.roots.erase p, []⟩ :=
    k.sound.good.congr fun q => (List.perm_cons_erase own).count_eq q
  exact ⟨(same_heap g over).1, frame_free g (framed_lands k hq hp) over⟩

/-- **Why a function that calls a `fip fn`, or grows a text, keeps its parameter.** To give on what it borrows it has to
    `dup` it first, and then the cell is not the only one's: what is given it may not write in place. -/
theorem lent_shared {ss : List Slot} {m : Nat} (hp : h.cells p = some ⟨.counted (m + 1), ss⟩) (r : dup h p = some h') :
    unique h' p = false := by
  simp only [dup, hp, Option.some.injEq] at r
  subst r; simp [unique, put_same]

/-! ## Examples -/

namespace Examples

/-- Functions of `compiler/src/test/fixed/modes/frame_lent.fixed`, and `under`, which `both` hands its parameter to. -/
inductive Name where
  | main | check | both | under
  deriving DecidableEq, Repr

def calls : List (Pass Name) :=
  [⟨(.check, 0), .main, some [.own]⟩, ⟨(.check, 0), .check, some [.param 0]⟩,
   ⟨(.both, 0), .main, some [.own]⟩, ⟨(.both, 0), .main, some [.other]⟩, ⟨(.both, 0), .both, some [.param 0]⟩,
   ⟨(.under, 0), .both, some [.param 0]⟩, ⟨(.under, 0), .main, some [.own]⟩]

/- `both` gets one tree on the heap, so it goes in the first round, and `under` because of it in the second. -/
example : framed calls (· == .main) = [(.check, 0), (.check, 0)] := by
  simp +decide [framed, fix, round, Pass.fits, calls]
example : round calls (calls.map (·.to)) = [(.check, 0), (.check, 0), (.under, 0), (.under, 0)] := by decide

/- *An open function is left out*, whatever the calls that are seen give it: who else calls it may give a heap cell. -/
example : framed calls (fun f => f == .main || f == .check) = [] := by
  simp +decide [framed, fix, round, Pass.fits, calls]
example : ∃ st, Called calls (fun f => f == .main || f == .check) .check (fun _ => some 4) st ∧
    ¬ Immortal st.heap 4 := by
  obtain ⟨st, r⟩ := Option.isSome_iff_exists.mp (show (exec .empty Borrow.Examples.heapTree).isSome by decide)
  refine ⟨st, .entry (by decide) (runs_ok (d := 0) empty_sound (runs_exec _ r (by decide))).1, ?_⟩
  have e : (exec .empty Borrow.Examples.heapTree).bind (fun st => st.heap.cells 4) =
      some ⟨.counted 1, [.ref 2, .ref 3]⟩ := by decide
  rw [r] at e
  rintro ⟨c, hc, hk⟩
  rw [show st.heap.cells 4 = _ from e] at hc; cases hc; exact hk rfl

/- *The hypotheses of `framed_lands` can be met*: `main` builds a tree on its frame and calls `check` with it. -/
example : ∃ st, Called calls (· == .main) .check (fun i => if i = 0 then some 4 else none) st ∧ Immortal st.heap 4 := by
  obtain ⟨st, r⟩ := Option.isSome_iff_exists.mp (show (exec .empty Borrow.Examples.frameTree).isSome by decide)
  have e : (exec .empty Borrow.Examples.frameTree).bind (fun st => st.heap.cells 4) =
      some ⟨.frame 1, [.ref 2, .ref 0]⟩ := by decide
  rw [r] at e
  have on : Immortal st.heap 4 := ⟨_, e, by decide⟩
  refine ⟨st, .call (.entry (f := .main) (args := fun _ => none) rfl empty_sound) (runs_exec _ r (by decide)) ?_, on⟩
  intro i r hr
  split at hr <;> cases hr
  next hi =>
    subst hi
    exact ⟨_, .head _, rfl, rfl, fun os ho => by cases ho; exact .inl ⟨4, on, .root (by simp), .inl (by simp)⟩⟩

end Examples

end Fixed.Memory.Runtime.Framed
