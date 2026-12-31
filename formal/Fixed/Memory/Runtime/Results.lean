import Fixed.Memory.Runtime.Borrow

/- Borrowed results: a function that gives back a part of what it borrows, and no count of it
   (docs/plans/parallel-lanes.md, "Borrowed results"; decided, not built). Today the result of a function is owned, so
   one that returns an element of an array duplicates it, and its caller drops it. Here the caller goes on with a
   reference that it does not own, as it does with a field that it reads itself (Rule PR5.4.b).

   `Lends` is the check of the compiler: which functions may do so. It asks nothing of a call but whether the callee is
   one of the set `S`, so any set that passes will do, the greatest one too, and a function that calls itself may be in
   it. `run_fine`: what such a function gives back is a part of its arguments or a constant, and no code that goes on
   with such a result reads a freed cell. `run_kept`: it is the same result whatever the counts are, and in lanes.

   This is about the model. That `Rc.scala` places its counts so is not in it. -/
namespace Fixed.Memory.Runtime.Results

open Borrow (Kept Reads Does Outer Whole)

/-! ## Code that hands on references -/

/-- A function's body from some point on, its counts left out. A variable is a number: first the arguments, then
    whatever is bound, in order. `A`: the arguments that are no references, a position in an array among them, and the
    function called. `D`: what a cell holds besides references. A step that goes on with a result gets `some` value, or
    `none` where it is a reference, which is then the next variable. -/
inductive Code (A D V E : Type) where
  | ret (v : V)
  /-- Returns the reference `x`. -/
  | give (x : Nat)
  | fail (e : E)
  /-- A static cell. -/
  | const (q : Addr) (k : Code A D V E)
  /-- A reference that the function owns: a cell it made, or a result that is not borrowed. -/
  | own (q : Addr) (k : Code A D V E)
  | look (x : Nat) (k : D → Code A D V E)
  /-- Reference `i` of the cell `x`: a field, or an element. -/
  | part (x i : Nat) (k : Code A D V E)
  | call (xs : List Nat) (a : A) (k : Option V → Code A D V E)
  /-- The result of a branch. `lend`: whether what goes on borrows it. -/
  | bind (lend : Bool) (b : Code A D V E) (k : Option V → Code A D V E)

inductive End (V E : Type) where
  | value (v : V)
  | ref (q : Addr)
  | abort (e : E)
  | timeout
  /-- A freed cell was read. -/
  | freed
  /-- A variable or a field that is none: no question of memory. -/
  | unbound
  deriving DecidableEq, Repr

variable {A D V E : Type}

/-- What follows a call or a branch. -/
def andThen (r : End V E) (k : Option V → List Addr → End V E) (env : List Addr) : End V E :=
  match r with
  | .value v => k (some v) env
  | .ref q => k none (env ++ [q])
  | r => r

/-- The arguments of a call. -/
def args (env : List Addr) : List Nat → Option (List Addr)
  | [] => some []
  | x :: xs => env[x]?.bind fun p => (args env xs).map (p :: ·)

def runIn (data : Addr → D) (h : Heap) (call : A → List Addr → End V E) : Code A D V E → List Addr → End V E
  | .ret v, _ => .value v
  | .give x, env => match env[x]? with
    | none => .unbound
    | some p => .ref p
  | .fail e, _ => .abort e
  | .const q k, env | .own q k, env => runIn data h call k (env ++ [q])
  | .look x k, env => match env[x]? with
    | none => .unbound
    | some p => match h.cells p with
      | none => .freed
      | some _ => runIn data h call (k (data p)) env
  | .part x i k, env => match env[x]? with
    | none => .unbound
    | some p => match h.cells p with
      | none => .freed
      | some c => match (targets c.slots)[i]? with
        | none => .unbound
        | some q => runIn data h call k (env ++ [q])
  | .call xs a k, env => match args env xs with
    | none => .unbound
    | some ps => andThen (call a ps) (fun v => runIn data h call (k v)) env
  | .bind _ b k, env => andThen (runIn data h call b env) (fun v => runIn data h call (k v)) env

/-- `run n a ps`: how the function `fn a` ends, given `ps`, in at most `n` nested calls. -/
def run (fn : A → Code A D V E) (data : Addr → D) (h : Heap) : Nat → A → List Addr → End V E
  | 0, _, _ => .timeout
  | n + 1, a, ps => runIn data h (run fn data h n) (fn a) ps

/-! ## The check -/

/-- `Lends must known c`: where `must`, each reference that `c` returns is a part of an argument or a constant. `known`:
    the variables that surely are, by their number. `rs`: all that the function and its callers own; `cs`: constants;
    `S`: the functions whose results are borrowed; `arity`: how many references each takes. -/
def Lends (rs cs : List Addr) (S : A → Bool) (arity : A → Nat) : Bool → List Bool → Code A D V E → Prop
  | _, _, .ret _ | _, _, .fail _ => True
  | must, known, .give x => must = true → known[x]? = some true
  | must, known, .const q k => q ∈ cs ∧ Lends rs cs S arity must (known ++ [true]) k
  | must, known, .own q k => q ∈ rs ∧ Lends rs cs S arity must (known ++ [false]) k
  | must, known, .look _ k => ∀ d, Lends rs cs S arity must known (k d)
  | must, known, .part x _ k => Lends rs cs S arity must (known ++ [known[x]?.getD false]) k
  | must, known, .call xs a k => xs.length = arity a ∧ (∀ v, Lends rs cs S arity must known (k (some v))) ∧
      Lends rs cs S arity must (known ++ [S a && xs.all (known[·]?.getD false)]) (k none)
  | must, known, .bind lend b k => Lends rs cs S arity lend known b ∧
      (∀ v, Lends rs cs S arity must known (k (some v))) ∧ Lends rs cs S arity must (known ++ [lend]) (k none)

/-- The program passes: each function of `S` lends its result, and the others are asked nothing about theirs. -/
def Passes (rs cs : List Addr) (S : A → Bool) (arity : A → Nat) (fn : A → Code A D V E) : Prop :=
  ∀ a, Lends rs cs S arity (S a) (List.replicate (arity a) true) (fn a)

/-! ## What is given back -/

variable {fn : A → Code A D V E} {data : Addr → D} {S : A → Bool} {arity : A → Nat} {h h' h0 : Heap} {a : A}
  {p q : Addr} {ps rs cs env : List Addr} {known : List Bool} {n : Nat}

theorem args_ok : ∀ {xs : List Nat} {ps : List Addr}, args env xs = some ps →
    ps.length = xs.length ∧ ∀ q ∈ ps, ∃ x ∈ xs, env[x]? = some q
  | [], _, r => by cases r; simp
  | x :: xs, _, r => by
    simp only [args, Option.bind_eq_some_iff, Option.map_eq_some_iff] at r
    obtain ⟨p, hp, ps, r, rfl⟩ := r
    obtain ⟨len, all⟩ := args_ok r
    refine ⟨by simp [len], fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨x, by simp, hp⟩
    · obtain ⟨y, hy, e⟩ := all q hq; exact ⟨y, by simp [hy], e⟩

theorem through {rs' : List Addr} (all : ∀ p ∈ rs', Held h rs p) (hq : Held h rs' q) : Held h rs q := by
  induction hq with
  | root hp => exact all _ hp
  | field _ hc hm ih => exact .field ih hc hm

/-- The variables: each is a part of something that is owned, and each known one of `base`. -/
structure Vars (h : Heap) (rs base : List Addr) (known : List Bool) (env : List Addr) : Prop where
  length : known.length = env.length
  held : ∀ (x : Nat) (p : Addr), env[x]? = some p → Held h rs p ∧ (known[x]? = some true → Held h base p)

theorem Vars.snoc {base : List Addr} {b : Bool} (e : Vars h rs base known env) (hq : Held h rs q)
    (hb : b = true → Held h base q) : Vars h rs base (known ++ [b]) (env ++ [q]) where
  length := by simp [e.length]
  held x p hp := by
    rcases Nat.lt_trichotomy x env.length with lt | rfl | gt
    · rw [List.getElem?_append_left lt] at hp
      rw [List.getElem?_append_left (e.length ▸ lt)]
      exact e.held x p hp
    · rw [List.getElem?_append_right (Nat.le_refl _)] at hp
      rw [← e.length, List.getElem?_append_right (Nat.le_refl _)]
      simp at hp ⊢; subst hp; exact ⟨hq, hb⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at hp; cases hp

/-- What is asked of an end: no freed cell was read, and a reference is a part of what is owned, and of `base` where it
    is lent. -/
def Fine (h : Heap) (rs base : List Addr) (lent : Bool) (r : End V E) : Prop :=
  r ≠ .freed ∧ ∀ q, r = .ref q → Held h rs q ∧ (lent = true → Held h base q)

theorem andThen_fine {base : List Addr} {lent must : Bool} {r : End V E} {k : Option V → List Addr → End V E}
    (e : Vars h rs base known env) (hr : Fine h rs base lent r) (hv : ∀ v, Fine h rs base must (k (some v) env))
    (hk : ∀ env, Vars h rs base (known ++ [lent]) env → Fine h rs base must (k none env)) :
    Fine h rs base must (andThen r k env) := by
  cases r with
  | value v => exact hv v
  | ref q => exact hk _ (e.snoc (hr.2 q rfl).1 (hr.2 q rfl).2)
  | freed => exact absurd rfl hr.1
  | _ => exact ⟨by simp [andThen], by simp [andThen]⟩

/-- What a body may take for granted of the calls it makes. -/
def Calls (h : Heap) (rs cs : List Addr) (S : A → Bool) (arity : A → Nat) (call : A → List Addr → End V E) : Prop :=
  ∀ a qs, qs.length = arity a → (∀ q ∈ qs, Held h rs q) → Fine h rs (cs ++ qs) (S a) (call a qs)

/-- The result of a callee that lends is known where each argument is. -/
theorem Calls.args {call : A → List Addr → End V E} {xs : List Nat} {qs : List Addr} (hc : Calls h rs cs S arity call)
    (e : Vars h rs (cs ++ ps) known env) (r : args env xs = some qs) (len : xs.length = arity a) :
    Fine h rs (cs ++ ps) (S a && xs.all (known[·]?.getD false)) (call a qs) := by
  obtain ⟨len', arg⟩ := args_ok r
  obtain ⟨h1, h2⟩ := hc a qs (len'.trans len) fun q hq => by obtain ⟨x, _, hx⟩ := arg q hq; exact (e.held x q hx).1
  refine ⟨h1, fun q hq => ⟨(h2 q hq).1, fun hl => ?_⟩⟩
  simp only [Bool.and_eq_true, List.all_eq_true] at hl
  refine through (fun p hp => ?_) ((h2 q hq).2 hl.1)
  rcases List.mem_append.mp hp with hp | hp
  · exact .root (List.mem_append_left _ hp)
  · obtain ⟨x, hx, hp⟩ := arg p hp
    refine (e.held x p hp).2 ?_
    have := hl.2 x hx
    cases hk : known[x]? <;> simp [hk] at this ⊢; exact this

theorem runIn_fine {call : A → List Addr → End V E} (all : ∀ q, Held h rs q → ∃ c, h.cells q = some c)
    (sub : ∀ q ∈ cs, q ∈ rs) (hc : Calls h rs cs S arity call) :
    ∀ (c : Code A D V E) (must : Bool) (known : List Bool) (env : List Addr), Lends rs cs S arity must known c →
      Vars h rs (cs ++ ps) known env → Fine h rs (cs ++ ps) must (runIn data h call c env)
  | .ret v, _, _, _, _, _ | .fail v, _, _, _, _, _ => ⟨by simp [runIn], by simp [runIn]⟩
  | .give x, must, known, env, l, e => by
    simp only [runIn]
    split
    · exact ⟨by simp, by simp⟩
    · next p hp =>
      exact ⟨by simp, fun q hq => by cases hq; exact ⟨(e.held x _ hp).1, fun m => (e.held x _ hp).2 (l m)⟩⟩
  | .const q k, must, known, env, l, e =>
    runIn_fine all sub hc k must _ _ l.2 (e.snoc (.root (sub q l.1)) fun _ => .root (List.mem_append_left _ l.1))
  | .own q k, must, known, env, l, e => runIn_fine all sub hc k must _ _ l.2 (e.snoc (.root l.1) (by simp))
  | .look x k, must, known, env, l, e => by
    simp only [runIn]
    split
    · exact ⟨by simp, by simp⟩
    · next p hp =>
      obtain ⟨c, hcell⟩ := all p (e.held x p hp).1
      rw [hcell]
      exact runIn_fine all sub hc (k (data p)) must known env (l _) e
  | .part x i k, must, known, env, l, e => by
    simp only [runIn]
    split
    · exact ⟨by simp, by simp⟩
    · next p hp =>
      obtain ⟨c, hcell⟩ := all p (e.held x p hp).1
      rw [hcell]
      dsimp only
      split
      · exact ⟨by simp, by simp⟩
      · next q hq =>
        have hm := List.mem_of_getElem? hq
        refine runIn_fine all sub hc k must _ _ l (e.snoc (.field (e.held x p hp).1 hcell hm) fun hk => ?_)
        refine .field ((e.held x p hp).2 ?_) hcell hm
        cases hx : known[x]? <;> simp [hx] at hk ⊢; exact hk
  | .call xs a k, must, known, env, l, e => by
    simp only [runIn]
    split
    · exact ⟨by simp, by simp⟩
    · next qs hqs =>
      exact andThen_fine e (hc.args e hqs l.1)
        (fun v => runIn_fine all sub hc (k (some v)) must known env (l.2.1 v) e)
        fun env' e' => runIn_fine all sub hc (k none) must _ env' l.2.2 e'
  | .bind lend b k, must, known, env, l, e =>
    andThen_fine e (runIn_fine all sub hc b lend known env l.1 e)
      (fun v => runIn_fine all sub hc (k (some v)) must known env (l.2.1 v) e)
      fun env' e' => runIn_fine all sub hc (k none) must _ env' l.2.2 e'

/-- **A borrowed result is a part of an argument, or a constant.** `rs`: what the function and its callers own, all of it
    there while the call runs. The code reads no freed cell, its own calls with borrowed results included. Nothing is
    asked of the class of a cell: the value may lie on the heap, on a frame, or be static. -/
theorem run_fine (pass : Passes rs cs S arity fn) (all : ∀ q, Held h rs q → ∃ c, h.cells q = some c)
    (sub : ∀ q ∈ cs, q ∈ rs) : ∀ n, Calls h rs cs S arity (run fn data h n)
  | 0, _, _, _, _ => ⟨by simp [run], by simp [run]⟩
  | n + 1, a, ps, len, hp => runIn_fine all sub (run_fine pass all sub n) (fn a) (S a) _ ps (pass a)
      ⟨by simp [len], fun x p hx => ⟨hp p (List.mem_of_getElem? hx),
        fun _ => .root (List.mem_append_right _ (List.mem_of_getElem? hx))⟩⟩

/-- **So it lives as long as they do**: as long as someone owns what the arguments are parts of. -/
theorem result_live (pass : Passes rs cs S arity fn) (v : Valid h rs) (sub : ∀ q ∈ cs, q ∈ rs) (len : ps.length = arity a)
    (hp : ∀ p ∈ ps, Held h rs p) (r : run fn data h n a ps = .ref q) :
    Held h rs q ∧ (S a = true → Held h (cs ++ ps) q) ∧ ∃ c, h.cells q = some c :=
  have ⟨h1, h2⟩ := (run_fine pass (fun _ => held_live v) sub n a ps len hp).2 q r
  ⟨h1, h2, held_live v h1⟩

/-! ## The same result, whatever the counts are -/

theorem runIn_kept {call call' : A → List Addr → End V E} (kept : Kept rs h h') (sub : ∀ q ∈ cs, q ∈ rs)
    (hc : Calls h rs cs S arity call)
    (same : ∀ a qs, qs.length = arity a → (∀ q ∈ qs, Held h rs q) → call' a qs = call a qs) :
    ∀ (c : Code A D V E) (must : Bool) (known : List Bool) (env : List Addr), Lends rs cs S arity must known c →
      Vars h rs (cs ++ ps) known env → runIn data h' call' c env = runIn data h call c env := by
  have all : ∀ q, Held h rs q → ∃ c, h.cells q = some c := fun q hq => (kept q hq).elim fun c h => ⟨c, h.choose_spec.1⟩
  have next : ∀ {must lent known env r} {k k' : Option V → List Addr → End V E}, Vars h rs (cs ++ ps) known env →
      Fine h rs (cs ++ ps) lent r → (∀ v, k' (some v) env = k (some v) env) →
      (∀ env, Vars h rs (cs ++ ps) (known ++ [lent]) env → k' none env = k none env) →
      (must : Bool) = must → andThen r k' env = andThen r k env := fun {_ _ _ _ r _ _} e hr hv hk _ => by
    cases r with
    | value v => exact hv v
    | ref q => exact hk _ (e.snoc (hr.2 q rfl).1 (hr.2 q rfl).2)
    | _ => rfl
  intro c
  induction c with
  | ret | give | fail => intros; rfl
  | const q k ih =>
    intro must known env l e
    exact ih must _ _ l.2 (e.snoc (.root (sub q l.1)) fun _ => .root (List.mem_append_left _ l.1))
  | own q k ih =>
    intro must known env l e
    exact ih must _ _ l.2 (e.snoc (.root l.1) (by simp))
  | look x k ih =>
    intro must known env l e
    simp only [runIn]
    split
    · rfl
    · next p hp =>
      obtain ⟨c, c', h1, h2, _⟩ := kept p (e.held x p hp).1
      rw [h1, h2]
      exact ih _ must known env (l _) e
  | part x i k ih =>
    intro must known env l e
    simp only [runIn]
    split
    · rfl
    · next p hp =>
      obtain ⟨c, c', h1, h2, hs, _⟩ := kept p (e.held x p hp).1
      rw [h1, h2]
      dsimp only
      rw [hs]
      split
      · rfl
      · next q hq =>
        have hm := List.mem_of_getElem? hq
        refine ih must _ _ l (e.snoc (.field (e.held x p hp).1 h1 hm) fun hk => ?_)
        refine .field ((e.held x p hp).2 ?_) h1 hm
        cases hx : known[x]? <;> simp [hx] at hk ⊢; exact hk
  | call xs a k ih =>
    intro must known env l e
    simp only [runIn]
    split
    · rfl
    · next qs hqs =>
      obtain ⟨len, arg⟩ := args_ok hqs
      rw [same a qs (len.trans l.1) fun q hq => by obtain ⟨x, _, hx⟩ := arg q hq; exact (e.held x q hx).1]
      exact next (must := must) e (hc.args e hqs l.1) (fun v => ih _ must known env (l.2.1 v) e)
        (fun env' e' => ih _ must _ env' l.2.2 e') rfl
  | bind lend b k ihb ih =>
    intro must known env l e
    simp only [runIn]
    rw [ihb lend known env l.1 e]
    exact next (must := must) e (runIn_fine all sub hc b lend known env l.1 e)
      (fun v => ih _ must known env (l.2.1 v) e) (fun env' e' => ih _ must _ env' l.2.2 e') rfl

/-- **The same result in any heap that keeps what is owned**: with other counts, with cells that others have made or freed
    in the meantime. -/
theorem run_kept (pass : Passes rs cs S arity fn) (kept : Kept rs h h') (sub : ∀ q ∈ cs, q ∈ rs) :
    ∀ n a ps, ps.length = arity a → (∀ p ∈ ps, Held h rs p) → run fn data h' n a ps = run fn data h n a ps
  | 0, _, _, _, _ => rfl
  | n + 1, a, ps, len, hp =>
    have all : ∀ q, Held h rs q → ∃ c, h.cells q = some c := fun q hq =>
      (kept q hq).elim fun c h => ⟨c, h.choose_spec.1⟩
    runIn_kept kept sub (run_fine pass all sub n) (run_kept pass kept sub n) (fn a) (S a) _ ps (pass a)
      ⟨by simp [len], fun x p hx => ⟨hp p (List.mem_of_getElem? hx),
        fun _ => .root (List.mem_append_right _ (List.mem_of_getElem? hx))⟩⟩

/-! ## The caller -/

/-- **A caller that keeps the result makes the reference itself**, while it still has what the result is a part of. -/
theorem take_ok {ds : List (List Nat)} (g : Good ⟨h, rs, ds⟩) (hq : Held h rs q) :
    ∃ h1, dup h q = some h1 ∧ Good ⟨h1, q :: rs, ds⟩ ∧ Kept rs h h1 := by
  obtain ⟨h1, r, v, s⟩ := dup_ok g.valid (held_live g.valid hq)
  exact ⟨h1, r, ⟨v, g.written.shape s, s.shrinks.thins.acyclic g.acyclic⟩,
    Borrow.kept_of (own := [q]) v fun p c' _ hc => (Borrow.dup_less r).cells p c' hc⟩

/-- After that it may give up the value: the result stays. -/
theorem take_drop {ds : List (List Nat)} (g : Good ⟨h, p :: rs, ds⟩) (hq : Held h (p :: rs) q) :
    ∃ h1 h2, dup h q = some h1 ∧ drop h1 p = some h2 ∧ Good ⟨h2, q :: rs, ds⟩ := by
  obtain ⟨h1, r1, g1, _⟩ := take_ok g hq
  have g1 : Good ⟨h1, p :: q :: rs, ds⟩ := g1.congr fun a => by simp only [List.count_cons]; omega
  obtain ⟨h2, r2, g2⟩ := Borrow.dropAll_ok [p] g1
  exact ⟨h1, h2, r1, by simpa [Borrow.dropAll] using r2, g2⟩

/-- **A caller that only reads the result needs no count of it.** Today the callee duplicates it and the caller drops it.
    What is read in between is the same without the two, and so is the heap after them. -/
theorem read_same {ds : List (List Nat)} (pass : Passes rs cs S arity fn) (g : Good ⟨h, rs, ds⟩) (hq : Held h rs q)
    (sub : ∀ q ∈ cs, q ∈ rs) (len : ps.length = arity a) (hp : ∀ p ∈ ps, Held h rs p) :
    ∃ h1, dup h q = some h1 ∧ run fn data h1 n a ps = run fn data h n a ps ∧ drop h1 q = some h := by
  obtain ⟨h1, r, _, k⟩ := take_ok g hq
  exact ⟨h1, r, run_kept pass k sub n a ps len hp, by simpa [r] using part_lend g.valid hq⟩

/-- **A function that also builds may lend its result.** What it finds in the borrowed value at some point of its run, after
    whatever it has made, rebuilt or dropped of its own, is there when it returns, with nothing of its own left. -/
theorem builds_lend {depth : Nat} {st st' : State} (w : Whole h0 rs) (out : Outer h0 rs depth) (s : Reads rs depth h0 st)
    (d : Does rs depth st st') (hq : Held st.heap rs q) :
    Held h0 rs q ∧ Held st'.heap rs q ∧ ∃ c, st'.heap.cells q = some c :=
  have hq := s.kept.back hq
  have k := (Borrow.builds_ok w out s d).kept
  have ⟨_, c, _, hc, _⟩ := k q hq
  ⟨hq, k.held hq, c, hc⟩

/-! ## Lanes -/

variable {f : Fork} {ts : List Addr}

/-- What lanes share does not change while they run. `ts`: constants. -/
theorem fork_kept (k : f.Ok) (im : ∀ p ∈ ts, Immortal f.before p) :
    Kept (ts ++ f.base.erase f.out) f.before f.heap := fun q hq => by
  have v : Valid f.before (f.out :: (ts ++ f.base.erase f.out)) := (k.was.valid.lend im).congr fun a => by
    have := (List.perm_cons_erase k.mem).count_eq a
    simp only [List.count_append, List.count_cons] at *; omega
  obtain ⟨ss, one⟩ := k.one
  have ne : q ≠ f.out := by rintro rfl; exact Borrow.alone_unlent (own := [f.out]) v (by simp) one hq
  obtain ⟨c, hc⟩ := held_live v (hq.mono fun _ => List.mem_cons_of_mem _)
  exact ⟨c, c, hc, (k.kept q (v.toExact.fresh q c hc) ne).trans hc, rfl, rfl⟩

/-- **A lane may call what lends its result**, at any moment and whatever the other lanes do: it gets what the parent
    would have got before the fork, and the call changes no count. -/
theorem lane_same (pass : Passes (ts ++ f.base.erase f.out) cs S arity fn) (k : f.Ok)
    (im : ∀ p ∈ ts, Immortal f.before p) (sub : ∀ q ∈ cs, q ∈ ts ++ f.base.erase f.out) (len : ps.length = arity a)
    (hp : ∀ p ∈ ps, Held f.before (ts ++ f.base.erase f.out) p) :
    run fn data f.heap n a ps = run fn data f.before n a ps := run_kept pass (fork_kept k im) sub n a ps len hp

/-- **A lane may give the parent such a result.** The parent makes the one reference that it needs after the join, however
    many of the parts the lanes looked at. -/
theorem join_take {ds : List (List Nat)} (k : f.Ok) (im : ∀ p ∈ ts, Immortal f.before p)
    (hq : Held f.before (ts ++ f.base.erase f.out) q) :
    ∃ h, dup f.heap q = some h ∧ Good ⟨h, q :: (f.join ds).roots, ds⟩ := by
  have g := (Fork.join_good (ds := ds) k).1
  obtain ⟨_, c, _, hc, _⟩ := fork_kept k im q hq
  obtain ⟨h1, r, v, s⟩ := dup_ok g.valid ⟨c, hc⟩
  exact ⟨h1, r, v, g.written.shape s, s.shrinks.thins.acyclic g.acyclic⟩

/-! ## Examples, and what breaks without each hypothesis -/

namespace Examples

open Borrow.Examples (heapOf)

/-- An array of strings, whose lengths `size` gives. -/
def words : Heap := heapOf [.alloc [.word], .alloc [.word], .alloc [.word], .alloc [.word],
  .alloc [.ref 0, .ref 1, .ref 2, .ref 3]]
def size (p : Addr) : Nat := [3, 8, 5, 8].getD p 4

inductive Name where
  /-- `$element(a, i)`: `if i < a.size(): the element else: fail`. -/
  | element (i : Nat)
  | length
  /-- `longer(x, y)`: the longer of two, the first of two as long: associative. -/
  | longer
  /-- The sum of the lengths, and the longest one, of `n` elements from `i` on, in halves. -/
  | total (i n : Nat)
  | longest (i n : Nat)
  /-- `search(a, best)`: the longest of `best` and of `n` elements from `i` on, in order. What it has so far is lent to it
      too, by itself in the round before. -/
  | search (i n : Nat)
  /-- Makes a cell of its own, 9 say, and returns it. -/
  | fresh

def lends : Name → Bool
  | .element _ | .longer | .longest _ _ | .search _ _ => true
  | _ => false

def takes : Name → Nat
  | .longer | .search _ _ => 2
  | _ => 1

/-- Goes on with a result that is a reference. -/
def ref (k : Code Name Nat Nat Unit) : Option Nat → Code Name Nat Nat Unit
  | none => k
  | some _ => .fail ()

def code : Name → Code Name Nat Nat Unit
  | .element i => .bind true (.look 0 fun n => if i < n then .part 0 i (.give 1) else .fail ()) (ref (.give 1))
  | .length => .look 0 fun n => .ret n
  | .longer => .look 0 fun a => .look 1 fun b => if b ≤ a then .give 0 else .give 1
  | .total i n =>
    if n ≤ 1 then .call [0] (.element i) (ref (.call [1] .length fun v => .ret (v.getD 0)))
    else .call [0] (.total i (n / 2)) fun a => .call [0] (.total (i + n / 2) (n - n / 2)) fun b =>
      .ret (a.getD 0 + b.getD 0)
  | .longest i n =>
    if n ≤ 1 then .call [0] (.element i) (ref (.give 1))
    else .call [0] (.longest i (n / 2)) <| ref <| .call [0] (.longest (i + n / 2) (n - n / 2)) <| ref <|
      .call [1, 2] .longer <| ref <| .give 3
  | .search _ 0 => .give 1
  | .search i (n + 1) => .call [0] (.element i) <| ref <| .call [1, 2] .longer <| ref <|
      .call [0, 3] (.search (i + 1) n) <| ref <| .give 4
  | .fresh => .own 9 (.give 1)

example : run code size words 9 (.total 0 4) [4] = .value 24 := by decide
example : run code size words 9 (.longest 0 4) [4] = .ref 1 := by decide
/-- Two runs of the search, each from what the search starts with, and the longer of their results: `Reduce.call_pick`. -/
example : run code size words 9 (.search 0 4) [4, 0] = .ref 1 ∧ run code size words 9 (.search 0 2) [4, 0] = .ref 1 ∧
    run code size words 9 (.search 2 2) [4, 0] = .ref 3 ∧ run code size words 9 .longer [1, 3] = .ref 1 := by decide
example : run code size words 9 (.element 7) [4] = .abort () := by decide

/-- The check finds what may be borrowed, in functions that call themselves too. -/
theorem code_passes (own : 9 ∈ rs) : Passes rs [] lends takes code := by
  intro a
  cases a with
  | element i =>
    refine ⟨fun d => ?_, fun v => ?_, ?_⟩
    · show Lends _ _ _ _ _ _ (if i < d then _ else _)
      split <;> simp [Lends, takes]
    all_goals simp [Lends, takes, lends, ref]
  | length => intro d; trivial
  | longer =>
    intro a b
    show Lends _ _ _ _ _ _ (if b ≤ a then _ else _)
    split <;> simp [Lends, takes, lends]
  | total i n => show Lends _ _ _ _ _ _ (if n ≤ 1 then _ else _); split <;> simp [Lends, takes, ref]
  | longest i n =>
    show Lends _ _ _ _ _ _ (if n ≤ 1 then _ else _)
    split <;> simp [Lends, takes, lends, ref]
  | search i n => cases n <;> simp [code, Lends, takes, lends, ref]
  | fresh => exact ⟨own, by simp [Lends, lends]⟩

/- *A function that returns what it owns is no such function.* The check refuses it: when it drops what it owns, as a
   function does whose result is not counted, its caller has a freed cell. -/
example : ¬ Lends (A := Name) (D := Nat) (V := Nat) (E := Unit) [9] [] lends takes true [true] (.own 9 (.give 1)) := by
  simp [Lends]
example : (exec .empty [.alloc [.word], .drop 0]).map (fun st => run code size st.heap 9 .length [0]) = some .freed := by
  decide

/- *Nor is one that returns a part of an owned argument of its callee.* `known` follows the arguments. -/
example : ¬ Lends (D := Nat) (V := Nat) (E := Unit) [9] [] lends takes true [true]
    (.own 9 (.call [1] (.element 0) (ref (.give 2)))) := by simp [Lends, lends, ref]

/- *The caller keeps the value as long as it uses the result.* After its drop, the result is freed; a reference made
   before it is not. -/
example : ((drop words 4).map fun h => run code size h 9 .length [1]) = some .freed := by decide
example : ((dup words 1).bind (drop · 4)).map (fun h => run code size h 9 .length [1]) = some (.value 8) := by decide

/- *Only the parent makes the reference.* The rule for lanes refuses a `dup` of what the lane does not own. -/
example : laneLegal 0 words ⟨[], [], [[]], []⟩ (.op (.dup 1)) = false := by decide

end Examples

end Fixed.Memory.Runtime.Results
