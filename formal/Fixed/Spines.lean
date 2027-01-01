/- A `fold` of cells that the same function has just made, without the cells
   (`backend/Spines.scala`, `spec/compilation_model.md` Rule CM5.5).

   `Exp` is a small Core: cells, fields, branches on a tag, calls of functions and operations,
   which may fail and act on a world. A variable is a number that counts the `let`s since.
   `eval` runs it on values. `read` is the pass: it runs the same code on values of which some
   are cells in sight (`Sym.cell`), and leaves `Code`, which has the operations alone. It
   refuses where the code needs such a cell as a value.

   `read_eval`: what `read` leaves does what the code does, for all functions and any number of
   steps. `Code` has no constructor for a cell, so none is made. `fold_unfolds`: for the two
   loops of a derived `fold` and any list in sight, `read` does not refuse, and leaves the
   callbacks, the last cell's first.

   Not here: that the cells of the program are those of `Sym`, reference counts, and the limit
   on the code's size, past which the pass leaves the call as it is. -/

namespace Fixed.Spines

inductive Val where
  | num (n : Nat)
  | cell (tag : Nat) (fields : List Val)

inductive Exp where
  | ret (x : Nat)
  | con (tag : Nat) (fields : List Nat) (rest : Exp)
  | field (x i : Nat) (rest : Exp)
  /-- `zero` where the tag of `x` is 0, else `more`: the last case is the default. -/
  | switch (x : Nat) (zero more : Exp)
  | op (f : Nat) (args : List Nat) (rest : Exp)
  /-- Call `g`, whose value the function returns. -/
  | jump (g : Nat) (args : List Nat)

/-- What a run gives: a value or a failure with the world after it, no value (`stuck`), or `more`
    where its steps are at an end. -/
inductive Out (W : Type) where
  | done (v : Val) (w : W)
  | fail (e : Nat) (w : W)
  | stuck
  | more

abbrev Ops (W : Type) := Nat → List Val → W → Except Nat Val × W

def picks {α : Type} (env : List α) : List Nat → Option (List α)
  | [] => some []
  | x :: xs => match env[x]?, picks env xs with
    | some v, some vs => some (v :: vs)
    | _, _ => none

variable {W : Type} (ops : Ops W) (fns : Nat → Exp)

def eval : Nat → Exp → List Val → W → Out W
  | 0, _, _, _ => .more
  | _ + 1, .ret x, env, w => match env[x]? with
    | some v => .done v w
    | none => .stuck
  | n + 1, .con t fs b, env, w => match picks env fs with
    | some vs => eval n b (.cell t vs :: env) w
    | none => .stuck
  | n + 1, .field x i b, env, w => match env[x]? with
    | some (.cell _ vs) => match vs[i]? with
      | some v => eval n b (v :: env) w
      | none => .stuck
    | _ => .stuck
  | n + 1, .switch x z m, env, w => match env[x]? with
    | some (.cell 0 _) => eval n z env w
    | some (.cell (_ + 1) _) => eval n m env w
    | _ => .stuck
  | n + 1, .op f as b, env, w => match picks env as with
    | some vs => match ops f vs w with
      | (.ok v, w') => eval n b (v :: env) w'
      | (.error e, w') => .fail e w'
    | none => .stuck
  | n + 1, .jump g as, env, w => match picks env as with
    | some vs => eval n (fns g) vs w
    | none => .stuck

/-- A value of the pass: one of the program as it runs, or a cell in sight. -/
inductive Sym where
  | val (v : Val)
  | cell (tag : Nat) (fields : List Sym)

mutual
/-- The value that `s` stands for. -/
def Sym.whole : Sym → Val
  | .val v => v
  | .cell t fs => .cell t (Sym.wholes fs)
def Sym.wholes : List Sym → List Val
  | [] => []
  | s :: ss => s.whole :: Sym.wholes ss
end

/-- What the pass leaves. -/
inductive Code where
  | ret (v : Val)
  | op (f : Nat) (args : List Val) (rest : Val → Code)
  /-- The call is left whole: it needs a cell, or something of a value not in sight. -/
  | refused
  | stuck
  | more

/-- The values `ss`, if none is a cell in sight. -/
def plain : List Sym → Option (List Val)
  | [] => some []
  | .val v :: ss => (plain ss).map (v :: ·)
  | .cell _ _ :: _ => none

def read : Nat → Exp → List Sym → Code
  | 0, _, _ => .more
  | _ + 1, .ret x, env => match env[x]? with
    | some (.val v) => .ret v
    | some (.cell _ _) => .refused
    | none => .stuck
  | n + 1, .con t fs b, env => match picks env fs with
    | some ss => read n b (.cell t ss :: env)
    | none => .stuck
  | n + 1, .field x i b, env => match env[x]? with
    | some (.cell _ ss) => match ss[i]? with
      | some s => read n b (s :: env)
      | none => .stuck
    | some (.val _) => .refused
    | none => .stuck
  | n + 1, .switch x z m, env => match env[x]? with
    | some (.cell 0 _) => read n z env
    | some (.cell (_ + 1) _) => read n m env
    | some (.val _) => .refused
    | none => .stuck
  | n + 1, .op f as b, env => match picks env as with
    | some ss => match plain ss with
      | some vs => .op f vs fun v => read n b (.val v :: env)
      | none => .refused
    | none => .stuck
  | n + 1, .jump g as, env => match picks env as with
    | some ss => read n (fns g) ss
    | none => .stuck

/-- What code does, or none where a run of it comes to a call left whole. -/
def exec : Code → W → Option (Out W)
  | .ret v, w => some (.done v w)
  | .op f vs k, w => match ops f vs w with
    | (.ok v, w') => exec (k v) w'
    | (.error e, w') => some (.fail e w')
  | .refused, _ => none
  | .stuck, _ => some .stuck
  | .more, _ => some .more

theorem wholes_get (ss : List Sym) (i : Nat) : (Sym.wholes ss)[i]? = (ss[i]?).map Sym.whole := by
  induction ss generalizing i with
  | nil => simp [Sym.wholes]
  | cons s ss ih => cases i with
    | zero => simp [Sym.wholes]
    | succ i => simpa [Sym.wholes] using ih i

theorem wholes_picks (env : List Sym) (xs : List Nat) :
    picks (Sym.wholes env) xs = (picks env xs).map Sym.wholes := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [picks, wholes_get, ih]
    cases env[x]? <;> cases picks env xs <;> rfl

theorem plain_wholes : ∀ {ss : List Sym} {vs : List Val}, plain ss = some vs → Sym.wholes ss = vs
  | [], _, h => by cases h; rfl
  | .val v :: ss, _, h => by
    simp only [plain, Option.map_eq_some_iff] at h
    obtain ⟨us, hu, rfl⟩ := h
    simp [Sym.wholes, Sym.whole, plain_wholes hu]
  | .cell _ _ :: _, _, h => by cases h

/-- What the pass leaves does what the code does: the same operations on the same values in the
    same order, the same failure at the same place, and the same value. -/
theorem read_eval : ∀ (n : Nat) (e : Exp) (env : List Sym) (w : W) (o : Out W),
    exec ops (read fns n e env) w = some o → eval ops fns n e (Sym.wholes env) w = o := by
  intro n
  induction n with
  | zero => intro e env w o h; cases h; rfl
  | succ n ih =>
    intro e env w o h
    cases e with
    | ret x =>
      simp only [read] at h
      simp only [eval, wholes_get]
      split at h <;> simp_all [exec, Sym.whole]
    | con t fs b =>
      simp only [read] at h
      simp only [eval, wholes_picks]
      split at h
      · rename_i ss hs
        simpa [hs, Sym.wholes, Sym.whole] using ih b _ w o h
      · simp_all [exec]
    | field x i b =>
      simp only [read] at h
      simp only [eval, wholes_get]
      split at h
      · rename_i t ss hx
        simp only [hx, Option.map_some, Sym.whole, wholes_get]
        split at h
        · rename_i s hs
          simpa [hs, Sym.wholes] using ih b _ w o h
        · simp_all [exec]
      · cases h
      · simp_all [exec]
    | switch x z m =>
      simp only [read] at h
      simp only [eval, wholes_get]
      split at h
      · rename_i hx; simpa [hx, Sym.whole] using ih z _ w o h
      · rename_i hx; simpa [hx, Sym.whole] using ih m _ w o h
      · cases h
      · simp_all [exec]
    | op f as b =>
      simp only [read] at h
      simp only [eval, wholes_picks]
      split at h
      · rename_i ss hs
        split at h
        · rename_i vs hv
          simp only [hs, Option.map_some, plain_wholes hv]
          simp only [exec] at h
          split at h
          · rename_i hr
            simpa [hr, Sym.wholes, Sym.whole] using ih b _ _ o h
          · rename_i hr; simp_all
        · cases h
      · simp_all [exec]
    | jump g as =>
      simp only [read] at h
      simp only [eval, wholes_picks]
      split at h
      · rename_i ss hs; simpa [hs] using ih (fns g) _ w o h
      · simp_all [exec]

/-! ### The loops of a derived `fold` -/

/-- `foldDown(x, rev)` (0) and `foldUp(rev, acc)` (1), as `Generated.foldDown` builds them for data
    with an empty variant 0 and a variant 1 with an element and the rest. Operation 0 is the
    callback of the empty variant, and 1 that of the other. -/
def loops : Nat → Exp
  | 0 => .switch 0
      (.op 0 [] (.jump 1 [2, 0]))
      (.field 0 0 (.field 1 1 (.con 1 [1, 3] (.jump 0 [1, 0]))))
  | _ => .switch 0
      (.ret 1)
      (.field 0 0 (.field 1 1 (.op 1 [1, 3] (.jump 1 [1, 0]))))

/-- The cells of a list, with `last` for its end. -/
def spine (last : Sym) : List Val → Sym
  | [] => last
  | v :: vs => .cell 1 [.val v, spine last vs]

def empty : Sym := .cell 0 []

/-- The callback of each cell of `rev` in turn, given what came of the one before. -/
def ups : List Val → Val → Code
  | [], acc => .ret acc
  | v :: rev, acc => .op 1 [v, acc] (ups rev)

theorem up_unfolds : ∀ (rev : List Val) (acc : Val) (k : Nat),
    read loops (5 * rev.length + 2 + k) (loops 1) [spine empty rev, .val acc] = ups rev acc
  | [], acc, k => by
    rw [show 5 * ([] : List Val).length + 2 + k = k + 2 by simp; omega]
    rfl
  | v :: rev, acc, k => by
    rw [show 5 * (v :: rev).length + 2 + k = (5 * rev.length + 2 + k) + 5 by simp; omega]
    show Code.op 1 [v, acc] (fun a => read loops (5 * rev.length + 2 + k) (loops 1) [spine empty rev, .val a]) = _
    simp only [up_unfolds rev _ k, ups]

theorem down_unfolds : ∀ (vs rev : List Val) (k : Nat),
    read loops (10 * vs.length + 5 * rev.length + 5 + k) (loops 0) [spine empty vs, spine empty rev] =
      .op 0 [] (ups (vs.reverse ++ rev))
  | [], rev, k => by
    rw [show 10 * ([] : List Val).length + 5 * rev.length + 5 + k = (5 * rev.length + 2 + k) + 3 by simp; omega]
    show Code.op 0 [] (fun a => read loops (5 * rev.length + 2 + k) (loops 1) [spine empty rev, .val a]) = _
    simp only [up_unfolds rev _ k, List.reverse_nil, List.nil_append]
  | v :: vs, rev, k => by
    rw [show 10 * (v :: vs).length + 5 * rev.length + 5 + k =
      (10 * vs.length + 5 * (v :: rev).length + 5 + k) + 5 by simp; omega]
    show read loops (10 * vs.length + 5 * (v :: rev).length + 5 + k) (loops 0)
      [spine empty vs, spine empty (v :: rev)] = _
    rw [down_unfolds vs (v :: rev) k]
    simp

/-- A list in sight leaves its callbacks alone, the empty variant's first and then from the last
    cell to the first, with neither the cells nor the reversed ones. -/
theorem fold_unfolds (vs : List Val) (k : Nat) :
    read loops (10 * vs.length + 5 + k) (loops 0) [spine empty vs, empty] = .op 0 [] (ups vs.reverse) := by
  simpa [spine] using down_unfolds vs [] k

/-- The recursive definition of the fold (`spec/type_system.md` Rule 7.4.a). -/
def folded : List Val → W → Except Nat Val × W
  | [], w => ops 0 [] w
  | v :: vs, w => match folded vs w with
    | (.ok a, w') => ops 1 [v, a] w'
    | r => r

def Out.of : Except Nat Val × W → Out W
  | (.ok v, w) => .done v w
  | (.error e, w) => .fail e w

theorem exec_ups_snoc (v : Val) : ∀ (rev : List Val) (acc : Val) (w : W),
    exec ops (ups (rev ++ [v]) acc) w = match exec ops (ups rev acc) w with
      | some (.done a w') => some (Out.of (ops 1 [v, a] w'))
      | r => r
  | [], acc, w => by
    simp only [List.nil_append, ups, exec]
    rcases ops 1 [v, acc] w with ⟨_ | _, _⟩ <;> rfl
  | u :: rev, acc, w => by
    simp only [List.cons_append, ups, exec]
    rcases ops 1 [u, acc] w with ⟨_ | a, w'⟩
    · rfl
    · exact exec_ups_snoc v rev a w'

theorem exec_folded : ∀ (vs : List Val) (w : W),
    exec ops (.op 0 [] (ups vs.reverse)) w = some (Out.of (folded ops vs w))
  | [], w => by
    simp only [List.reverse_nil, ups, exec, folded]
    rcases ops 0 [] w with ⟨_ | _, _⟩ <;> rfl
  | v :: vs, w => by
    have ih := exec_folded vs w
    simp only [List.reverse_cons, exec, folded] at ih ⊢
    rcases h : ops 0 [] w with ⟨e | a, w'⟩
    · simp only [h] at ih
      rcases hf : folded ops vs w with ⟨_ | _, _⟩ <;> simp_all [Out.of]
    · simp only [h] at ih ⊢
      rw [exec_ups_snoc, ih]
      rcases folded ops vs w with ⟨_ | _, _⟩ <;> rfl

/-- The loops and what is left of them both give the fold of the recursive definition. -/
theorem fold_correct (vs : List Val) (k : Nat) (w : W) :
    eval ops loops (10 * vs.length + 5 + k) (loops 0) [(spine empty vs).whole, .cell 0 []] w =
        Out.of (folded ops vs w) ∧
      exec ops (read loops (10 * vs.length + 5 + k) (loops 0) [spine empty vs, empty]) w =
        some (Out.of (folded ops vs w)) := by
  have h : exec ops (read loops (10 * vs.length + 5 + k) (loops 0) [spine empty vs, empty]) w =
      some (Out.of (folded ops vs w)) := by rw [fold_unfolds, exec_folded]
  exact ⟨read_eval ops loops _ _ _ w _ h, h⟩

/-- A list whose end is not in sight is left whole. -/
theorem part_refused (v w : Val) (k : Nat) :
    read loops (6 + k) (loops 0) [spine (.val w) [v], empty] = .refused := by
  rw [show 6 + k = k + 6 by omega]; rfl

end Fixed.Spines
