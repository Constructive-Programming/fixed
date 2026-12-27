import Fixed.Layout

/- Values passed by the address of their words (`spec/compilation_model.md` Rule CM3.9). Modelled before it is built.

   Generic code cannot hold a value of several words in variables of its own, as it does not know how many. It holds the
   address of storage with the words. Here a small language of first-order functions has two meanings: `run`, in which a
   variable is a value, and `runAt`, in which it is an address, a result is written where the caller says, and a loop
   uses its storage again in every round. `address_ok`: they agree, and a call changes nothing of its caller's but the
   place of the result. -/
namespace Fixed.Address

open Fixed.Layout (copied copied_other copied_apart)

variable {α : Type}

/-- Functions, whose variables below `params` are its parameters. -/
inductive Code (α : Type) where
  /-- `let x = (ys…)`: the words of the `ys`, one after the other. -/
  | make (x : Nat) (ys : List Nat) (rest : Code α)
  /-- `let x = y.field`: `k` words of `y` from word `o` on. -/
  | part (x y o k : Nat) (rest : Code α)
  | call (x g : Nat) (ys : List Nat) (rest : Code α)
  | test (y : Nat) (p : List α → Bool) (yes no : Code α)
  /-- The result is `(ys…)`, or that of a call. -/
  | give (ys : List Nat)
  | pass (g : Nat) (ys : List Nat)
  /-- A call of the function itself in tail position: a jump to its start. -/
  | jump (ys : List Nat)

structure Fn (α : Type) where
  params : Nat
  vars : Nat
  code : Code α

/-- What `Lower` gives: a variable is bound once, is no operand of its own binding, and is used after it. `known` are the
    variables bound so far. -/
def Code.Ok (P : Nat → Fn α) (f : Fn α) (known : List Nat) : Code α → Prop
  | .make x ys c => f.params ≤ x ∧ x < f.vars ∧ x ∉ known ∧ (∀ y ∈ ys, y ∈ known) ∧ c.Ok P f (x :: known)
  | .part x y _ _ c => f.params ≤ x ∧ x < f.vars ∧ x ∉ known ∧ y ∈ known ∧ c.Ok P f (x :: known)
  | .call x g ys c => f.params ≤ x ∧ x < f.vars ∧ x ∉ known ∧ (∀ y ∈ ys, y ∈ known) ∧ ys.length = (P g).params ∧
      c.Ok P f (x :: known)
  | .test y _ a b => y ∈ known ∧ a.Ok P f known ∧ b.Ok P f known
  | .give ys => ∀ y ∈ ys, y ∈ known
  | .pass g ys => (∀ y ∈ ys, y ∈ known) ∧ ys.length = (P g).params
  | .jump ys => (∀ y ∈ ys, y ∈ known) ∧ ys.length = f.params

def Fn.Ok (P : Nat → Fn α) (f : Fn α) : Prop := f.params ≤ f.vars ∧ f.code.Ok P f (List.range f.params)

def set {β : Type} (m : Nat → β) (i : Nat) (b : β) : Nat → β := fun j => if j = i then b else m j

/-! ## By value -/

def body (again : Nat → List (List α) → Option (List α)) (g : Nat) : Code α → (Nat → List α) → Option (List α)
  | .make x ys c, e => body again g c (set e x (ys.flatMap e))
  | .part x y o k c, e => body again g c (set e x (((e y).drop o).take k))
  | .call x h ys c, e => (again h (ys.map e)).bind fun v => body again g c (set e x v)
  | .test y p a b, e => if p (e y) then body again g a e else body again g b e
  | .give ys, e => some (ys.flatMap e)
  | .pass h ys, e => again h (ys.map e)
  | .jump ys, e => again g (ys.map e)

/-- The result of function `g`, or none where `fuel` calls and rounds were not enough. -/
def run (P : Nat → Fn α) : Nat → Nat → List (List α) → Option (List α)
  | 0, _, _ => none
  | fuel + 1, g, vs => body (run P fuel) g (P g).code fun i => vs.getD i []

/-! ## By address -/

/-- The storages, each with the words written to it. -/
abbrev Mem (α : Type) := Nat → List α

/-- A value of several fields is written field by field, while its operands are still read. -/
def build (m : Mem α) (d : Nat) (as : List Nat) : Mem α := as.foldl (fun m a => set m d (m d ++ m a)) (set m d [])

/-- Where the variables are: a parameter where the caller says, any other in the activation, which starts at `base`. -/
def place (n base : Nat) (args : List Nat) (y : Nat) : Nat := if y < n then args.getD y 0 else base + y

/-- The arguments of a jump, written to the second storage of each parameter and then to the first. -/
def jumped (f : Fn α) (base : Nat) (sources : List Nat) (m : Mem α) : Mem α :=
  copied ((List.range f.params).map fun i => (base + i, base + f.vars + i))
    (copied ((List.range f.params).map fun i => (base + f.vars + i, sources.getD i 0)) m)

def bodyAt (again : Nat → Nat → List Nat → Nat → Mem α → Option (Mem α)) (f : Fn α) (g dest base : Nat) (at' : Nat → Nat) :
    Code α → Mem α → Option (Mem α)
  | .make x ys c, m => bodyAt again f g dest base at' c (build m (at' x) (ys.map at'))
  | .part x y o k c, m => bodyAt again f g dest base at' c (set m (at' x) (((m (at' y)).drop o).take k))
  | .call x h ys c, m =>
    (again h (at' x) (ys.map at') (base + 2 * f.vars) m).bind fun m => bodyAt again f g dest base at' c m
  | .test y p a b, m => if p (m (at' y)) then bodyAt again f g dest base at' a m else bodyAt again f g dest base at' b m
  | .give ys, m => some (build m dest (ys.map at'))
  | .pass h ys, m => again h dest (ys.map at') (base + 2 * f.vars) m
  | .jump ys, m => again g dest ((List.range f.params).map (base + ·)) base (jumped f base (ys.map at') m)

/-- Function `g` with its result at `dest`, its arguments at `args` and its activation from `base` on. A round of a loop
    has the activation of the round before. -/
def runAt (P : Nat → Fn α) : Nat → Nat → Nat → List Nat → Nat → Mem α → Option (Mem α)
  | 0, _, _, _, _, _ => none
  | fuel + 1, g, dest, args, base, m =>
    bodyAt (runAt P fuel) (P g) g dest base (place (P g).params base args) (P g).code m

/-! ## They agree -/

theorem getD_at {β : Type} {l : List β} {i : Nat} {d : β} (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD, h]

theorem flatMap_same {β γ : Type} {f g : β → List γ} : ∀ {l : List β}, (∀ y ∈ l, f y = g y) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | y :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h y (by simp), flatMap_same fun z hz => h z (by simp [hz])]

theorem build_apart {d : Nat} {as : List Nat} (m : Mem α) (apart : d ∉ as) : build m d as = set m d (as.flatMap m) := by
  suffices h : ∀ (as : List Nat) (w : List α), d ∉ as →
      as.foldl (fun m a => set m d (m d ++ m a)) (set m d w) = set m d (w ++ as.flatMap m) by
    simpa [build] using h as [] apart
  intro as
  induction as with
  | nil => simp
  | cons a as ih =>
    intro w ap
    simp only [List.mem_cons, not_or] at ap
    have : set (set m d w) d (set m d w d ++ set m d w a) = set m d (w ++ m a) := by
      funext j
      simp only [set, ite_true]
      split
      · rw [ite_eq_right (Ne.symm ap.1)]
      · rfl
    rw [List.foldl_cons, this, ih _ ap.2, List.flatMap_cons, List.append_assoc]

/-- Why the result needs a place of its own: `x = (b, a)` written over `a` reads `a` after it is gone. -/
theorem over_argument_wrong : build (fun i => [i]) 0 [1, 0] 0 = [1, 1] ∧ build (fun i => [i]) 2 [1, 0] 2 = [1, 0] := by
  decide

/-- The storages `m` after a call: `v` at `dest`, and nothing else changed below `base`. -/
def Done (m : Mem α) (dest base : Nat) (v : Option (List α)) (m' : Option (Mem α)) : Prop :=
  match v, m' with
  | none, none => True
  | some v, some m' => m' dest = v ∧ ∀ i, i < base → i ≠ dest → m' i = m i
  | _, _ => False

theorem jumped_ok {f : Fn α} {base : Nat} {sources : List Nat} {m : Mem α} (le : f.params ≤ f.vars)
    (own : ∀ i, i < f.params → sources.getD i 0 < base + f.vars) :
    (∀ i, i < f.params → jumped f base sources m (base + i) = m (sources.getD i 0)) ∧
    ∀ i, i < base → jumped f base sources m i = m i := by
  constructor
  · intro i hi
    have mem := List.mem_range.mpr hi
    unfold jumped
    rw [copied_apart (base + ·) (base + f.vars + ·) (fun _ _ => by simp) List.nodup_range (fun a b ha _ => by
      have := List.mem_range.mp ha; omega) i mem]
    exact copied_apart (base + f.vars + ·) (sources.getD · 0) (fun _ _ => by simp) List.nodup_range (fun a b _ hb => by
      have := own b (List.mem_range.mp hb); omega) i mem
  · intro i hi
    unfold jumped
    rw [copied_other (by simp only [List.mem_map]; rintro _ ⟨j, _, rfl⟩; simp; omega),
      copied_other (by simp only [List.mem_map]; rintro _ ⟨j, _, rfl⟩; simp; omega)]

/-- **A call by address is a call by value.** The arguments are anywhere outside the function's own variables, but for its
    parameters, where a jump leaves them; the result has a place of its own. -/
theorem address_ok {P : Nat → Fn α} (ok : ∀ g, (P g).Ok P) : ∀ (fuel g dest base : Nat) (args : List Nat) (m : Mem α),
    args.length = (P g).params → (∀ a ∈ args, a < base + (P g).params ∧ a ≠ dest) → dest < base →
    Done m dest base (run P fuel g (args.map m)) (runAt P fuel g dest args base m)
  | 0, _, _, _, _, _, _, _, _ => by simp [run, runAt, Done]
  | fuel + 1, g, dest, base, args, m₀, len, apart, out => by
    have ih := address_ok ok fuel
    obtain ⟨le, good⟩ := ok g
    -- `at'` of a known variable is below the activation's second half, and is neither `dest` nor another local.
    have param : ∀ {y}, y < (P g).params → place (P g).params base args y ∈ args := by
      intro y hy
      simp only [place, hy, ite_true]
      rw [getD_at (by omega)]
      exact List.getElem_mem _
    have near : ∀ {y}, y < (P g).vars → place (P g).params base args y < base + (P g).vars := by
      intro y hy
      by_cases h : y < (P g).params
      · have := (apart _ (param h)).1; omega
      · simp only [place, h, ite_false]; omega
    have notDest : ∀ {y}, place (P g).params base args y ≠ dest := by
      intro y
      by_cases h : y < (P g).params
      · exact (apart _ (param h)).2
      · simp only [place, h, ite_false]; omega
    have own : ∀ {x}, (P g).params ≤ x → place (P g).params base args x = base + x := by
      intro x hx
      simp only [place]
      rw [ite_eq_right (by omega)]
    have other : ∀ {x y}, (P g).params ≤ x → y ≠ x →
        place (P g).params base args y ≠ place (P g).params base args x := by
      intro x y hx ne
      rw [own hx]
      by_cases h : y < (P g).params
      · have := (apart _ (param h)).1; omega
      · rw [own (by omega)]; omega
    suffices h : ∀ (c : Code α) (known : List Nat) (e : Nat → List α) (m : Mem α), c.Ok P (P g) known →
        (∀ y ∈ known, y < (P g).vars ∧ m (place (P g).params base args y) = e y) →
        (∀ i, i < base → m i = m₀ i) →
        Done m₀ dest base (body (run P fuel) g c e)
          (bodyAt (runAt P fuel) (P g) g dest base (place (P g).params base args) c m) by
      refine h _ (List.range (P g).params) _ m₀ good (fun y hy => ?_) fun _ _ => rfl
      have hy := List.mem_range.mp hy
      refine ⟨by omega, ?_⟩
      simp only [place, hy, ite_true]
      rw [getD_at (by omega), getD_at (by simp; omega), List.getElem_map]
    intro c
    induction c with
    | make x ys c hc =>
      intro known e m ⟨hx, lt, new, use, good⟩ same keep
      have val : (ys.map (place (P g).params base args)).flatMap m = ys.flatMap e := by
        rw [List.flatMap_map]
        exact flatMap_same fun y hy => (same y (use y hy)).2
      simp only [body, bodyAt]
      rw [build_apart _ (by
        simp only [List.mem_map]
        rintro ⟨y, hy, e'⟩
        exact other hx (fun h => new (h ▸ use y hy)) e'), val]
      refine hc _ _ _ good (fun y hy => ?_) fun i hi => ?_
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨lt, by simp [set]⟩
        · have ne : y ≠ x := fun h => new (h ▸ hy)
          exact ⟨(same y hy).1, by simp [set, ne, other hx ne, (same y hy).2]⟩
      · rw [set, own hx, ite_eq_right (by omega), keep i hi]
    | part x y o k c hc =>
      intro known e m ⟨hx, lt, new, use, good⟩ same keep
      simp only [body, bodyAt, (same y use).2]
      refine hc _ _ _ good (fun y hy => ?_) fun i hi => ?_
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨lt, by simp [set]⟩
        · have ne : y ≠ x := fun h => new (h ▸ hy)
          exact ⟨(same y hy).1, by simp [set, ne, other hx ne, (same y hy).2]⟩
      · rw [set, own hx, ite_eq_right (by omega), keep i hi]
    | call x h ys c hc =>
      intro known e m ⟨hx, lt, new, use, num, good⟩ same keep
      have val : (ys.map (place (P g).params base args)).map m = ys.map e := by
        rw [List.map_map]
        exact List.map_congr_left fun y hy => (same y (use y hy)).2
      have done := ih h (place (P g).params base args x) (base + 2 * (P g).vars) (ys.map (place (P g).params base args)) m
        (by simpa using num) (by
          simp only [List.mem_map]
          rintro _ ⟨y, hy, rfl⟩
          have := near (same y (use y hy)).1
          exact ⟨by omega, other hx fun h => new (h ▸ use y hy)⟩) (by rw [own hx]; omega)
      rw [val] at done
      simp only [body, bodyAt]
      revert done
      cases run P fuel h (ys.map e) <;> cases runAt P fuel h _ _ _ m <;> intro done <;> simp only [Done] at done
      · simp [Done]
      · rename_i v m'
        obtain ⟨res, rest⟩ := done
        refine hc _ _ _ good (fun y hy => ?_) fun i hi => ?_
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨lt, by simp [set, res]⟩
          · have ne : y ≠ x := fun h => new (h ▸ hy)
            have := near (same y hy).1
            exact ⟨(same y hy).1, by rw [rest _ (by omega) (other hx ne), (same y hy).2]; simp [set, ne]⟩
        · rw [rest i (by omega) (by rw [own hx]; omega), keep i hi]
    | test y p a b ha hb =>
      intro known e m ⟨use, ga, gb⟩ same keep
      simp only [body, bodyAt, (same y use).2]
      split
      · exact ha _ _ _ ga same keep
      · exact hb _ _ _ gb same keep
    | give ys =>
      intro known e m use same keep
      have val : (ys.map (place (P g).params base args)).flatMap m = ys.flatMap e := by
        rw [List.flatMap_map]
        exact flatMap_same fun y hy => (same y (use y hy)).2
      simp only [body, bodyAt, Done]
      rw [build_apart _ (by simp only [List.mem_map]; rintro ⟨y, _, e'⟩; exact notDest e'), val]
      exact ⟨by simp [set], fun i hi ne => by simp [set, ne, keep i hi]⟩
    | pass h ys =>
      intro known e m ⟨use, num⟩ same keep
      have val : (ys.map (place (P g).params base args)).map m = ys.map e := by
        rw [List.map_map]
        exact List.map_congr_left fun y hy => (same y (use y hy)).2
      have done := ih h dest (base + 2 * (P g).vars) (ys.map (place (P g).params base args)) m
        (by simpa using num) (by
          simp only [List.mem_map]
          rintro _ ⟨y, hy, rfl⟩
          have := near (same y (use y hy)).1
          exact ⟨by omega, notDest⟩) (by omega)
      rw [val] at done
      simp only [body, bodyAt]
      revert done
      cases run P fuel h (ys.map e) <;> cases runAt P fuel h _ _ _ m <;> intro done <;> simp only [Done] at done ⊢
      exact ⟨done.1, fun i hi ne => by rw [done.2 i (by omega) ne, keep i hi]⟩
    | jump ys =>
      intro known e m ⟨use, num⟩ same keep
      obtain ⟨moved, still⟩ := jumped_ok (m := m) (base := base) (sources := ys.map (place (P g).params base args)) le (by
        intro i hi
        rw [getD_at (by simp; omega), List.getElem_map]
        exact near (same _ (use _ (List.getElem_mem _))).1)
      have val : ((List.range (P g).params).map (base + ·)).map (jumped (P g) base (ys.map (place (P g).params base args)) m) =
          ys.map e := by
        apply List.ext_getElem (by simp [num])
        intro i h₁ h₂
        simp only [List.length_map, List.length_range] at h₁ h₂
        simp only [List.getElem_map, List.getElem_range]
        rw [moved i h₁, getD_at (by simp; omega), List.getElem_map]
        exact (same _ (use _ (List.getElem_mem _))).2
      have done := ih g dest base ((List.range (P g).params).map (base + ·))
        (jumped (P g) base (ys.map (place (P g).params base args)) m) (by simp) (by
          simp only [List.mem_map, List.mem_range]
          rintro _ ⟨i, hi, rfl⟩
          exact ⟨by omega, by omega⟩) out
      rw [val] at done
      simp only [body, bodyAt]
      revert done
      cases run P fuel g (ys.map e) <;> cases runAt P fuel g _ _ _ _ <;> intro done <;> simp only [Done] at done ⊢
      exact ⟨done.1, fun i hi ne => by rw [done.2 i hi ne, still i hi, keep i hi]⟩

/-! ## Example: a loop that swaps two values of three words, three times -/

def swap : Fn Nat where
  params := 3
  vars := 4
  code := .test 2 (·.isEmpty) (.give [0, 1]) (.part 3 2 1 9 (.jump [1, 0, 3]))

example : swap.Ok fun _ => swap := by
  simp [Fn.Ok, swap, Code.Ok, List.range, List.range.loop]
example : (runAt (fun _ => swap) 5 0 3 [0, 1, 2] 4 fun i => [[1, 2, 3], [4, 5, 6], [0, 0, 0]].getD i []).map (· 3) =
    some [4, 5, 6, 1, 2, 3] := by decide

end Fixed.Address
