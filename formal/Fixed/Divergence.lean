/- Lanes whose elements may not end (`spec/quantities.md` Rule Q5.13.a.1), and data that holds a function of itself
   (`spec/type_system.md` Rule 7.4.n).

   `Parallel.lean` takes an element for a function of its index that ends. Here an element may be `none`: it runs for
   ever. In order it is reached only if everything before it returned. The join waits for each lane that has
   started, and a lane that started cannot be stopped from outside, so a fork ends only if all of its elements do. -/
namespace Fixed.Divergence

variable {α ε : Type}

/-- The loop, for `n` elements from `i`: `none` where it does not end. -/
def inOrder (f : Nat → Option (Except ε α)) : Nat → Nat → Option (Except ε (List α))
  | _, 0 => some (.ok [])
  | i, n + 1 => (f i).bind fun
    | .error e => some (.error e)
    | .ok v => (inOrder f (i + 1) n).map fun r => r.map (v :: ·)

/-- The same in lanes, where each element has started before the first abort is known: the worst case. -/
def inLanes (f : Nat → Option (Except ε α)) (i n : Nat) : Option (Except ε (List α)) :=
  if (List.range' i n).all fun k => (f k).isSome then inOrder f i n else none

/-- Lanes invent nothing: where the fork ends, it ends as the loop does. -/
theorem lanes_partial {f : Nat → Option (Except ε α)} {i n : Nat} {r} (h : inLanes f i n = some r) :
    inOrder f i n = some r := by
  unfold inLanes at h; split at h
  · exact h
  · cases h

/-- **Same end.** If each element ends, which a row without `Diverge` has to give, lanes are the loop. -/
theorem lanes_same {f : Nat → Option (Except ε α)} {i n : Nat} (h : ∀ k, (f k).isSome) :
    inLanes f i n = inOrder f i n := by simp [inLanes, h]

/-- Without that, lanes hide an abort: the loop fails at 0, and the fork never ends. -/
theorem lanes_hang (e : ε) : ∃ f : Nat → Option (Except ε α),
    inOrder f 0 2 = some (.error e) ∧ inLanes f 0 2 = none :=
  ⟨fun i => if i = 0 then some (.error e) else none, by simp [inOrder], by simp [inLanes, List.range'_succ]⟩

/-! ## Data that holds a function of itself

   `data Rec: R(f: Rec -> A)` gives a constructor and a pattern: `make` and `open`, with `open (make f) = f`.

   An effect whose operation gives a function that performs it, `fn ask -> (() -> A with Ask)`, gives the same two. `D`
   is then the handler of `Ask`: a function that performs `Ask` is a function of it, `D → A`; `make f` is the handler
   that resumes with `f`; and `open` is the operation. -/

/-- With such data each function `g` has a value that it leaves as it is, made without recursion. -/
theorem fixed_point {D : Type} (make : (D → α) → D) (opened : D → D → α) (h : ∀ f, opened (make f) = f)
    (g : α → α) : ∃ a, g a = a :=
  ⟨opened (make fun d => g (opened d d)) (make fun d => g (opened d d)), (congrFun (h fun d => g (opened d d)) _).symm⟩

/-- **So not all functions end.** `not` leaves no `bool` as it is. No such data exists where every function returns
    a value: a language that has it has functions that do not, whether or not one of them names itself. -/
theorem no_self_data {D : Type} (make : (D → Bool) → D) (opened : D → D → Bool)
    (h : ∀ f, opened (make f) = f) : False := by
  obtain ⟨b, hb⟩ := fixed_point make opened h not
  cases b <;> cases hb

/-- Data under the result of its function does no harm: it has an ordinary model, trees with a branch for each
    argument. So a rule needs to refuse, or to mark with `Diverge`, only data to the left of an arrow. -/
inductive Branching (A : Type) where
  | stop
  | more (f : A → Branching A)

def Branching.first {A : Type} (a : A) : Branching A → Nat
  | .stop => 0
  | .more f => (f a).first a + 1

end Fixed.Divergence
