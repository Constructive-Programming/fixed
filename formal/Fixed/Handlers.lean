/- Which handlers resumed code finds (`spec/effects.md` Rules E7.4 and E7.8).

   Compiled code finds a handler in a register, the list of the current handlers, and not by a search
   of the stack. A continuation takes a part of the stack with it, and may be resumed on another
   stack, under other handlers. The rule is that of dynamic scope: an operation goes to the nearest
   handler on the stack where it runs now.

   A handler whose clause may resume elsewhere is a *border*: inside it the register starts anew, and a
   lookup that ends at the border goes on in the register as it was outside, which each `resume` sets.
   So what a continuation saves says nothing of the handlers outside of its border, and
   `finds_nearest` holds for every program. With a register that is saved whole and restored it does
   not: `whole_is_wrong`.

   Modelled: the stack, the register, calls, `handle`, a clause that suspends, any number of resumes
   of what it got, wherever they are, and code that runs with the handlers of an older frame: a clause
   run in place, and a function value with the handlers of a row variable.
   Not modelled: values (`Continuation.lean` has the machine with them, whose `captureK` searches the
   stack), reference counts, and how a chain with the handlers of a row variable is found again. -/
namespace Fixed.Handlers

/-- An installed handler: its effect, and whether it is a border. `id` tells apart two of one effect. -/
structure Handler where
  effect : Nat
  id : Nat
  border : Bool
  deriving DecidableEq, Repr

/-- The register: the handlers installed since the innermost border, that of the border included. -/
abbrev Reg := List Handler

/-- A frame of the stack with the register as it was below it, which its return restores. -/
inductive Frame where
  | call (below : Reg)
  | handle (h : Handler) (below : Reg)
  /-- The code above runs with the handlers of the stack below. `part` is what lies between in the
      machine's stack, and `inner` its register, for when that code returns. -/
  | older (part : List Frame) (inner below : Reg)

def Frame.saved : Frame → Reg
  | .call r | .handle _ r | .older _ _ r => r

/-- The handlers that the code on `stack` has by the rule, nearest first. -/
def nearest : List Frame → List Handler
  | [] => []
  | .handle h _ :: s => h :: nearest s
  | _ :: s => nearest s

/-- What a lookup goes on with after the register: the register outside of each border. -/
def outside : List Frame → List Handler
  | [] => []
  | .handle h r :: s => if h.border then r ++ outside s else outside s
  | _ :: s => outside s

/-- The register after `h` is installed. -/
def installed (h : Handler) (now : Reg) : Reg := if h.border then [h] else h :: now

/-- The register belongs to the stack, and so does each one that a frame restores. -/
inductive Fits : List Frame → Reg → Prop where
  | empty : Fits [] []
  | call : Fits s r → Fits (.call r :: s) r
  | handle : Fits s r → Fits (.handle h r :: s) (installed h r)
  | older : Fits (part ++ s) inner → Fits s r → Fits (.older part inner r :: s) r

/-- **The register finds the nearest handler.** -/
theorem Fits.finds (f : Fits s now) : now ++ outside s = nearest s := by
  induction f with
  | empty => rfl
  | call _ ih => exact ih
  | older _ _ _ ih => exact ih
  | @handle s r h _ ih =>
    cases hb : h.border <;> simp [installed, outside, nearest, hb, ih]

/-- What lies below a frame has the register that the frame restores. -/
theorem Fits.rest : ∀ {pre : List Frame} {now}, Fits (pre ++ f :: s) now → Fits s f.saved
  | [], _, g => by cases g <;> assumption
  | _ :: _, _, g => by cases g <;> exact Fits.rest ‹_›

theorem Fits.part {part : List Frame} (g : Fits (.older part inner r :: s) now) : Fits (part ++ s) inner := by
  cases g; assumption

/-- **A continuation fits wherever it is resumed.** What a clause got from its handler `h` fits on any
    other stack: at a border under any handlers, at a handler that is none where the register is the
    one that it was installed under. -/
theorem Fits.moved {pre rest rest' : List Frame} (f : Fits s now) (e : s = pre ++ .handle h r :: rest) (g : Fits rest' r')
    (same : h.border = false → r' = r) : Fits (pre ++ .handle h r' :: rest') now := by
  induction f generalizing pre with
  | empty => simp at e
  | call _ ih =>
    cases pre with
    | nil => simp at e
    | cons p pre => obtain ⟨rfl, rfl⟩ := List.cons.inj e; exact .call (ih rfl)
  | @handle s r₀ h₀ f ih =>
    cases pre with
    | nil =>
      obtain ⟨hf, rfl⟩ := List.cons.inj e
      cases hf
      have : installed h r = installed h r' := by
        cases hb : h.border with
        | true => simp [installed, hb]
        | false => rw [same hb]
      rw [this]; exact .handle g
    | cons p pre => obtain ⟨rfl, rfl⟩ := List.cons.inj e; exact .handle (ih rfl)
  | @older part s inner r₀ _ _ ihp ihs =>
    cases pre with
    | nil => simp at e
    | cons p pre =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      refine .older ?_ (ihs rfl)
      have := ihp (pre := part ++ pre) (by simp)
      simpa using this

/-- A continuation: the frames above its handler, the handler, the register under which it was
    installed, and the register at the operation. -/
structure Suspended where
  frames : List Frame
  handler : Handler
  under : Reg
  now : Reg

structure State where
  stack : List Frame
  now : Reg
  /-- Every continuation that a clause got. They are values, so any code may resume any of them. -/
  held : List Suspended

/-- What compiled code does. The register changes only by what the code has at hand: itself, and what
    the frames and the continuations hold. -/
inductive Step : State → State → Prop where
  | call : Step ⟨s, now, ks⟩ ⟨.call now :: s, now, ks⟩
  | install (h : Handler) : Step ⟨s, now, ks⟩ ⟨.handle h now :: s, installed h now, ks⟩
  | leaveCall : Step ⟨.call r :: s, now, ks⟩ ⟨s, r, ks⟩
  | leaveHandle : Step ⟨.handle h r :: s, now, ks⟩ ⟨s, r, ks⟩
  /-- A clause run in place, or a call with the handlers of a row variable: `s` and `r` are those of the
      handler's frame, or of the frame of the function that has the variable. -/
  | goOlder : Step ⟨part ++ f :: s, now, ks⟩ ⟨.older (part ++ [f]) now f.saved :: s, f.saved, ks⟩
  | leaveOlder : Step ⟨.older part inner r :: s, now, ks⟩ ⟨part ++ s, inner, ks⟩
  | suspend : Step ⟨pre ++ .handle h r :: s, now, ks⟩ ⟨s, r, ⟨pre, h, r, now⟩ :: ks⟩
  /-- The compiler makes a handler no border only where it sees that `resume` has its register. -/
  | resume (k : Suspended) : k ∈ ks → (k.handler.border = false → now = k.under) →
      Step ⟨s, now, ks⟩ ⟨k.frames ++ .handle k.handler now :: s, k.now, ks⟩

/-- A continuation came from a stack that its register belonged to. -/
def Suspended.Ok (k : Suspended) : Prop :=
  ∃ s, Fits (k.frames ++ .handle k.handler k.under :: s) k.now

def State.Ok (c : State) : Prop := Fits c.stack c.now ∧ ∀ k ∈ c.held, k.Ok

theorem Step.ok (st : Step c d) (ok : c.Ok) : d.Ok := by
  obtain ⟨f, ks⟩ := ok
  cases st with
  | call => exact ⟨.call f, ks⟩
  | install h => exact ⟨.handle f, ks⟩
  | leaveCall | leaveHandle => exact ⟨f.rest (pre := []), ks⟩
  | goOlder => exact ⟨.older (by simpa using f) f.rest, ks⟩
  | leaveOlder => exact ⟨f.part, ks⟩
  | suspend =>
    refine ⟨f.rest, fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨_, f⟩
    · exact ks k hk
  | resume k hk same =>
    obtain ⟨_, fk⟩ := ks k hk
    exact ⟨fk.moved rfl f same, ks⟩

inductive Runs : State → State → Prop where
  | refl : Runs c c
  | step : Runs c d → Step d e → Runs c e

/-- **Resumed code finds the handlers where it runs.** Whatever a program did, with any number of
    continuations resumed anywhere, a lookup finds what the rule says: the nearest handler. -/
theorem finds_nearest (r : Runs ⟨[], [], []⟩ c) : c.now ++ outside c.stack = nearest c.stack := by
  suffices ok : c.Ok from ok.1.finds
  induction r with
  | refl => exact ⟨.empty, by simp⟩
  | step _ st ih => exact st.ok ih

/-! ## A register saved whole -/

/-- `Gen` and two handlers of `Ask`: one installed before `Gen`'s, one around `resume` in its clause. -/
def gen : Handler := ⟨0, 0, false⟩
def first : Handler := ⟨1, 1, false⟩
def second : Handler := ⟨1, 2, false⟩

/-- `handle (handle work(): Gen.gen(o) => handle resume(o): Ask.ask() => 2): Ask.ask() => 1`, where the
    operation of `Gen` has the register `[gen, first]`. With no border and the register restored as it
    was, `work` finds the handler `first`; the nearest one is `second`. -/
theorem whole_is_wrong :
    ([gen, first] : Reg).find? (·.effect = 1) = some first ∧
    (nearest [.handle gen [second, first], .handle second [first], .handle first []]).find? (·.effect = 1)
      = some second := by decide

/-- The same program with a border at `Gen`. -/
theorem border_is_right :
    (([{ gen with border := true }] : Reg) ++ outside
      [.handle { gen with border := true } [second, first], .handle second [first], .handle first []]).find?
        (·.effect = 1) = some second := by decide

end Fixed.Handlers
