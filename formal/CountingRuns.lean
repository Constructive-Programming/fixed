import Fixed.Counting.Check
import Fixed.Counting.Run

/- Whether the checker of counted code (`Fixed/Counting/Check.lean`) misses what the heap model shows.
   For each random program whose counts are right, three with one to three faults in it and three that
   disregard one `Rule`; each runs on many paths (`Fixed/Counting/Run.lean`). A program the checker
   accepts and a run stops is made small and shown, and so is a right one the checker rejects.
   Arguments: the number of right programs, the seed; both have a default, so CI repeats one run. -/
open Fixed.Counting
open Fixed.Counting.Run (paths)

structure Gen where
  rng : StdGen
  fresh : Var := 0

abbrev G := StateM Gen

def below (n : Nat) : G Nat := modifyGet fun s => let (k, rng) := randNat s.rng 0 (n - 1); (k, { s with rng })
def chance (n : Nat) : G Bool := return (← below n) = 0
def pick (as : List α) : G (Option α) := return as[← below (max 1 as.length)]?
def fresh : G Var := modifyGet fun s => (s.fresh, { s with fresh := s.fresh + 1 })

def shuffle (as : List α) : G (List α) := do
  let mut out := #[]
  for a in as do
    let i ← below (out.size + 1)
    out := out.insertIdx! i a
  return out.toList

/-- Code to put in front of other code. -/
abbrev Code := Expr → Expr

def counted (x : Var) : Atom := .var x .counted
def runtime (f : String) (as : List Atom) (borrows aborts : Bool := false) (mask : Nat := 0) : Rhs :=
  .runtime f aborts borrows mask as

/-- An unfilled hole is not read or passed on; nor is what an abort left; a token is no value; a field
    becomes a hole only where the cell has one reference; nothing is read after its last reference is gone. -/
inductive Rule where
  | hole | abort | token | blank | gone
  deriving DecidableEq, Inhabited

/-- What generated code may use here. -/
structure Ctx where
  own : List Var := []
  /-- What a branch leaves owned for the code after it. -/
  goal : List Var := []
  free : List Var := []
  lent : List (Var × Var) := []
  known : List Var := []
  /-- The number of fields, where a `switch` found it, and those read. -/
  arity : List (Var × Nat) := []
  reads : List ((Var × Nat) × Var) := []
  /-- Reuse tokens, with their number of fields. -/
  tokens : List (Var × Nat) := []
  /-- Cells with a hole, each with the hole's address; `here`: those this code is to fill. -/
  holes : List (Var × Var) := []
  here : List Var := []
  closures : List (Var × Nat) := []
  fns : List (Fn × Bool)
  aborts : Bool
  todo : List (Fn × Bool) := []
  /-- Cells with a field `none`, which may be made a hole. -/
  blanks : List (Var × Nat) := []
  /-- The rule this code disregards, with its counts right otherwise. -/
  careless : Option Rule := none
  deriving Inhabited

namespace Ctx
def plain (c : Ctx) (x : Var) : Bool := (c.careless = some .token || !c.tokens.any (·.1 = x)) && (c.careless = some .hole || !c.holes.any (·.1 = x))
partial def usable (c : Ctx) (x : Var) : Bool :=
  c.own.contains x || c.free.contains x || (c.lent.lookup x).any c.usable
def values (c : Ctx) : List Var := c.known.filter fun x => c.usable x && c.plain x
/-- What may be read. -/
def lendable (c : Ctx) : List Var := if c.careless = some .gone then c.known.filter c.plain else c.values
/-- The owned references this code may give up. -/
def spare (c : Ctx) : List Var := (c.own.eraseDups.filter fun x => c.own.count x > c.goal.count x)
def give (c : Ctx) (x : Var) : Ctx := { c with own := x :: c.own, known := x :: c.known }
def take (c : Ctx) (x : Var) : Ctx := { c with own := c.own.erase x }
end Ctx

/-- An owned reference: one given up, a second one to a value, or a new constant. -/
def operand (c : Ctx) : G (Var × Code × Ctx) := do
  let spare := c.spare.filter c.plain
  if !(← chance 3) then if let some x ← pick spare then return (x, id, c.take x)
  if !(← chance 4) then if let some x ← pick c.values then return (x, if c.free.contains x then id else .dup x, c)
  let x ← fresh
  return (x, .bind x .counted (.con false []), { c with free := x :: c.free, known := x :: c.known })

def operands (c : Ctx) (n : Nat) : G (List Atom × Code × Ctx) := do
  let mut (as, code, c) := (([] : List Atom), (id : Code), c)
  for _ in [0:n] do
    let (x, k, c') ← operand c
    as := counted x :: as; code := code ∘ k; c := c'
  return (as, code, c)

/-- A cell with a hole, and the hole's address. -/
def holed (c : Ctx) : G (Var × Var × Code × Ctx) := do
  let n ← below 2
  let (as, k, c) ← operands c n
  let (m, x, h, i) := (← fresh, ← fresh, ← fresh, ← below (n + 1))
  if ← chance 4 then
    let code := k ∘ .bind x .counted (.con false (as.insertIdx i .none)) ∘ .bind h .hole (.hole (counted x) i)
    return (x, h, code, { c.give x with holes := (x, h) :: c.holes, here := x :: c.here })
  let code := k ∘ .bind m .counted (runtime "fx_hole" []) ∘
    .bind x .counted (.con false (as.insertIdx i (counted m))) ∘ .bind h .hole (.hole (counted x) i)
  if c.careless = some .hole then if ← chance 4 then
    let code := code ∘ .bind (← fresh) (if ← chance 2 then .counted else .other) (.field (counted x) i)
    return (x, h, code, { c.give x with holes := (x, h) :: c.holes, here := x :: c.here })
  return (x, h, code, { c.give x with holes := (x, h) :: c.holes, here := x :: c.here })

/-- The arguments for `f`, whose results are never the same reference given up twice. -/
def arguments (c : Ctx) (f : Fn) : G (List Atom × Code × Ctx) := do
  let mut (as, code, c) := (([] : List (Var × Atom)), (id : Code), c)
  let mut head : Option (Var × Var) := none
  for (p, i) in f.params.zipIdx do
    if p.cls = .hole then continue
    if (f.params[i + 1]?).any (·.cls = .hole) then
      let (x, h, k, c') ← holed c
      code := code ∘ k; head := some (x, h)
      c := { c' with holes := c'.holes.erase (x, h), here := c'.here.erase x }
      as := (p.var + 1, .var h .hole) :: (p.var, counted x) :: as
  if let some (x, _) := head then
    if f.params.any fun p => p.cls = .counted && !p.borrowed && (as.lookup p.var).isSome then c := c.take x
  for p in f.params do
    unless p.borrowed || p.cls = .hole || (as.lookup p.var).isSome do
      let (x, k, c') ← operand (match head with | some (x, _) => { c with holes := (x, 0) :: c.holes } | none => c)
      code := code ∘ k; c := { c' with holes := c.holes }; as := (p.var, counted x) :: as
  for p in f.params do
    if p.borrowed && (as.lookup p.var).isNone then
      let values := c.lendable.filter fun x => (head.map (·.1)) != some x
      match ← pick values with
      | some x => as := (p.var, counted x) :: as
      | none =>
        let x ← fresh
        code := code ∘ .bind x .counted (.con false [])
        c := { c with free := x :: c.free, known := x :: c.known }
        as := (p.var, counted x) :: as
  return (f.params.map fun p => (as.lookup p.var).getD .none, code, c)

def dropAll (xs : List Var) : G Code := return (← shuffle xs).foldr (fun x k => .drop x ∘ k) id

/-- What a branch owns beyond its goal. -/
def excess (c : Ctx) : List Var := c.goal.foldl List.erase c.own

/-- The cells owned whose hole goes to the function called: where it aborts they still have it, and can
    only be dropped. -/
def unfilled (c : Ctx) (r : Rhs) : List (Var × Var) :=
  let as := match r with | .call _ as | .catch _ as => as | _ => []
  if c.careless = some .abort then [] else (as.zip (as.drop 1)).filterMap fun
    | (.var x _, .var h .hole) => if c.own.contains x then some (x, h) else none
    | _ => none

/-- Code for after an abort: give up what is owned, and return nothing. -/
def cleanUp (c : Ctx) : G Expr := do
  let k ← dropAll (excess c)
  if ← chance 4 then
    let (u, v, x) := (← fresh, ← fresh, ← fresh)
    let quiet := c.fns.filter fun (f, aborts) => !aborts && f.params.all (·.cls = .counted)
    let other : G (Rhs × Code × Ctx) := do
      let some (f, _) ← pick quiet | return (.closure [] false [], id, c)
      let (as, k, c) ← arguments c f
      return (.call f.name as, k, c)
    let (r, k', c) ← other
    let k ← dropAll (excess c)
    return .bind u .other (runtime "fx_abort_suspend" []) <| k' <| .bind x .counted r <| .drop x <|
      .bind v .other (runtime "fx_abort_resume" []) <| k (.ret .none)
  if c.careless = some .abort then if ← chance 4 then if let some x ← pick c.values then
    return .dup x (k (.ret (counted x)))
  return k (.ret .none)

mutual
/-- A body that ends owning `goal`, and whether it may end with an abort pending. -/
partial def body (fuel : Nat) (c : Ctx) : G (Expr × Bool) := do
  if let (f, aborts) :: todo := c.todo then
    let (as, k, c) ← arguments { c with todo } f
    let (e, p) ← result fuel c (.call f.name as) aborts
    return (k e, p)
  match fuel with
  | 0 => finish c
  | fuel + 1 =>
    let focus := match c.careless with | some .hole => 17 | some .abort => 16 | some .token => 12 | some .blank => 17 | some .gone => 9 | none => 0
    let roll ← below 20
    match if focus > 0 && (← chance 4) then focus else roll with
    | 0 | 1 | 2 => do
      let (as, k, c) ← operands c (← below 3)
      let x ← fresh
      let (e, p) ← body fuel (if as.isEmpty then { c with free := x :: c.free, known := x :: c.known } else c.give x)
      return (k (.bind x .counted (.con false as) e), p)
    | 3 => do
      let some x ← pick c.spare | body fuel c
      if c.here.contains x && c.careless ≠ some .hole then body fuel c else
      let (e, p) ← body fuel (c.take x)
      return (.drop x e, p)
    | 4 | 5 | 6 | 7 => do
      let some x ← pick c.values | body fuel c
      branch fuel c (.switch (counted x) ·) 3 fun i c => { c with arity := (x, i) :: c.arity }
    | 8 => branch fuel c (fun | [t, e] => .cond .none t e | _ => .panic) 2 fun _ c => c
    | 9 | 10 => do
      let some (x, n) ← pick (c.arity.filter fun (x, n) => n > 0 && c.lendable.contains x) | body fuel c
      let (k, c) ← read c x n
      let (e, p) ← body fuel c
      return (k e, p)
    | 11 | 12 => do
      let some (x, n) ← pick (c.arity.filter fun (x, n) => n > 0 && c.spare.contains x && c.plain x) | body fuel c
      let (k, c) ← (List.range n).foldlM (init := ((id : Code), c)) fun (k, c) _ => do
        let (k', c) ← read c x n
        return (k ∘ k', c)
      let moved ← c.reads.filterMapM fun ((y, i), f) => do
        return if y = x && (← below 3) > 0 then some (i, f) else none
      let mask := moved.foldl (fun m (i, _) => m + 2 ^ i) 0
      let t ← fresh
      let c := moved.foldl (fun c (_, f) => if c.free.contains f then c else c.give f) (c.take x)
      if ← chance 3 then
        let (e, p) ← body fuel c
        return (k (.bind t .other (runtime "fx_drop_moved" [counted x] (mask := mask)) e), p)
      let (e, p) ← body fuel { c with own := t :: c.own, tokens := (t, n) :: c.tokens }
      return (k (.bind t .counted (runtime "fx_reuse_moved" [counted x] (mask := mask)) e), p)
    | 13 => do
      let some (t, n) ← pick (c.tokens.filter (c.spare.contains ·.1)) | body fuel c
      let (as, k, c) ← operands (c.take t) n
      let x ← fresh
      let (e, p) ← body fuel (c.give x)
      return (k (.bind x .counted (.reuse (counted t) as) e), p)
    | 14 | 15 => do
      let some (f, aborts) ← pick (c.fns.filter fun (f, a) => (c.aborts || !a) && f.name ≠ "code") | body fuel c
      let (as, k, c) ← arguments c f
      let (e, p) ← result fuel c (.call f.name as) aborts
      return (k e, p)
    | 16 => do
      let some (f, aborts) ← pick (c.fns.filter fun (f, a) => a && c.aborts && f.name ≠ "code") | body fuel c
      let (as, k, c) ← arguments c f
      let (r, t, x) := (← fresh, ← fresh, ← fresh)
      let goal ← keep c
      let unfilled := unfilled c (.catch f.name as)
      let goal := goal.filter fun x => !unfilled.any (·.1 = x)
      let (yes, p) ← body (fuel / 2) { c with goal, here := [], holes := unfilled ++ c.holes }
      let (no, q) ← tested (fuel / 2) { c with goal, here := [] } r unfilled
      let (e, q') ← after fuel { c with own := goal } x (p || q || aborts)
      return (k <| .bind r .counted (.catch f.name as) <| .bind t .other (runtime "fx_abort_catch" []) <|
        .bind x .counted (.cond (.var t .other) yes no) e, q')
    | 17 => do
      if ← chance 3 then
        let (as, k, c) ← operands c (← below 2)
        let (x, i) := (← fresh, ← below (as.length + 1))
        let (e, p) ← body fuel { c.give x with blanks := (x, i) :: c.blanks }
        return (k (.bind x .counted (.con false (as.insertIdx i .none)) e), p)
      if c.careless = some .blank then if let some (x, i) ← pick (c.blanks.filter (c.spare.contains ·.1)) then
        let h ← fresh
        let c := { c with holes := (x, h) :: c.holes, here := x :: c.here, blanks := c.blanks.erase (x, i) }
        let (e, p) ← body fuel c
        return (.bind h .hole (.hole (counted x) i) e, p)
      if (← chance 2) then
        let (_, _, k, c) ← holed c
        let (e, p) ← body fuel c
        return (k e, p)
      fill fuel c
    | 18 => do
      if let some (x, n) ← pick (c.closures.filter fun (x, _) => c.usable x) then
        if c.aborts then
          let (own, k) := if c.spare.contains x then (c.own.erase x, id) else (c.own, (if c.free.contains x then id else .dup x : Code))
          let (as, k', c) ← operands { c with own } n
          let (e, p) ← result fuel c (.indirect (counted x :: as)) true
          return (k (k' e), p)
      let some (f, _) := c.fns.find? (·.1.name = "code") | body fuel c
      let (as, k, c) ← operands c (← below 2)
      let x ← fresh
      let c := if as.isEmpty then { c with free := x :: c.free, known := x :: c.known } else c.give x
      let (e, p) ← body fuel { c with closures := (x, 1) :: c.closures }
      return (k (.bind x .counted (.closure [f.name] false as) e), p)
    | _ => do
      match ← below 4 with
      | 0 => do
        let some x ← pick c.lendable | body fuel c
        let y ← fresh
        let (e, p) ← body fuel c
        return (.bind y .other (runtime "fx_size" [counted x] (borrows := true)) e, p)
      | 1 => do
        let (as, k, c) ← operands c 2
        let (e, p) ← result fuel c (runtime "fx_concat" as (aborts := c.aborts)) c.aborts
        return (k e, p)
      | 2 => do
        let some x ← pick (c.spare.filter c.plain) | body fuel c
        let y ← fresh
        let (e, p) ← body fuel { c.take x |>.give y with
          arity := c.arity.filterMap fun (z, n) => if z = x then some (y, n) else none
          closures := c.closures.filterMap fun (z, n) => if z = x then some (y, n) else none }
        return (.bind y .counted (.move (counted x)) e, p)
      | _ => do
        let xs := c.known.filter fun x => c.free.contains x && c.plain x
        let as := (← shuffle xs).take 2
        let x ← fresh
        let (e, p) ← body fuel { c with free := x :: c.free, known := x :: c.known }
        return (.bind x .counted (.con true (as.map counted)) e, p)

partial def read (c : Ctx) (x : Var) (n : Nat) : G (Code × Ctx) := do
  let i ← below n
  if ← chance 8 then return (.bind (← fresh) .other (.field (counted x) i), c)
  if (c.reads.lookup (x, i)).isSome then return (id, c)
  let f ← fresh
  let c := { c with reads := ((x, i), f) :: c.reads, known := f :: c.known }
  let c := if c.free.contains x then { c with free := f :: c.free } else { c with lent := (f, x) :: c.lent }
  return (.bind f .counted (.field (counted x) i), c)

/-- What the branches leave owned: the goal, the cells whose holes are open, some of the rest. -/
partial def keep (c : Ctx) : G (List Var) := do
  let rest ← (excess c).filterM fun x => return c.holes.any (·.1 = x) || (← chance 2)
  return c.goal ++ rest

partial def branch (fuel : Nat) (c : Ctx) (r : List Expr → Rhs) (n : Nat) (enter : Nat → Ctx → Ctx) : G (Expr × Bool) := do
  let goal ← keep c
  let mut (es, pending) := (#[], false)
  for i in [0:n] do
    let (e, p) ← body (fuel / 2) (enter i { c with goal, here := [] })
    es := es.push e; pending := pending || p
  let x ← fresh
  let (e, p) ← after (fuel - 1) { c with own := goal } x pending
  return (.bind x .counted (r es.toList) e, p)

/-- The code after a value `x` was made that is nothing where an abort is pending. -/
partial def after (fuel : Nat) (c : Ctx) (x : Var) (aborts : Bool) (unfilled : List (Var × Var) := []) :
    G (Expr × Bool) := do
  if aborts then tested fuel c x unfilled else body fuel (c.give x)

partial def result (fuel : Nat) (c : Ctx) (r : Rhs) (aborts : Bool) : G (Expr × Bool) := do
  let x ← fresh
  let (e, p) ← after fuel c x aborts (unfilled c r)
  return (.bind x .counted r e, p)

partial def tested (fuel : Nat) (c : Ctx) (x : Var) (unfilled : List (Var × Var)) : G (Expr × Bool) := do
  if c.here.isEmpty || c.careless = some .hole then if ← chance 4 then return ((← dropAll (excess c)) (.ret (counted x)), true)
  let (t, y) := (← fresh, ← fresh)
  let again ← if ← chance 8 then pick (c.values.filter fun x => !c.free.contains x && !unfilled.any (·.1 = x)) else pure none
  let c := again.toList.foldl Ctx.give c
  let early ← (c.spare.filter fun x => c.plain x).filterM fun _ => chance 4
  let c := early.foldl Ctx.take c
  let yes ← cleanUp { c with holes := unfilled ++ c.holes }
  let (no, _) ← body fuel (c.give x)
  return (again.toList.foldl (fun k x => .dup x ∘ k) (← dropAll early) (.bind t .other (runtime "fx_aborting" []) (.bind y .counted (.cond (.var t .other) yes no) (.ret (counted y)))), true)

partial def fill (fuel : Nat) (c : Ctx) : G (Expr × Bool) := do
  let some x ← pick c.here | body fuel c
  let (k, c) ← fillOne c x
  let (e, p) ← body fuel c
  return (k e, p)

/-- Fill the hole of `x` with a constant or what this code owns and does not hold `x`. -/
partial def fillOne (c : Ctx) (x : Var) : G (Code × Ctx) := do
  let some h := c.holes.lookup x | return (id, c)
  let (u, v) := (← fresh, ← fresh)
  let inner := c.spare.filter c.plain
  let c' := { c with holes := c.holes.erase (x, h), here := c.here.erase x }
  match ← pick inner with
  | some y => return (.bind u .other (.fill (.var h .hole) (counted y)), c'.take y)
  | none => return (.bind v .counted (.con false []) ∘ .bind u .other (.fill (.var h .hole) (counted v)), c')

partial def finish (c : Ctx) : G (Expr × Bool) := do
  if let x :: here := c.here then
    if c.careless = some .hole then if ← chance 2 then return ← finish { c with here }
    let (k, c) ← fillOne c x
    let (e, p) ← finish c
    return (k e, p)
  let some x ← pick (c.values) | return ((← dropAll (excess c)) (.ret .none), false)
  let rest := excess c
  if rest.contains x then return ((← dropAll (rest.erase x)) (.ret (counted x)), false)
  if c.free.contains x then return ((← dropAll rest) (.ret (counted x)), false)
  return (.dup x ((← dropAll rest) (.ret (counted x))), false)
end

/-- The names, parameters and aborts of the functions first, then their bodies. -/
def program' (careless : Option Rule) : G Program := do
  let mut fns : List (Fn × Bool) := []
  for i in [0:1 + (← below 3)] do
    let mut params := []
    for _ in [0:← below 3] do params := { var := ← fresh, cls := .counted, borrowed := ← chance 2 } :: params
    if ← chance 2 then
      let (x, h) := (← fresh, ← fresh)
      params := { var := x, cls := .counted, borrowed := ← chance 2 } :: { var := h, cls := .hole, borrowed := false } :: params
    fns := ({ name := s!"f{i}", params, body := default, names := #[] }, ← chance 2) :: fns
  let env := { var := ← fresh, cls := .counted, borrowed := false }
  let arg := { var := ← fresh, cls := .counted, borrowed := false }
  fns := fns ++ [({ name := "code", params := [env, arg], body := default, names := #[] }, true)]
  let start := fun (f : Fn) (aborts : Bool) (fns : List (Fn × Bool)) => Id.run do
    let mut c : Ctx := { fns, aborts, careless }
    for (p, i) in f.params.zipIdx do
      if p.cls = .counted then
        c := { c with known := p.var :: c.known }
        c := if p.borrowed then { c with lent := (p.var, outer) :: c.lent, free := outer :: c.free } else { c with own := p.var :: c.own }
      else if let some holder := f.params[i - 1]? then
        c := { c with holes := (holder.var, p.var) :: c.holes, here := holder.var :: c.here }
    return c
  let mut out := []
  for (f, aborts) in fns do
    -- Those before it, so that most programs end; at times any, itself included.
    let before := fns.reverse.takeWhile (·.1.name ≠ f.name)
    let (e, _) ← body (3 + (← below 8)) (start f aborts (if ← chance 8 then fns else before))
    out := { f with body := e } :: out
  let (e, _) ← body (2 + (← below 6)) { fns, aborts := true, careless, todo := fns.filter (·.1.name ≠ "code") }
  let names := (Array.range (← get).fresh).map fun i => s!"v{i}"
  let all := { name := "main", params := [], body := e, names := #[] } :: out
  return { name := "p", indirect := ["code"], fns := all.map ({ · with names }) }

-- Faults.

mutual
partial def size : Expr → Nat
  | .ret _ => 1
  | .dup _ b | .drop _ b => 1 + size b
  | .bind _ _ r b => 1 + size b + match r with
    | .cond _ t e => size t + size e
    | .switch _ cs => (cs.map size).sum
    | _ => 0
end

/-- `f` applied to the `n`th part of an expression, with the variables in scope there; what is left of
    `n` where it has fewer. -/
partial def at' [Monad m] (f : List Var → Expr → m Expr) (n : Nat) (scope : List Var) (e : Expr) : m (Expr × Option Nat) := do
  if n = 0 then return (← f scope e, none)
  let inner := fun (x : Var) (es : List Expr) => do
    let mut (out, left) := (#[], some (n - 1))
    for (e, i) in es.zipIdx do
      match left with
      | some n => let (e, l) ← at' f n (if i + 1 = es.length then x :: scope else scope) e; out := out.push e; left := l
      | none => out := out.push e
    return (out.toList, left)
  match e with
  | .ret _ => return (e, some (n - 1))
  | .dup x b => let (b, l) ← at' f (n - 1) scope b; return (.dup x b, l)
  | .drop x b => let (b, l) ← at' f (n - 1) scope b; return (.drop x b, l)
  | .bind x c (.cond a t e) b =>
    match ← inner x [t, e, b] with
    | ([t, e, b], l) => return (.bind x c (.cond a t e) b, l)
    | (_, l) => return (e, l)
  | .bind x c (.switch a cs) b =>
    let (es, l) ← inner x (cs ++ [b])
    return (.bind x c (.switch a es.dropLast) (es.getLastD b), l)
  | .bind x c r b => let (b, l) ← at' f (n - 1) (x :: scope) b; return (.bind x c r b, l)

def atoms : Rhs → List Atom
  | .move a | .field a _ | .switch a _ | .hole a _ | .cond a _ _ => [a]
  | .call _ as | .catch _ as | .runtime _ _ _ _ as | .con _ as | .closure _ _ as | .indirect as => as
  | .reuse t as => t :: as
  | .fill h v => [h, v]
  | .prim _ | .panic => []

def withAtoms (r : Rhs) (as : List Atom) : Rhs :=
  let a := as.headD .none
  match r with
  | .move _ => .move a | .field _ i => .field a i | .switch _ cs => .switch a cs | .hole _ i => .hole a i
  | .cond _ t e => .cond a t e
  | .call f _ => .call f as | .catch f _ => .catch f as | .runtime f x y m _ => .runtime f x y m as
  | .con b _ => .con b as | .closure cs b _ => .closure cs b as | .indirect _ => .indirect as
  | .reuse _ _ => .reuse a (as.drop 1)
  | .fill _ _ => .fill a (as.getD 1 .none)
  | .prim _ | .panic => r

/-- One fault at the head of `e`: with the variables in scope, the later ones more often. -/
def fault (scope : List Var) (e : Expr) : G Expr := do
  let any := do return scope[← below (1 + (← below (max 1 scope.length)))]?.getD 0
  let branched := fun x c r b => do
    -- Made on one side of a branch only, or on both.
    let y ← fresh
    let side := Expr.bind y c r (.ret (.var y c))
    return Expr.bind x c (.cond .none side (if ← chance 3 then side else .ret .none)) b
  match ← below 9, e with
  | 0, _ => if ← chance 5 then return .bind (← fresh) .other (runtime "fx_abort_suspend" []) e else return .dup (← any) e
  | 1, _ => return .drop (← any) e
  | 2, .dup x (.bind y c r b) => return .bind y c r (.dup x b)
  | 2, .drop x (.bind y c r b) => return .bind y c r (.drop x b)
  | 2, .bind y c r (.dup x b) => return .dup x (.bind y c r b)
  | 2, .bind y c r (.drop x b) => return .drop x (.bind y c r b)
  | 2, .bind y c r (.bind y' c' r' b) => return .bind y' c' r' (.bind y c r b)
  | 3, .dup _ b => return .dup (← any) b
  | 3, .drop _ b => return .drop (← any) b
  | 3, .ret (.var _ c) => return .ret (.var (← any) c)
  | _, .dup _ b | _, .drop _ b => return b
  | 4, .bind x c r b => branched x c r b
  | 5, .bind x c (.runtime f a o m as) b =>
    match f with
    | "fx_aborting" => return .bind x c (.runtime "fx_abort_catch" a o m as) b
    | "fx_abort_catch" => return .bind x c (.runtime "fx_aborting" a o m as) b
    | _ => return .bind x c (.runtime f a o (← below 4) as) b
  | 5, .bind x c (.cond a t e) b => return .bind x c (.cond a e t) b
  | 5, .bind x c (.switch a cs) b => return .bind x c (.switch a (← shuffle cs)) b
  | 5, .bind x c (.call f as) b => return .bind x c (.catch f as) b
  | 5, .bind x c (.con f as) b => return .bind x c (.con (!f) as) b
  | 5, .bind x c (.hole a i) b => return .bind x c (.hole a (1 - i)) b
  | 5, .bind x c (.fill h v) b => branched x c (.fill h v) b
  | 5, .bind x c (.field a i) b => return .bind x c (.field a (1 - i)) b
  | 6, .bind x c r b =>
    let some i ← pick (List.range (atoms r).length) | return b
    let a := match (atoms r)[i]? with
      | some (.var _ c) => do return Atom.var (← any) c
      | _ => do return Atom.bool (← chance 2)
    let as := (atoms r).set i (← a)
    return .bind x c (withAtoms r as) b
  | 7, .bind x c r b => do let y ← fresh; return .bind y c r (.bind x c r b)
  | _, .bind _ _ _ b => return b
  | _, .ret _ => return .ret .none

def total (p : Program) : Nat := (p.fns.map fun f => size f.body).sum

/-- `f` applied to the `n`th part of a program. -/
def change [Monad m] (f : List Var → Expr → m Expr) (n : Nat) (p : Program) : m Program := do
  let mut (fns, left) := (#[], some n)
  for g in p.fns do
    match left with
    | some n => let (body, l) ← at' f n (g.params.map (·.var)) g.body; fns := fns.push { g with body }; left := l
    | none => fns := fns.push g
  return { p with fns := fns.toList }

def broken (p : Program) : G Program := do
  let mut p := p
  for _ in [0:1 + (← below 3)] do
    if ← chance 12 then
      let i ← below p.fns.length
      let j ← below 3
      p := { p with fns := p.fns.modify i fun f =>
        { f with params := f.params.modify j fun q => if q.cls = .counted then { q with borrowed := !q.borrowed } else q } }
    else p ← change fault (← below (total p)) p
  let names := (Array.range (← get).fresh).map fun i => s!"v{i}"
  return { p with fns := p.fns.map ({ · with names }) }

-- Reports.

def showAtom : Atom → String
  | .var x .hole => s!"&v{x}"
  | .var x _ => s!"v{x}"
  | .bool b => s!"{b}"
  | .none => "_"

partial def showExpr (pad : String) : Expr → String
  | .ret a => s!"{pad}{showAtom a}\n"
  | .dup x b => s!"{pad}dup v{x}\n" ++ showExpr pad b
  | .drop x b => s!"{pad}drop v{x}\n" ++ showExpr pad b
  | .bind x _ r b =>
    let as := " ".intercalate ((atoms r).map showAtom)
    let deep := fun (es : List Expr) => ("\n" ++ s!"{pad}  |\n".intercalate (es.map (showExpr (pad ++ "  "))))
    s!"{pad}v{x} = " ++ (match r with
      | .cond _ t e => s!"if {as}{deep [t, e]}"
      | .switch _ cs => s!"switch {as}{deep cs}"
      | .move _ => s!"move {as}\n" | .prim a => s!"prim {a}\n"
      | .call f _ => s!"{f} {as}\n" | .catch f _ => s!"catch {f} {as}\n"
      | .runtime f a b m _ => s!"{f} {as}{if m ≠ 0 then s!" mask {m}" else ""}{if a then " aborts" else ""}{if b then " borrows" else ""}\n"
      | .con f _ => s!"{if f then "frame " else ""}cell {as}\n"
      | .closure cs _ _ => s!"closure {cs} {as}\n" | .indirect _ => s!"indirect {as}\n"
      | .field _ i => s!"{as}.{i}\n" | .hole _ i => s!"hole {as}.{i}\n"
      | .reuse _ _ => s!"reuse {as}\n" | .fill _ _ => s!"fill {as}\n" | .panic => "panic\n") ++ showExpr pad b

def showProgram (p : Program) : String :=
  String.join <| p.fns.map fun f =>
    s!"{f.name}({", ".intercalate (f.params.map fun q => (if q.borrowed then "borrowed " else "") ++ showAtom (.var q.var q.cls))})\n" ++ showExpr "  " f.body

def limit : Nat := 60

/-- The program made smaller while `keeps` holds: a part left out, or replaced by a branch of it or by nothing. -/
partial def shrink (keeps : Program → Bool) (p : Program) : Program := Id.run do
  let smaller : List (Expr → List Expr) := [
    fun _ => [.ret .none],
    fun | .dup _ b | .drop _ b | .bind _ _ _ b => [b] | _ => [],
    fun
      | .bind _ _ (.cond _ t e) _ => [t, e]
      | .bind _ _ (.switch _ cs) _ => cs
      | _ => []]
  for f in p.fns do
    let q := { p with fns := p.fns.filter (·.name ≠ f.name) }
    if f.name ≠ "main" && keeps q then return shrink keeps q
  for n in [0:total p] do
    for s in smaller do
      for k in [0:3] do
        let q := Id.run (change (fun _ e => (s e)[k]?.getD e) n p)
        if total q < total p && keeps q then return shrink keeps q
  return p

def main (args : List String) : IO UInt32 := do
  let count := ((args[0]?).bind String.toNat?).getD 6000
  let seed := ((args[1]?).bind String.toNat?).getD 1
  let mut gen : Gen := { rng := mkStdGen seed }
  let mut faults := 0
  let kind := fun (s : Fixed.Counting.Run.Seen) =>
    if s.bad.isSome then "wrong" else if s.ended > 0 then "right" else s!"stops ({s.outside.headD "panic"})"
  let mut right : List (String × Nat) := []
  let mut tally : List (String × Nat) := []
  let bump := fun (t : List (String × Nat)) k => (k, (t.lookup k).getD 0 + 1) :: t.filter (·.1 ≠ k)
  let mut seen : List String := []
  for _ in [0:count] do
    let (p, g) := (program' none).run { gen with fresh := 0 }
    let run := paths p limit
    right := bump right (kind run)
    let errors := program p
    if let some (what, _) := run.bad then
      unless errors.isEmpty do
        println! "a generated program is wrong: {what}, {errors}\n{showProgram p}"
        return 2
    if let e :: _ := errors then
      let shape := fun (e : String) => e.toList.filter (!·.isDigit)
      let small := shrink (fun q => (paths q limit).bad.isNone && (program q).any (shape · = shape e)) p
      println! "rejected, though right: {e}, {program small}\n{showProgram small}"
      return 1
    let mut g := g
    for i in [0:6] do
      let (q, g') := (if i < 3 then broken p else do
        modify ({ · with fresh := 0 }); program' (← pick [.hole, .abort, .token, .blank, .gone])).run g
      g := g'
      let accepted := (program q).isEmpty
      let run := paths q limit
      tally := bump tally s!"{if accepted then "accepted" else "rejected"}, {kind run}"
      if accepted then if let some (what, _) := run.bad then
        faults := faults + 1
        unless seen.contains what do
          seen := what :: seen
          let small := shrink (fun q => (program q).isEmpty && (paths q limit).bad.any (·.1 = what)) q
          println! "accepted, but wrong: {what}, bits {(paths small limit).bad.map (·.2)}\n{showProgram small}"
    gen := g
  for (what, counts) in [("right programs", right), ("suspect programs", tally)] do
    println! "{what}:"
    for (k, n) in counts.mergeSort (·.1 ≤ ·.1) do println! "  {n} {k}"
  return if faults = 0 then 0 else 1
