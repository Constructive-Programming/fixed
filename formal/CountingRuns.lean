import Fixed.Counting.Check
import Fixed.Counting.Run
import Fixed.Counting.Examples

/- Whether the checker of counted code (`Fixed/Counting/Check.lean`) misses what the heap model shows.
   For each random program whose counts are right, three with one to three faults in it, three that
   disregard one `Rule`, and three of `Examples.right` with faults; each runs on many paths
   (`Fixed/Counting/Run.lean`). A program the checker accepts and a run stops is made small and shown,
   and so is a right one the checker rejects.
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
def runtime (f : String) (as : List Atom) (lent : Nat := 0) (aborts : Bool := false) (mask : Nat := 0) : Rhs :=
  .runtime f aborts lent mask as

/-- Where a value may be, if it is not static. -/
inductive Home where
  | heap
  /-- The function's own frame. -/
  | own
  /-- Not known: the heap, or some frame. -/
  | any
  | dest
  /-- The destination or the heap. -/
  | mixed
  /-- A cell that borrows or a part of one, perhaps: only read, while what it borrows lives. -/
  | lending
  deriving DecidableEq, Inhabited

/-- What the callers of a function and its body agree on, besides its parameters. -/
structure Deal where
  /-- The parameters that are not of the heap; a hole's address has the home of its cell. -/
  homes : List (Var × Home) := []
  /-- Its destination is an area at every call, so its cells there are not counted. -/
  area : Bool := false
  ret : Home := .heap
  deriving Inhabited

/-- An unfilled hole is not read or passed on; nor is what an abort left; a token is no value; a field
    becomes a hole only where the cell has one reference; nothing is read after its last reference is gone;
    a cell holds, and a function returns, only what lives long enough and leaves no count behind; a second
    reference to a cell that borrows keeps nothing alive. -/
inductive Rule where
  | hole | abort | token | blank | gone | place | second
  deriving DecidableEq, Inhabited

/-- What generated code may use here. -/
structure Ctx where
  own : List Var := []
  /-- What a branch leaves owned for the code after it. -/
  goal : List Var := []
  free : List Var := []
  lent : List (Var × Var) := []
  known : List Var := []
  /-- Where values are, if not on the heap; and what the code's result is to be. -/
  homes : List (Var × Home) := []
  ret : Home := .heap
  /-- The function has a destination; `area`: it is one at every call. -/
  dest : Bool := false
  area : Bool := false
  deals : List (String × Deal) := []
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
  c.own.contains x || c.free.contains x || (let ys := c.lent.filter (·.1 = x); !ys.isEmpty && ys.all (c.usable ·.2))
def home (c : Ctx) (x : Var) : Home := (c.homes.lookup x).getD .heap
def static (c : Ctx) (x : Var) : Bool := c.free.contains x && c.home x = .heap
/-- Whether `x` may be a field of a cell in `h`, or an argument or a result that is to be of `h`. -/
def fits (c : Ctx) (h : Home) (x : Var) : Bool :=
  c.careless = some .place || match h with
    | .heap => c.home x = .heap
    | .own => c.free.contains x
    | .any => c.home x ≠ .lending
    | .lending => true
    | .dest => c.home x = .dest || c.static x
    | .mixed => [.heap, .dest, .mixed].contains (c.home x)
def readable (c : Ctx) : List Var := c.known.filter fun x => c.usable x && c.plain x
def values (c : Ctx) : List Var := c.readable.filter (c.fits .heap)
/-- What may be read. -/
def lendable (c : Ctx) : List Var := if c.careless = some .gone then c.known.filter c.plain else c.readable
/-- The owned references this code may give up. -/
def spare (c : Ctx) : List Var := (c.own.eraseDups.filter fun x => c.own.count x > c.goal.count x)
def give (c : Ctx) (x : Var) : Ctx := { c with own := x :: c.own, known := x :: c.known }
def take (c : Ctx) (x : Var) : Ctx := { c with own := c.own.erase x }
/-- A new value `x` of `h`. -/
def gain (c : Ctx) (x : Var) (h : Home) : Ctx :=
  let c := { c with homes := (x, h) :: c.homes }
  if h = .own || h = .dest && c.area then { c with free := x :: c.free, known := x :: c.known } else c.give x
/-- A cell whose hole went elsewhere, and it with the hole. -/
def lose (c : Ctx) (x : Var) : Ctx := { c.take x with free := c.free.filter (· ≠ x) }
def deal (c : Ctx) (f : Fn) : Deal := (c.deals.lookup f.name).getD {}
end Ctx

def Home.place : Home → Place
  | .own => .own | .dest => .dest | _ => .heap

/-- An owned reference that fits `h`: one given up, a second one to a value, or a new constant. -/
def operand (c : Ctx) (h : Home) : G (Var × Code × Ctx) := do
  let spare := c.spare.filter fun x => c.plain x && c.fits h x
  if !(← chance 3) then if let some x ← pick spare then return (x, id, c.take x)
  if !(← chance 4) then if let some x ← pick (c.readable.filter (c.fits h)) then return (x, if c.free.contains x then id else .dup x, c)
  let x ← fresh
  return (x, .bind x .counted (.con .heap []), { c with free := x :: c.free, known := x :: c.known })

def operands (c : Ctx) (n : Nat) (h : Home := .heap) : G (List Atom × Code × Ctx) := do
  let mut (as, code, c) := (([] : List Atom), (id : Code), c)
  for _ in [0:n] do
    let (x, k, c') ← operand c h
    as := counted x :: as; code := code ∘ k; c := c'
  return (as, code, c)

/-- A cell in `home` with a hole, and the hole's address. -/
def holed (c : Ctx) (home : Home) : G (Var × Var × Code × Ctx) := do
  let n ← below 2
  let (as, k, c) ← operands c n home
  let con := Rhs.con home.place
  let (m, x, h, i) := (← fresh, ← fresh, ← fresh, ← below (n + 1))
  let c' := { c.gain x home with holes := (x, h) :: c.holes, here := x :: c.here }
  if ← chance 4 then
    let code := k ∘ .bind x .counted (con (as.insertIdx i .none)) ∘ .bind h .hole (.hole (counted x) i)
    return (x, h, code, c')
  let code := k ∘ .bind m .counted (runtime "fx_hole" []) ∘
    .bind x .counted (con (as.insertIdx i (counted m))) ∘ .bind h .hole (.hole (counted x) i)
  if c.careless = some .hole then if ← chance 4 then
    let code := code ∘ .bind (← fresh) (if ← chance 2 then .counted else .other) (.field (counted x) i)
    return (x, h, code, c')
  return (x, h, code, c')

/-- What `f` is given for its destination. -/
def destination (c : Ctx) (f : Fn) : G Place := do
  if !f.dest then return .heap
  return (← pick ([.own] ++ (if (c.deal f).area then [] else [.heap]) ++ if c.dest && (c.area || !(c.deal f).area) then [.dest] else [])).getD .own

/-- The home of what a function returns, for the caller that gives it `to`. -/
def Home.got (h : Home) (to : Place) : Home :=
  match h, to with
  | .heap, _ | _, .heap => .heap
  | .dest, .own => .own
  | _, .own => .any
  | h, .dest => h

/-- The arguments for `f`, whose results are never the same reference given up twice. -/
def arguments (c : Ctx) (f : Fn) (to : Place) : G (List Atom × Code × Ctx) := do
  let wanted := fun (x : Var) => match ((c.deal f).homes.lookup x).getD .heap, to with
    | .dest, .heap => Home.heap
    | .dest, .own => .own
    | h, _ => h
  let mut (as, code, c) := (([] : List (Var × Atom)), (id : Code), c)
  let mut head : Option (Var × Var) := none
  for (p, i) in f.params.zipIdx do
    if p.cls = .hole then continue
    if (f.params[i + 1]?).any (·.cls = .hole) then
      let homes := match wanted p.var with
        | .any => [.heap, .own] ++ if c.dest then [.dest] else []
        | h => [h]
      let mine := c.here.filter fun x => homes.contains (c.home x) && (p.borrowed || c.free.contains x || c.spare.contains x)
      let own ← pick (if ← chance 2 then mine else [])
      let (x, h, k, c') ← match own with
        | some x => pure (x, (c.holes.lookup x).getD 0, id, c)
        | none => holed c ((← pick homes).getD .heap)
      code := code ∘ k; head := some (x, h)
      c := { c' with holes := c'.holes.erase (x, h), here := c'.here.erase x }
      as := (p.var + 1, .var h .hole) :: (p.var, counted x) :: as
  if let some (x, _) := head then
    if f.params.any fun p => p.cls = .counted && !p.borrowed && (as.lookup p.var).isSome then c := c.lose x
  for p in f.params do
    unless p.borrowed || p.cls = .hole || (as.lookup p.var).isSome do
      let (x, k, c') ← operand (match head with | some (x, _) => { c with holes := (x, 0) :: c.holes } | none => c) (wanted p.var)
      code := code ∘ k; c := { c' with holes := c.holes }; as := (p.var, counted x) :: as
  for p in f.params do
    if p.borrowed && (as.lookup p.var).isNone then
      let values := c.lendable.filter fun x => (head.map (·.1)) != some x && c.fits (wanted p.var) x
      match ← pick values with
      | some x => as := (p.var, counted x) :: as
      | none =>
        let x ← fresh
        code := code ∘ .bind x .counted (.con .heap [])
        c := { c with free := x :: c.free, known := x :: c.known }
        as := (p.var, counted x) :: as
  return (f.params.map fun p => (as.lookup p.var).getD .none, code, c)

def dropAll (xs : List Var) : G Code := return (← shuffle xs).foldr (fun x k => .drop x ∘ k) id

/-- What a branch owns beyond its goal. -/
def excess (c : Ctx) : List Var := c.goal.foldl List.erase c.own

/-- The cells owned whose hole goes to the function called: where it aborts they still have it, and can
    only be dropped. -/
def unfilled (c : Ctx) (r : Rhs) : List (Var × Var) :=
  let as := match r with | .call _ _ as | .catch _ as => as | _ => []
  if c.careless = some .abort then [] else (as.zip (as.drop 1)).filterMap fun
    | (.var x _, .var h .hole) => if c.usable x then some (x, h) else none
    | _ => none

/-- Code for after an abort: give up what is owned, and return nothing. -/
def cleanUp (c : Ctx) : G Expr := do
  let k ← dropAll (excess c)
  if ← chance 4 then
    let (u, v, x) := (← fresh, ← fresh, ← fresh)
    let quiet := c.fns.filter fun (f, aborts) => !aborts && f.params.all (·.cls = .counted)
    let other : G (Rhs × Code × Ctx) := do
      let some (f, _) ← pick quiet | return (.closure [] .heap [], id, c)
      let to ← destination c f
      let (as, k, c) ← arguments c f to
      return (.call f.name to as, k, c)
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
    let to ← destination c f
    let (as, k, c) ← arguments { c with todo } f to
    let (e, p) ← result fuel c (.call f.name to as) aborts ((c.deal f).ret.got to)
    return (k e, p)
  match fuel with
  | 0 => finish c
  | fuel + 1 =>
    let focus := match c.careless with | some .hole => 17 | some .abort => 16 | some .token => 12 | some .blank => 17 | some .gone => 9 | some .second => 20 | _ => 0
    let roll ← below 22
    match if focus > 0 && (← chance 4) then focus else roll with
    | 0 | 1 | 2 => do
      let home := (← pick ([.heap, .heap, .own] ++ if c.dest then [.dest, .dest] else [])).getD .heap
      let (as, k, c) ← operands c (← below 3) home
      let x ← fresh
      let (e, p) ← body fuel (if as.isEmpty then { c with free := x :: c.free, known := x :: c.known } else c.gain x home)
      return (k (.bind x .counted (.con home.place as) e), p)
    | 20 | 21 => do
      if c.careless = some .second then if let some x ← pick (c.readable.filter (c.home · = .lending)) then if ← chance 2 then
        -- A second reference to what the caller lent is the result, or its owners go, and it is read.
        if (c.lent.lookup x) = some outer then if ← chance 2 then
          return (.dup x ((← dropAll (excess c)) (.ret (counted x))), false)
        let gone := (c.lent.filter (·.1 = x)).map (·.2) |>.filter c.spare.contains
        let c := gone.foldl Ctx.take { c with own := x :: c.own }
        let (k, c) ← read c x ((c.arity.lookup x).getD 1)
        let seen := (c.reads.find? (·.1.1 = x)).map (·.2)
        let (e, p) ← body fuel c
        let u ← fresh
        return (.dup x (gone.foldr .drop (k (.bind u .other (runtime "fx_size" [counted (seen.getD x)] (lent := 1)) e))), p)
      -- A cell that borrows one value or two, if there are any, and holds others.
      let (as, k, c) ← operands c (← below 2) .own
      let ys := (← shuffle c.lendable).take (1 + (← below 2))
      let (x, i) := (← fresh, ← below (as.length + 1))
      if ys.isEmpty && as.isEmpty then body fuel c else
      let (e, p) ← body fuel (if ys.isEmpty then c else { c with
        known := x :: c.known, lent := ys.map ((x, ·)) ++ c.lent, homes := (x, .lending) :: c.homes
        arity := (x, as.length + ys.length) :: c.arity })
      let lent := (List.range ys.length).foldl (fun m j => m + 2 ^ (i + j)) 0
      return (k (.bind x .counted (.lend lent (as.take i ++ ys.map counted ++ as.drop i)) e), p)
    | 3 => do
      let some x ← pick c.spare | body fuel c
      if c.here.contains x && c.careless ≠ some .hole then body fuel c else
      let (e, p) ← body fuel (c.take x)
      return (.drop x e, p)
    | 4 | 5 | 6 | 7 => do
      let some x ← pick c.readable | body fuel c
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
      let to ← destination c f
      let (as, k, c) ← arguments c f to
      let (e, p) ← result fuel c (.call f.name to as) aborts ((c.deal f).ret.got to)
      -- This frame would be gone, were the call a jump to the next step.
      let short := to = .own || as.any fun | .var x _ => [.own, .any, .lending].contains (c.home x) | _ => false
      let e ← match e with
        | .bind x t r b@(.ret _) => if short && c.careless ≠ some .place then return (k (.bind x t r (.bind (← fresh) .other (.prim false) b)), p) else pure e
        | e => pure e
      return (k e, p)
    | 16 => do
      let some (f, aborts) ← pick (c.fns.filter fun (f, a) => a && c.aborts && f.name ≠ "code" && !(c.deal f).area) | body fuel c
      -- Not a hole from before: the handler could not tell whether it is filled.
      let here := c.here
      let (as, k, c) ← arguments { c with here := [] } f .heap
      let c := { c with here }
      let (r, t, x) := (← fresh, ← fresh, ← fresh)
      let goal ← keep c
      let unfilled := unfilled c (.catch f.name as)
      let goal := goal.filter fun x => !unfilled.any (·.1 = x)
      let (yes, p) ← body (fuel / 2) { c with goal, here := [], ret := .heap, holes := unfilled ++ c.holes }
      let (no, q) ← tested (fuel / 2) { c with goal, here := [], ret := .heap } r unfilled
      let free := c.free.filter fun x => !unfilled.any (·.1 = x)
      let (e, q') ← after fuel { c with own := goal, free } x (p || q || aborts)
      return (k <| .bind r .counted (.catch f.name as) <| .bind t .other (runtime "fx_abort_catch" []) <|
        .bind x .counted (.cond (.var t .other) yes no) e, q')
    | 17 => do
      if ← chance 3 then
        let (as, k, c) ← operands c (← below 2)
        let (x, i) := (← fresh, ← below (as.length + 1))
        let (e, p) ← body fuel { c.give x with blanks := (x, i) :: c.blanks }
        return (k (.bind x .counted (.con .heap (as.insertIdx i .none)) e), p)
      if c.careless = some .blank then if let some (x, i) ← pick (c.blanks.filter (c.spare.contains ·.1)) then
        let h ← fresh
        let c := { c with holes := (x, h) :: c.holes, here := x :: c.here, blanks := c.blanks.erase (x, i) }
        let (e, p) ← body fuel c
        return (.bind h .hole (.hole (counted x) i) e, p)
      if (← chance 2) then
        let (_, _, k, c) ← holed c ((← pick ([.heap, .own] ++ if c.dest then [.dest] else [])).getD .heap)
        let (e, p) ← body fuel c
        return (k e, p)
      if ← chance 3 then if let some x ← pick (c.here.filter (c.home · ≠ .any)) then
        -- The next cell of a list: it fills the hole, and has one.
        let h := (c.holes.lookup x).getD 0
        let (y, h', k, c) ← holed c (c.home x)
        let c := { c.lose y with holes := (x, h') :: (c.holes.erase (y, h')).erase (x, h), here := c.here.erase y }
        let (e, p) ← body fuel c
        return (k (.bind (← fresh) .other (.fill (.var h .hole) (counted y)) e), p)
      fill fuel c
    | 18 => do
      if let some (x, n) ← pick (c.closures.filter fun (x, _) => c.usable x) then
        if ← chance 2 then
          -- Asked for its code; in the branch that knows it, what it captured is lent.
          let (t, y, z) := (← fresh, ← fresh, ← fresh)
          let lent := .bind z .counted (.field (counted x) 2) <| .bind y .other (runtime "fx_size" [counted z] (lent := 1)) (.ret .none)
          let arm := if c.static x then .ret .none else lent
          let (e, p) ← body fuel c
          return (.bind t .other (.holds (counted x) (if ← chance 4 then "main" else "code")) <|
            .bind (← fresh) .other (.cond (.var t .other) arm (.ret .none)) e, p)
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
      return (k (.bind x .counted (.closure [f.name] .heap as) e), p)
    | _ => do
      match ← below 3 with
      | 0 => do
        let some x ← pick c.lendable | body fuel c
        let y ← fresh
        let (e, p) ← body fuel c
        return (.bind y .other (runtime "fx_size" [counted x] (lent := 1)) e, p)
      | 1 => do
        -- Each operand is taken over or lent. One that is lent has to be there without those taken over.
        let lends ← below 4
        let (as, k, c) ← operands c (([0, 1].filter (!lends.testBit ·)).length)
        let mut (all, left, lent) := (#[], as, 0)
        for i in [0, 1] do
          if !lends.testBit i then all := all.push (left.headD .none); left := left.tail
          else if let some x ← pick c.lendable then all := all.push (counted x); lent := lent + 2 ^ i
          else all := all.push .none
        let (e, p) ← result fuel c (runtime "fx_concat" all.toList (lent := lent) (aborts := c.aborts)) c.aborts
        return (k e, p)
      | _ => do
        let some x ← pick (c.spare.filter c.plain) | body fuel c
        let y ← fresh
        let (e, p) ← body fuel { c.take x |>.give y with
          homes := (y, c.home x) :: c.homes
          arity := c.arity.filterMap fun (z, n) => if z = x then some (y, n) else none
          closures := c.closures.filterMap fun (z, n) => if z = x then some (y, n) else none }
        return (.bind y .counted (.move (counted x)) e, p)

partial def read (c : Ctx) (x : Var) (n : Nat) : G (Code × Ctx) := do
  let i ← below n
  if ← chance 8 then return (.bind (← fresh) .other (.field (counted x) i), c)
  if (c.reads.lookup (x, i)).isSome then return (id, c)
  let f ← fresh
  let c := { c with reads := ((x, i), f) :: c.reads, known := f :: c.known, homes := (f, c.home x) :: c.homes }
  let c := if c.free.contains x then { c with free := f :: c.free } else { c with lent := (f, x) :: c.lent }
  return (.bind f .counted (.field (counted x) i), c)

/-- What the branches leave owned: the goal, the cells whose holes are open, some of the rest. -/
partial def keep (c : Ctx) : G (List Var) := do
  let rest ← (excess c).filterM fun x => return c.holes.any (·.1 = x) || (← chance 2)
  return c.goal ++ rest

partial def branch (fuel : Nat) (c : Ctx) (r : List Expr → Rhs) (n : Nat) (enter : Nat → Ctx → Ctx) : G (Expr × Bool) := do
  let goal ← keep c
  let ret := (← pick ([.heap, .heap, .own] ++ if c.dest then [.dest, .dest, .mixed] else [])).getD .heap
  let mut (es, pending) := (#[], false)
  for i in [0:n] do
    let (e, p) ← body (fuel / 2) (enter i { c with goal, here := [], ret })
    es := es.push e; pending := pending || p
  let x ← fresh
  let (e, p) ← after (fuel - 1) { c with own := goal } x pending ret
  return (.bind x .counted (r es.toList) e, p)

/-- The code after a value `x` was made that is nothing where an abort is pending. -/
partial def after (fuel : Nat) (c : Ctx) (x : Var) (aborts : Bool) (home : Home := .heap)
    (unfilled : List (Var × Var) := []) : G (Expr × Bool) := do
  if aborts then tested fuel c x unfilled home else body fuel (c.gain x home)

partial def result (fuel : Nat) (c : Ctx) (r : Rhs) (aborts : Bool) (home : Home := .heap) : G (Expr × Bool) := do
  let x ← fresh
  let (e, p) ← after fuel c x aborts home (unfilled c r)
  return (.bind x .counted r e, p)

partial def tested (fuel : Nat) (c : Ctx) (x : Var) (unfilled : List (Var × Var)) (home : Home := .heap) : G (Expr × Bool) := do
  if c.todo.isEmpty && (c.here.isEmpty || c.careless = some .hole) && (c.gain x home).fits c.ret x then if ← chance 4 then return ((← dropAll (excess c)) (.ret (counted x)), true)
  let (t, y) := (← fresh, ← fresh)
  let again ← if ← chance 8 then pick (c.values.filter fun x => !c.free.contains x && !unfilled.any (·.1 = x)) else pure none
  let c := again.toList.foldl Ctx.give c
  let early ← (c.spare.filter fun x => c.plain x).filterM fun _ => chance 4
  let c := early.foldl Ctx.take c
  let yes ← cleanUp { c with holes := unfilled ++ c.holes }
  let (no, _) ← body fuel (c.gain x home)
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
  let home := c.home x
  let inner := (c.spare ++ c.free).filter fun y => c.known.contains y && c.plain y && (if home = .any then c.static y else c.fits home y)
  let c' := { c with holes := c.holes.erase (x, h), here := c.here.erase x }
  match ← pick inner with
  | some y => return (.bind u .other (.fill (.var h .hole) (counted y)), c'.take y)
  | none => return (.bind v .counted (.con .heap []) ∘ .bind u .other (.fill (.var h .hole) (counted v)), c')

partial def finish (c : Ctx) : G (Expr × Bool) := do
  if let x :: here := c.here then
    if c.careless = some .hole then if ← chance 2 then return ← finish { c with here }
    let (k, c) ← fillOne c x
    let (e, p) ← finish c
    return (k e, p)
  let some x ← pick (c.readable.filter (c.fits c.ret)) | return ((← dropAll (excess c)) (.ret .none), false)
  let rest := excess c
  if rest.contains x then return ((← dropAll (rest.erase x)) (.ret (counted x)), false)
  if c.free.contains x then return ((← dropAll rest) (.ret (counted x)), false)
  return (.dup x ((← dropAll rest) (.ret (counted x))), false)
end

/-- The names, parameters and aborts of the functions first, then their bodies. -/
def program' (careless : Option Rule) : G Program := do
  let mut fns : List (Fn × Bool) := []
  let mut deals : List (String × Deal) := []
  for i in [0:1 + (← below 3)] do
    let mut params := []
    for _ in [0:← below 3] do params := { var := ← fresh, cls := .counted, borrowed := ← chance 2 } :: params
    if ← chance 2 then
      let (x, h) := (← fresh, ← fresh)
      params := { var := x, cls := .counted, borrowed := ← chance 2 } :: { var := h, cls := .hole, borrowed := false } :: params
    let dest := !(← chance 3)
    let mut deal : Deal := {}
    if dest then deal := { area := ← chance 3, ret := (← pick [.dest, .dest, .dest, .mixed, .heap]).getD .heap }
    for p in params do
      let home := (← pick ([.heap, .heap, .any] ++ if dest then [.dest, .dest] else [])).getD .heap
      -- A hole goes with the cell before it.
      let home := if p.borrowed && !params.any (fun q => q.cls = .hole && q.var = p.var + 1) && (← chance 4) then .lending else home
      let home := if p.cls = .hole then ((deal.homes.head?).map (·.2)).getD .heap else home
      deal := { deal with homes := (p.var, home) :: deal.homes }
    deals := (s!"f{i}", deal) :: deals
    fns := ({ name := s!"f{i}", dest, params, body := default, names := #[] }, ← chance 2) :: fns
  let env := { var := ← fresh, cls := .counted, borrowed := false }
  let arg := { var := ← fresh, cls := .counted, borrowed := false }
  fns := fns ++ [({ name := "code", params := [env, arg], body := default, names := #[] }, true)]
  let start := fun (f : Fn) (aborts : Bool) (fns : List (Fn × Bool)) => Id.run do
    let deal := (deals.lookup f.name).getD {}
    let mut c : Ctx := { fns, aborts, careless, deals, homes := deal.homes, ret := deal.ret, dest := f.dest, area := deal.area }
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
  let (e, _) ← body (2 + (← below 6)) { fns, aborts := true, careless, deals, todo := fns.filter (·.1.name ≠ "code") }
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
partial def at' [Monad m] (f : List (Var × Cls) → Expr → m Expr) (n : Nat) (scope : List (Var × Cls)) (e : Expr) : m (Expr × Option Nat) := do
  if n = 0 then return (← f scope e, none)
  let inner := fun (x : Var × Cls) (es : List Expr) => do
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
    match ← inner (x, c) [t, e, b] with
    | ([t, e, b], l) => return (.bind x c (.cond a t e) b, l)
    | (_, l) => return (e, l)
  | .bind x c (.switch a cs) b =>
    let (es, l) ← inner (x, c) (cs ++ [b])
    return (.bind x c (.switch a es.dropLast) (es.getLastD b), l)
  | .bind x c r b => let (b, l) ← at' f (n - 1) ((x, c) :: scope) b; return (.bind x c r b, l)

def atoms : Rhs → List Atom
  | .move a | .field a _ | .switch a _ | .hole a _ | .holds a _ | .cond a _ _ => [a]
  | .call _ _ as | .catch _ as | .runtime _ _ _ _ as | .con _ as | .lend _ as | .closure _ _ as | .indirect as => as
  | .reuse t as => t :: as
  | .fill h v => [h, v]
  | .prim _ | .panic => []

def withAtoms (r : Rhs) (as : List Atom) : Rhs :=
  let a := as.headD .none
  match r with
  | .move _ => .move a | .field _ i => .field a i | .switch _ cs => .switch a cs | .hole _ i => .hole a i | .holds _ f => .holds a f
  | .cond _ t e => .cond a t e
  | .call f to _ => .call f to as | .catch f _ => .catch f as | .runtime f x y m _ => .runtime f x y m as
  | .con b _ => .con b as | .lend l _ => .lend l as | .closure cs b _ => .closure cs b as | .indirect _ => .indirect as
  | .reuse _ _ => .reuse a (as.drop 1)
  | .fill _ _ => .fill a (as.getD 1 .none)
  | .prim _ | .panic => r

/-- One fault at the head of `e`: with the variables in scope, the later ones more often. -/
def fault (scope : List (Var × Cls)) (e : Expr) : G Expr := do
  let any := fun (c : Cls) => do
    let xs := scope.filter (·.2 = c)
    return (xs[← below (1 + (← below (max 1 xs.length)))]?.map (·.1)).getD 0
  let branched := fun x c r b => do
    -- Made on one side of a branch only, or on both.
    let y ← fresh
    let side := Expr.bind y c r (.ret (.var y c))
    return Expr.bind x c (.cond .none side (if ← chance 3 then side else .ret .none)) b
  match ← below 9, e with
  | 0, _ => if ← chance 5 then return .bind (← fresh) .other (runtime "fx_abort_suspend" []) e else return .dup (← any .counted) e
  | 1, _ => return .drop (← any .counted) e
  | 2, .dup x (.bind y c r b) => return .bind y c r (.dup x b)
  | 2, .drop x (.bind y c r b) => return .bind y c r (.drop x b)
  | 2, .bind y c r (.dup x b) => return .dup x (.bind y c r b)
  | 2, .bind y c r (.drop x b) => return .drop x (.bind y c r b)
  | 2, .bind y c r (.bind y' c' r' b) => return .bind y' c' r' (.bind y c r b)
  | 3, .dup _ b => return .dup (← any .counted) b
  | 3, .drop _ b => return .drop (← any .counted) b
  | 3, .ret (.var _ c) => return .ret (.var (← any c) c)
  | _, .dup _ b | _, .drop _ b => return b
  | 4, .bind x c r b => branched x c r b
  | 5, .bind x c (.runtime f a o m as) b =>
    match f with
    | "fx_aborting" => return .bind x c (.runtime "fx_abort_catch" a o m as) b
    | "fx_abort_catch" => return .bind x c (.runtime "fx_aborting" a o m as) b
    | "fx_concat" => return .bind x c (.runtime f a (← below 4) m as) b
    | _ => return .bind x c (.runtime f a o (← below 4) as) b
  | 5, .bind x c (.cond a t e) b => return .bind x c (.cond a e t) b
  | 5, .bind x c (.switch a cs) b => return .bind x c (.switch a (← shuffle cs)) b
  | 5, .bind x c (.call f to as) b =>
    if ← chance 2 then return .bind x c (.catch f as) b
    return .bind x c (.call f ((← pick ([.heap, .own, .dest].filter (· ≠ to))).getD .heap) as) b
  | 5, .bind x c (.lend l as) b =>
    let i ← below (max 1 as.length)
    return .bind x c (if ← chance 2 then .con .own as else .lend (l ^^^ 2 ^ i) as) b
  | 5, .bind x c (.con place as) b => if ← chance 4 then return .bind x c (.lend (1 + (← below 3)) as) b else return .bind x c (.con ((← pick ([.heap, .own, .dest].filter (· ≠ place))).getD .heap) as) b
  | 5, .bind x c (.hole a i) b => return .bind x c (.hole a (1 - i)) b
  | 5, .bind x c (.fill h v) b => branched x c (.fill h v) b
  | 5, .bind x c (.field a i) b => return .bind x c (.field a (1 - i)) b
  | 6, .bind x c r b =>
    let some i ← pick (List.range (atoms r).length) | return b
    let a := match (atoms r)[i]? with
      | some (.var _ c) => do return Atom.var (← any c) c
      | _ => do return Atom.bool (← chance 2)
    let as := (atoms r).set i (← a)
    return .bind x c (withAtoms r as) b
  | 7, .bind x c r b => do let y ← fresh; return .bind y c r (.bind x c r b)
  | _, .bind _ _ _ b => return b
  | _, .ret _ => return .ret .none

def total (p : Program) : Nat := (p.fns.map fun f => size f.body).sum

/-- `f` applied to the `n`th part of a program. -/
def change [Monad m] (f : List (Var × Cls) → Expr → m Expr) (n : Nat) (p : Program) : m Program := do
  let mut (fns, left) := (#[], some n)
  for g in p.fns do
    match left with
    | some n => let (body, l) ← at' f n (g.params.map fun q => (q.var, q.cls)) g.body; fns := fns.push { g with body }; left := l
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

def showPlace : Place → String
  | .heap => "" | .own => "frame " | .dest => "dest "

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
      | .call f to _ => s!"{showPlace to}{f} {as}\n" | .catch f _ => s!"catch {f} {as}\n"
      | .runtime f a b m _ => s!"{f} {as}{if m ≠ 0 then s!" mask {m}" else ""}{if a then " aborts" else ""}{if b ≠ 0 then s!" lent {b}" else ""}\n"
      | .con f _ => s!"{showPlace f}cell {as}\n"
      | .lend l _ => s!"frame cell {as} lent {l}\n"
      | .closure cs _ _ => s!"closure {cs} {as}\n" | .indirect _ => s!"indirect {as}\n"
      | .field _ i => s!"{as}.{i}\n" | .hole _ i => s!"hole {as}.{i}\n" | .holds _ f => s!"holds {f} {as}\n"
      | .reuse _ _ => s!"reuse {as}\n" | .fill _ _ => s!"fill {as}\n" | .panic => "panic\n") ++ showExpr pad b

def showProgram (p : Program) : String :=
  String.join <| p.fns.map fun f =>
    s!"{if f.dest then "dest " else ""}{f.name}({", ".intercalate (f.params.map fun q => (if q.borrowed then "borrowed " else "") ++ showAtom (.var q.var q.cls))})\n" ++ showExpr "  " f.body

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
  let mut did : List (String × Nat) := []
  let bump := fun (t : List (String × Nat)) k => (k, (t.lookup k).getD 0 + 1) :: t.filter (·.1 ≠ k)
  let mut seen : List String := []
  let known := Fixed.Counting.Examples.right.filterMap fun (n, fns) => (Fixed.Counting.Examples.parsed n fns)
  for _ in [0:count] do
    let (p, g) := (program' none).run { gen with fresh := 0 }
    let run := paths p limit
    right := bump right (kind run)
    did := run.did.foldl bump did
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
    for i in [0:9] do
      let (q, g') := (if i < 3 then broken p else if i < 6 then do
          let h := (← pick known).getD p
          modify ({ · with fresh := (h.fns.map (·.names.size)).foldl max 0 })
          broken h
        else do
        modify ({ · with fresh := 0 }); program' (← pick [.hole, .abort, .token, .blank, .gone, .place, .place, .second])).run g
      g := g'
      let accepted := (program q).isEmpty
      let run := paths q limit
      tally := bump tally s!"{if accepted then "accepted" else "rejected"}, {kind run}"
      if accepted then did := run.did.foldl bump did
      if accepted then if let some (what, _) := run.bad then
        faults := faults + 1
        unless seen.contains what do
          seen := what :: seen
          let small := shrink (fun q => (program q).isEmpty && (paths q limit).bad.any (·.1 = what)) q
          println! "accepted, but wrong: {what}, bits {(paths small limit).bad.map (·.2)}\n{showProgram small}"
    gen := g
  for (what, counts) in [("right programs", right), ("suspect programs", tally), ("accepted programs that ran well with", did)] do
    println! "{what}:"
    for (k, n) in counts.mergeSort (·.1 ≤ ·.1) do println! "  {n} {k}"
  -- The programs are there to do each of these.
  let all := ["a call given an area", "a call given its caller's destination", "a call given null", "a frame cell with a hole", "a hole of an outer frame filled",
    "a closure asked for its code", "a frame cell taken without a test", "a loan read"]
  if count ≥ 1000 then for what in all do
    if (did.lookup what).isNone then println! "no program does this: {what}"; return 1
  return if faults = 0 then 0 else 1
