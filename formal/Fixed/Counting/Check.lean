import Fixed.Counting.Code
import Std.Data.HashMap
import Std.Data.HashSet

/- What `legal` of `Memory/Runtime/Machine.lean` asks of a call, decided for counted Core without
   running it. The state says, at each point of a function, which references the function owns, what
   it only borrows and from where, and whether an abort may be pending. -/
namespace Fixed.Counting

/-- Whether an abort may be pending. In `maybe zs`, if one is, the variables `zs` hold no reference. -/
inductive Pending where
  | no
  | maybe (zeros : List Var)
  | yes
  deriving Repr, Inhabited, BEq

/-- What holds of a value on every path that leads here; to forget a fact is always safe. A destination is an
    area or null, so a cell made in it is a frame cell or a heap cell, and code that does not know counts it. -/
structure Facts where
  /-- No count changes it: a static or a frame cell, or no reference. -/
  free : Bool := false
  /-- It is no frame cell. -/
  lasting : Bool := true
  /-- Static, or a cell of this function's destination: `free` and `long` where that is an area. -/
  dest : Bool := false
  /-- It lives as long as the scope of the destination, or is no frame cell where that is null. -/
  long : Bool := true
  /-- It outlives this call. -/
  outlives : Bool := true
  /-- Static, or a cell of the function's own frame; so is all that it reaches. -/
  mine : Bool := false
  /-- Static, or of the area of one of these arguments, and so is all that it reaches: `Sig.apart` says which
      arguments may be of different ones. -/
  from' : Option (List Nat) := none
  /-- It is a cell that borrows what it holds, or a part of one. No count says how long that lives, so it is only read,
      while its owners live: a second reference to it would not keep them. -/
  lends : Bool := false
  deriving BEq, Repr, Inhabited

def Facts.both (a b : Facts) : Facts :=
  { free := a.free && b.free, lasting := a.lasting && b.lasting, dest := a.dest && b.dest, long := a.long && b.long
    outlives := a.outlives && b.outlives, mine := a.mine && b.mine
    from' := do let is ← a.from'; return is.foldr .insert (← b.from')
    lends := a.lends || b.lends }

/-- What holds of a value of which `a` and `b` both hold. -/
def Facts.also (a b : Facts) : Facts :=
  { free := a.free || b.free, lasting := a.lasting || b.lasting, dest := a.dest || b.dest, long := a.long || b.long
    outlives := a.outlives || b.outlives, mine := a.mine || b.mine, from' := a.from' <|> b.from'
    lends := a.lends || b.lends }

def static : Facts := { free := true, dest := true, mine := true, from' := some [] }

def Facts.isStatic (f : Facts) : Bool := f.free && f.lasting

/-- Both come from arguments of one area, of which some pairs may not be (`apart`). -/
def together (apart : List (Nat × Nat)) (v w : Facts) : Bool :=
  match v.from', w.from' with
  | some is, some js => is.all fun i => js.all fun j => !apart.contains (min i j, max i j)
  | _, _ => false

/-- No cell that one of the two reaches is of another area than one that the other reaches, the heap being one. -/
def near (apart : List (Nat × Nat)) (v w : Facts) : Bool :=
  v.isStatic || w.isStatic || v.lasting && w.lasting || v.mine && w.mine || together apart v w

/-- Whether a cell may hold a value, by what is known of the two (Rules MM4.1, MM4.2). A heap cell holds no
    frame cell, which it may outlive; a frame cell nothing counted, as its reset gives nothing up. A cell of the
    area of an argument holds cells of that area, which is on the heap or on a frame as a whole. -/
def holds (apart : List (Nat × Nat)) (cell v : Facts) : Bool :=
  v.free && v.lasting || cell.lasting && v.lasting || cell.dest && v.dest || !cell.outlives && v.free ||
    together apart cell v

/-- What a function given `to` knows of an argument. A hole has the facts of its cell. -/
def Facts.sent (f : Facts) (to : Place) (hole : Bool) : Facts :=
  match to with
  | .heap => { free := f.free, lasting := f.lasting, dest := f.lasting, long := f.lasting, lends := f.lends }
  | .own => { free := f.free, lasting := f.lasting, dest := if hole then !f.outlives else f.free, lends := f.lends }
  | .dest => { f with outlives := true }

/-- What its caller knows of the result of a function that was given `to`; `area`: the caller's own
    destination is one. -/
def Facts.got (f : Facts) (to : Place) (area : Bool) : Facts :=
  match to with
  | .heap => { free := f.free, lasting := f.long, long := f.long, outlives := f.long }
  | .own => { free := f.free || f.dest, lasting := f.lasting, long := f.lasting, outlives := f.lasting }
  | .dest => { f with free := f.free || f.dest && area, outlives := f.long }

/-- What a test asked: whether an abort is pending, whether the handler caught one, which ends it, or whether the
    program yields to a handler (`fx_yielding`). It never does while an abort is pending: a yield starts with none,
    and an abort clears one (`spec/memory_management.md` §14, "Abort across a yield"). -/
inductive Test where
  | aborting | caught | yielding

structure State where
  /-- The references owned, by the variable that names each, as often as it owns one. -/
  own : List Var := []
  /-- Another name for the same value. -/
  same : List (Var × Var) := []
  /-- A value read out of another, alive at least as long as the other is held. -/
  lender : List (Var × Var) := []
  /-- The others that it is a part of on some path. -/
  also : List (Var × List Var) := []
  /-- Values that may share a frame cell, by more than what one was read out of: the first is a part of the second. -/
  within : List (Var × Var) := []
  /-- The variable that holds field `slot` of a variable. -/
  part : List ((Var × Nat) × Var) := []
  /-- Values no count changes: static and frame cells, and what is no reference. A frame cell that is moved
      into another cell with a hole still open leaves the list until that is filled. -/
  free : List Var := []
  /-- A cell of the function's own frame may have been filled with one of another area. -/
  mixed : Bool := false
  /-- What else is known of a value; `known` reads it. -/
  facts : List (Var × Facts) := []
  /-- Reuse tokens. -/
  tokens : List Var := []
  /-- Values that are the marker of a hole. -/
  markers : List Var := []
  /-- The holes not yet filled: a cell's slot, or, after `Rhs.Hole`, the variable of its address. -/
  open' : List (Var × Option Nat) := []
  /-- Cells that may have an unfilled hole if an abort is pending: the callee that aborted had it. -/
  unsure : List Var := []
  /-- Fields built with a constant, which may stand for a hole of a type the code does not know. -/
  blanks : List (Var × Nat) := []
  pending : Pending := .no
  /-- Aborts set aside by `fx_abort_suspend`. -/
  kept : List Pending := []
  /-- The variables that hold the result of a test. -/
  tests : List (Var × Test) := []
  /-- What a branch gives, where that is owned before it too: handed over, or lent, as the other branches ask. -/
  gives : Option (Atom × Facts) := none
  deriving Inhabited

/-- What the checker assumes of a function until it finds otherwise. -/
structure Sig where
  params : List Param
  /-- What holds of the argument at every call. -/
  facts : List Facts
  ret : Facts := static
  dest : Bool := false
  /-- It lends its result, a part of these parameters. -/
  lends : Bool := false
  source : List Nat := []
  /-- The pairs of arguments, the smaller first, that may lie in different areas at a call; one and itself, where its
      cells may be of several. -/
  apart : List (Nat × Nat) := []
  /-- The arguments whose cells it may take without a test: on a frame too, nobody reads one after that. -/
  spent : List Nat := []
  /-- The arguments that may share a frame cell with the result. -/
  shares : List Nat := []
  /-- Its destination is an area at every call. -/
  area : Bool := false
  /-- Entered with no abort pending, it leaves none. -/
  quiet : Bool := true
  deriving Inhabited

inductive Demotion where
  | param (f : String) (i : Nat) (known : Facts) | ret (f : String) (known : Facts) | area (f : String) | quiet (f : String)
  | source (f : String) (i : Nat) | apart (f : String) (pair : Nat × Nat) | spent (f : String) (i : Nat)
  | shares (f : String) (i : Nat)
  deriving Repr, Inhabited

structure Global where
  sigs : Std.HashMap String Sig
  /-- Whether any function records an abort. -/
  aborts : Bool
  /-- The function checked. -/
  self : Fn

/-- What is assumed of the function checked. -/
def Global.sig (g : Global) : Sig := g.sigs.getD g.self.name default

abbrev M := ExceptT String (StateM (Array Demotion))

def demote (d : Demotion) : M Unit := modify (·.push d)

variable (g : Global) (names : Array String)

def shown (x : Var) : String := names.getD x "?"

def State.root (s : State) (x : Var) : Var := (s.same.lookup x).getD x

def State.isFree (s : State) (x : Var) : Bool := s.free.contains (s.root x)

def State.known (s : State) (x : Var) : Facts :=
  let f := (s.facts.lookup (s.root x)).getD {}
  let free := s.isFree x
  { f with free, dest := f.dest || free && f.lasting, mine := f.mine && !s.mixed || free && f.lasting }

/-- What `x` was read out of. -/
def State.lenders (s : State) (x : Var) : List Var := (s.lender.lookup x).toList ++ (s.also.lookup x).getD []

/-- Alive: owned, uncounted, or borrowed from what is alive. -/
def State.usable (s : State) : Nat → Var → Bool
  | 0, _ => false
  | n + 1, x =>
    let r := s.root x
    let ys := s.lenders r
    s.own.contains r || s.free.contains r || !ys.isEmpty && ys.all (s.usable n)

def fuel : Nat := 10000

/-- The caller's own: a borrowed parameter's lender. -/
def outer : Var := 1000000000

/-- The variable that owns `x`: itself, or the first owner it is read out of or was moved into. -/
def State.owner (s : State) : Nat → Var → Var
  | 0, x => x
  | n + 1, x =>
    let r := s.root x
    if s.own.contains r || s.free.contains r then r else match s.lender.lookup r with
      | some y => if y = outer then r else s.owner n y
      | none => r

/-- The values `x` is a part of, or is: those that `ends` holds of, or that are read out of no other. -/
def State.origins (s : State) (ends : Var → Bool) : Nat → Var → List Var
  | 0, x => [x]
  | n + 1, x =>
    let r := s.root x
    let ys := (s.lenders r).filter (· ≠ outer)
    if ends r || ys.isEmpty then [r] else ys.flatMap (s.origins ends n)

/-- The variables that own `x`, one for each value that it may be a part of. -/
def State.owners (s : State) (x : Var) : List Var := s.origins (fun r => s.own.contains r || s.free.contains r) fuel x

/-- Each field read, with what it was read out of, where the two may share a frame cell. -/
def State.reads (s : State) : List (Var × Var) :=
  (s.part.map fun ((y, _), z) => (z, y)).filter fun (z, y) => !(s.known z).lasting && !(s.known y).lasting

/-- The other pairs of values that may share a frame cell, the first a part of the second. -/
def State.links (s : State) : List (Var × Var) :=
  let lent := (s.lender ++ s.also.flatMap fun (z, ys) => ys.map (z, ·)).filter fun (z, y) =>
    !(s.known z).lasting && !(s.known y).lasting && !s.part.any fun ((y', _), z') => z' = z && y' = y
  s.within ++ lent

/-- `seen`, and what the pairs lead to from there, in either direction. A value marked was reached from a field read
    out of it: its other fields are other cells. -/
partial def linked (links reads : List (Var × Var)) (seen : List (Var × Bool)) : List (Var × Bool) :=
  let more := seen.flatMap fun (x, field) =>
    links.filterMap (fun (z, y) => if z = x then some (y, false) else if y = x then some (z, false) else none) ++
      reads.filterMap fun (z, y) => if z = x then some (y, true) else if y = x && !field then some (z, false) else none
  let more := more.eraseDups.filter fun (y, field) => !seen.contains (y, false) && !(field && seen.contains (y, true))
  if more.isEmpty then seen else linked links reads (more ++ seen)

/-- What may reach a cell of `x`; with `deep` unset, `x` itself: then its parts are left out. -/
def State.kin (s : State) (x : Var) (deep : Bool) : List Var :=
  let r := s.root x
  let up := List.filter fun (_, y) => deep || y ≠ r
  (linked (up s.links) (up s.reads) [(r, false)]).map (·.1)

/-- `x` may share frame cells with each of `ys`, or be one of them. -/
def State.tie (s : State) (x : Var) (ys : List Var) : State :=
  { s with within := (ys.filter fun y => !(s.known y).lasting).flatMap (fun y => [(s.root y, x), (x, s.root y)]) ++ s.within }

/-- `x` may reach an unfilled hole. A cell with one has one reference, so what reaches it holds it. -/
def State.holed (s : State) (x : Var) : Bool :=
  !s.open'.isEmpty && (let ys := s.owners x; s.open'.any fun (y, _) => ys.contains (s.owner fuel y))

/-- The holes of cells not given up yet. -/
def State.unfilled (s : State) : List (Var × Option Nat) := s.open'.filter (s.usable fuel ·.1)

/-- `x` is one of the `params`, or in one, which the caller goes on using. -/
def State.lent (s : State) (params : List Param) : Nat → Var → Bool
  | 0, _ => false
  | n + 1, x => let r := s.root x; params.any (·.var = r) || (s.lender.lookup r).any (s.lent params n)

/-- The frame cells with one of the `holes` are given up, as a counted one would be dropped; but for holes in
    `params`. -/
def State.forsake (s : State) (params : List Param) (holes : List (Var × Option Nat)) : State :=
  let gone := (holes.filter fun (y, _) => !s.lent params fuel y).map fun (y, _) => s.owner fuel y
  { s with free := s.free.filter (!gone.contains ·) }

/-- An abort is pending: what it may have left unfilled is a hole. -/
def State.aborted (s : State) : State := { s with open' := s.unsure.map (·, none) ++ s.open', unsure := [] }

def need (s : State) (x : Var) (what : String) : M Unit := do
  unless s.usable fuel x do throw s!"{shown names x} {what} after its last reference is gone"
  if s.tokens.contains (s.root x) then throw s!"{shown names x}, a reuse token, {what}"

/-- Give up one owned reference to `x`. Where no count shows it, a second one may stay: no field of the cell
    becomes a hole any more. -/
def take (s : State) (x : Var) (what : String) : M State := do
  let r := s.root x
  if s.free.contains r then return { s with blanks := s.blanks.filter (·.1 ≠ r) }
  unless s.own.contains r do throw s!"{shown names x} {what}, but it is not owned"
  return { s with own := s.own.erase r }

def takeAtom (s : State) (a : Atom) (what : String) : M State :=
  match a with
  | .var x .words =>
    -- Several words that are lent: nobody made a reference for any of them.
    if (s.lender.lookup (s.root x)).isSome then throw s!"{shown names x} {what}, but it is lent" else return s
  | .var x .counted => do
    if s.tokens.contains (s.root x) then throw s!"{shown names x}, a reuse token, {what}"
    take names s x what
  | _ => return s

/-- What leaves this code, or is read by other code, has no unfilled hole. -/
def filled (s : State) (a : Atom) (what : String) : M Unit := do
  if let .var x .counted := a then if s.holed x then throw s!"{shown names x} {what} with an unfilled hole"

def takeAll (s : State) (as : List Atom) (what : String) : M State :=
  as.foldlM (fun s a => takeAtom names s a what) s

/-- Of several words, what was noted of them; nothing counts any that was not. -/
def known (s : State) : Atom → Facts
  | .var x .counted => s.known x
  | .var x .words => if (s.facts.lookup (s.root x)).isSome then s.known x else static
  | _ => static

def give (s : State) (x : Var) (c : Cls) (f : Facts := {}) : State :=
  if c = .counted then
    let s := { s with facts := (x, f) :: s.facts }
    if f.free then { s with free := x :: s.free } else { s with own := x :: s.own }
  -- Several words have owners that nothing names here.
  else if c = .words then { s with facts := (x, { f with free := false }) :: s.facts }
  else s

/-- `x` is read out of `ys`, or is a part of one of them: of nothing, it is a constant. -/
def borrow (s : State) (x : Var) (ys : List Var) : State :=
  let ys := ys.map s.root
  let known := ys.foldl (fun f y => f.both (s.known y)) static
  let s := { s with facts := (x, known) :: s.facts, free := if known.free then x :: s.free else s.free }
  match ys with
  | [] => s
  | y :: more => { s with lender := (x, y) :: s.lender, also := if more.isEmpty then s.also else (x, more) :: s.also }

/-- After `x` was moved into cell `into`: what still names it borrows it from there. A frame cell with an
    open hole moves as a counted one does, so that `holed` finds who holds it. -/
def lend (s : State) (into : Var) (a : Atom) : State :=
  match a with
  | .var x .counted =>
    let r := s.root x
    let moved := s.free.contains r && s.aborted.holed r
    let s := if (s.known r).lasting then s else
      { s with within := (r, into) :: s.links.filter (fun l => l.1 = r && !s.within.contains l) ++ s.within }
    if s.usable fuel r && !moved then s else
      { s with lender := (r, into) :: s.lender.filter (·.1 ≠ r), free := if moved then s.free.filter (· ≠ r) else s.free }
  | _ => s

/-- After a fill: what a frame cell without open holes holds is uncounted, as it is. -/
def settle (s : State) : State :=
  { s with free := (s.lender.filterMap fun (z, _) =>
      let free := fun y => y ≠ s.root z && s.free.contains y && !s.aborted.holed y && !(s.known z).lends
      if (s.owners z).all free then some z else none) ++ s.free }

/-- `a` goes into a cell of which `cell` is known. -/
def store (s : State) (cell : Facts) (a : Atom) : M Unit := do
  if let .var x .counted := a then
    let v := s.known x
    if v.lends then throw s!"{shown names x}, which borrows, is stored in a cell that does not borrow it"
    unless s.markers.contains (s.root x) || holds g.sig.apart cell v do
      throw <| if !cell.lasting && !v.free then
        s!"{shown names x}, a counted reference, is stored in a cell that may be on a frame"
      else s!"{shown names x}, which may be on a frame, is stored in a cell that may outlive it"

/-- What goes where nothing is known of its use is no frame cell. -/
def lasts (s : State) (a : Atom) (what : String) : M Unit := do
  if let .var x .counted := a then unless (s.known x).lasting do throw s!"{shown names x}, which may be on a frame, {what}"

/-- `y` may be taken without a test: on a frame too it is gone then, with what it is a part of, and with its parts if
    a callee takes it (`deep`), which may take them as well. -/
def spend (s : State) (y : Var) (deep : Bool) : M State := do
  if (s.known y).lasting then return s
  let gone := s.kin y deep
  for (p, i) in g.self.params.zipIdx do if gone.contains p.var then
    if p.borrowed then throw s!"{shown names y}, which is lent, is reused without a test"
    unless g.sig.spent.contains i do demote (.spent g.self.name i)
  return { s with free := s.free.filter fun z => (s.known z).isStatic || !gone.contains z }

/-- A cell `x` with fields `as`, in the memory of a cell of which `old` is known if that was taken without a test;
    `area`: this function's destination is one. -/
def build (s : State) (x : Var) (place : Place) (area : Bool) (as : List Atom) (old : Option Facts := none) : M State := do
  let marker := fun (a : Atom) => match a with | .var y _ => s.markers.contains (s.root y) | _ => false
  let blanks := (as.zipIdx.filter fun (a, _) => match a with | .var _ _ => false | _ => true).map fun (_, i) => (x, i)
  let holes := (as.zipIdx.filter fun (a, _) => marker a).map fun (_, i) => (x, some i)
  let cell : Facts := if as.isEmpty then static else old.getD <| match place with
    | .heap => {}
    | .own => { free := true, lasting := false, long := false, outlives := false, mine := as.all fun a => marker a || (known s a).mine }
    | .dest => { free := area, lasting := false, dest := true }
  for a in as do store g names s cell a
  let s1 ← takeAll names s as "is stored"
  let s2 := give s1 x .counted cell
  let s3 := as.foldl (fun s a => if marker a then s else lend s x a) s2
  return { s3 with open' := holes ++ s3.open', blanks := blanks ++ s3.blanks }

/-- A frame cell `x` that borrows the fields that `lent` names. It lives as long as all they are read out of, so
    nothing reads it, or a part of it, once an owner has given up its reference. -/
def buildLent (s : State) (x : Var) (lent : Nat) (as : List Atom) : M State := do
  let borrowed := fun (a : Atom) (i : Nat) => match a with
    | .var _ .counted => lent.testBit i
    | _ => false
  let ys := as.zipIdx.filterMap fun (a, i) => match a with | .var y _ => if borrowed a i then some y else none | _ => none
  let kept := (as.zipIdx.filter fun (a, i) => !borrowed a i).map (·.1)
  for a in as do
    if let .var y _ := a then if s.markers.contains (s.root y) then throw s!"{shown names x} borrows, and has a hole"
  for y in ys do
    filled names s (.var y .counted) "is lent to a cell"
  for a in kept do store g names s { free := true, lasting := false, long := false, outlives := false } a
  let s ← takeAll names s kept "is stored"
  for y in ys do need names s y "is lent to a cell"
  -- A frame cell in it may be built again in place, where nothing else holds it: that too ends what reads `x`.
  let mine := kept.filterMap fun a => match a with
    | .var y .counted => if (s.known y).lasting then none else some y
    | _ => none
  let s := borrow s x (ys ++ mine)
  return { s with
    facts := (x, { lasting := false, long := false, outlives := false, lends := true }) :: s.facts
    free := if ys.isEmpty then x :: s.free else s.free.filter (· ≠ x) }

/-- Whether `x`, several words, is lent: no owner is known of others. -/
def lentWords (s : State) (x : Var) : Bool := (s.lender.lookup (s.root x)).isSome || s.isFree x

def enter (s : State) (what : String) : M Unit := do
  unless s.pending == .no do throw s!"{what} while an abort may be pending"

/-- Arguments of a call: the consumed ones given up, the borrowed ones alive after that. A hole's
    address goes with the parameter before it, which holds the cell. `jump`: a call of the function itself
    in tail position, which ends its scope before the next one begins (Rule MM5.1). -/
def pass (s : State) (f : String) (sig : Sig) (to : Place) (jump : Bool) (as : List Atom) : M State := do
  unless as.length = sig.params.length do throw s!"{f} called with {as.length} arguments"
  let holders := (as.zip (as.drop 1)).map fun (_, b) => match b with | .var _ .hole => true | _ => false
  for (a, holder) in as.zip (holders ++ [false]) do unless holder do filled names s a s!"is passed to {f}"
  let mut s := s
  for (((a, p), assumed), i) in ((as.zip sig.params).zip sig.facts).zipIdx do
    let v := match a with | .var h .hole => s.known h | _ => known s a
    if jump ∧ ¬ v.outlives then throw s!"an argument for {(sig.params.getD i default).var |> shown names} is a cell of the frame that ends"
    let sent := v.sent to (p.cls = .hole)
    let sent := { sent with mine := v.isStatic, from' := some [i] }
    if p.cls ≠ .other ∧ assumed.both sent != assumed then demote (.param f i sent)
    if p.cls ≠ .other then
      for ((b, q), j) in ((as.zip sig.params).zipIdx).drop i do
        let w := match b with | .var h .hole => s.known h | _ => known s b
        if q.cls ≠ .other ∧ !sig.apart.contains (i, j) ∧ !near g.sig.apart v w then demote (.apart f (i, j))
    if let .var h .hole := a then
      unless s.open'.contains (s.root h, none) do throw s!"hole {shown names h} passed twice"
      let keeper := match as[i - 1]? with | some (.var k .counted) => s.root k | _ => outer
      unless s.usable fuel h ∧ s.owner fuel h = keeper do
        throw s!"hole {shown names h} passed without the value that holds it"
      s := { s with open' := s.open'.erase (s.root h, none), unsure := (s.lender.lookup (s.root h)).toList ++ s.unsure }
  for (a, holder) in as.zip holders do if holder then filled names s a s!"is passed to {f}"
  -- What one parameter takes without a test, no other one is given: not the cell, nor what shares one with it.
  for (a, i) in as.zipIdx do
    if let .var x .counted := a then if sig.spent.contains i && !(s.known x).lasting then
      for (b, j) in as.zipIdx do
        if let .var y .counted := b then
          if i ≠ j && !(s.known y).isStatic && (s.kin x true).contains (s.root y) then
            throw s!"{shown names y} is passed to {f} beside {shown names x}, which that may reuse without a test"
  for (((a, p), holder), i) in ((as.zip sig.params).zip (holders ++ [false])).zipIdx do
    unless p.borrowed do
      s ← takeAtom names s a s!"is passed to {f}"
      -- The callee may give it up unfilled, which no count shows.
      if let .var x _ := a then if holder then s := { s with free := s.free.filter (· ≠ s.root x) }
      if sig.spent.contains i then if let .var x .counted := a then s ← spend g names s x true
  for (a, p) in as.zip sig.params do
    if p.borrowed then match a with
      | .var x .counted => need names s x s!"is lent to {f}"
      | .var x .words => if lentWords s x then need names s x s!"is lent to {f}"
      | _ => pure ()
  -- The callee may have kept a second reference: no field of it becomes a hole any more.
  let passed := as.filterMap fun a => match a with | .var x _ => some (s.root x) | _ => none
  return { s with blanks := s.blanks.filter (!passed.contains ·.1) }

/-- A variable the runtime's mask names becomes owned: the field `slot` of `x`, read before. -/
def movedOut (s : State) (x : Var) (mask : Nat) : M State := do
  let mut s := s
  for i in [0:32] do
    if mask.testBit i then
      match s.part.lookup (s.root x, i) with
      | some f => unless s.isFree f do s := { s with own := s.root f :: s.own }
      | none => throw s!"field {i} of {shown names x} moved out, but not read"
  return s

def pend (s : State) (x : Var) : State := { s with pending := .maybe [x], tests := [] }

/-- A call of `f`, given `to`, as the value `x`. -/
def call (s : State) (x : Var) (c : Cls) (f : String) (to : Place) (last : Bool) (as : List Atom) : M State := do
  let some sig := g.sigs[f]? | throw s!"unknown function {f}"
  enter s s!"{f} is called"
  if to ≠ .heap && !sig.dest then throw s!"{f} is given a destination, but takes none"
  if to = .dest && !g.self.dest then throw s!"{f} is given its caller's destination, but the caller has none"
  unless to = .own || to = .dest && g.sig.area do if sig.area then demote (.area f)
  let jump := last && f == g.self.name
  if jump && to = .own then throw s!"{f} is given the frame that ends"
  let given := as.map fun a => match a with | .var h .hole => s.known h | _ => known s a
  -- What the function makes in this frame may hold what it is given of an outer one.
  let pure := given.all fun v => v.mine || !v.free
  let back := match sig.ret.from' with
    | some is => (is.map (given.getD · {})).foldl Facts.both static
    | none => { lasting := false, long := false, outlives := false }
  let framed := as.zipIdx.filterMap fun | (.var y .counted, i) => if (s.known y).lasting then none else some (s.root y, i) | _ => none
  let s ← pass g names s f sig to jump as
  let s := { s with mixed := s.mixed || !pure && as.any fun | .var _ .hole => true | _ => false }
  let s := if sig.lends ∧ (c = .counted ∨ c = .words) then
      borrow s x (sig.source.filterMap fun i => match (as[i]? : Option Atom) with
        | some (.var y .counted) => some y
        | some (.var y .words) => if lentWords s y then some y else none
        | _ => none)
    else give s x c (({ sig.ret.got to g.sig.area with mine := to matches .own && sig.ret.dest && pure, from' := none }).also back)
  let s := if (s.known x).lasting then s else s.tie x ((framed.filter (sig.shares.contains ·.2)).map (·.1))
  -- What it was given may be in a hole that it filled.
  let s := as.foldl (fun s a => match a with | .var h .hole => s.tie (s.root h) (framed.map (·.1)) | _ => s) s
  return if sig.quiet then { s with unsure := [] } else pend s x

def isPanic (f : String) : Bool := f.startsWith "fx_panic" && f ≠ "fx_panic_begin"

/-- What some states own and others do not, or not as often. -/
def uneven (ends : List State) : Option Var :=
  (ends.flatMap (·.own)).eraseDups.find? fun z =>
    let counts := (ends.filter (!·.free.contains z)).map (·.own.count z)
    !(counts.all (· = counts.headD 0) && ends.all fun t => !t.free.contains z || t.pending != .no)

mutual
/-- The state after `e`, a branch or a body, with its result given to `out`; `none` where `e` never
    ends. `out` answers what is known of the result. `tail`: it is the result of the function. -/
partial def expr (s : State) (tail : Bool) (out : Atom → State → M (State × Facts)) : Expr → M (Option (State × Facts))
  | .ret a => some <$> out a s
  | .dup x body => do
    need names s x "is duplicated"
    filled names s.aborted (.var x .counted) "is duplicated"
    if (s.known x).lends then throw s!"{shown names x} is duplicated, but it is, or is in, a cell that borrows"
    let r := s.root x
    let s := { s with blanks := s.blanks.filter (·.1 ≠ r) }
    expr (if s.free.contains r then s else { s with own := r :: s.own }) tail out body
  | .drop x body => do
    let s ← take names s x "is dropped"
    expr s tail out body
  | .bind x c r body => do
    if let .runtime "fx_abort_catch" .. := r then
      let tested := match body with | .bind _ _ (.cond (.var y _) _ _) _ => y == x | _ => false
      unless tested do throw "a handler does not test whether it caught an abort"
    let last := tail && match body with | .ret (.var y _) => y = x | _ => false
    match ← rhs s x c last r with
    | none => return none
    | some s => expr s tail out body

/-- `last`: `x` is the result of the function. -/
partial def rhs (s : State) (x : Var) (c : Cls) (last : Bool) : Rhs → M (Option State)
  | .move a => do
    match a with
    | .var y .counted =>
      if c = .counted then
        if (s.known y).lends then
          need names s y "is renamed"
          return some (borrow s x [y])
        unless s.isFree y || s.own.contains (s.root y) do throw s!"{shown names y} is renamed, but not owned"
        return some { s with same := (x, s.root y) :: s.same }
      else some <$> takeAtom names s a "is converted"
    | _ =>
      let s := give (← takeAtom names s a "is renamed") x c (if c = .words then known s a else static)
      -- A copy of a test's result asks the same.
      return some (match a with
        | .var y _ => match s.tests.lookup y with
          | some t => { s with tests := (x, t) :: s.tests }
          | none => s
        | _ => s)
  | .prim aborts => return some (if aborts then pend s x else s)
  | .call f to as => some <$> call g names s x c f to last as
  | .catch f as => some <$> call g names s x c f .heap false as
  | .indirect as => do
    enter s "a closure or a table entry is called"
    for a in as do
      filled names s a "is passed to unknown code"
      lasts names s a "is passed to unknown code"
    let s ← takeAll names s as "is passed to unknown code"
    let s := give s x c
    return some (if g.aborts then pend s x else s)
  | .holds o _ => do
    if let .var y .counted := o then need names s y "is asked for its code"
    return some s
  | .con place as | .closure _ place as => do
    enter s "a cell is made"
    if place = .dest && !g.self.dest then throw "a cell is made in the destination of a function without one"
    some <$> build g names s x place g.sig.area as
  | .lend lent as => do
    enter s "a cell is made"
    some <$> buildLent g names s x lent as
  | .reuse tok as => do
    enter s "a cell is made"
    match tok with
    | .var t _ =>
      unless s.tokens.contains (s.root t) do throw s!"{shown names t} is reused, but no reuse token"
      let old := (s.facts.lookup (s.root t)).getD {}
      let s ← build g names s x .heap false as old
      let s ← take names s t "is reused"
      return some <| if old.free then s else { s with free := s.free.erase x, own := if s.own.contains x then s.own else x :: s.own }
    | _ => throw "reuse of no variable"
  | .field o i => do
    match o with
    | .var y .counted =>
      need names s y "is read"
      filled names s.aborted o "is read"
      if c ≠ .counted then return some s
      match s.part.lookup (s.root y, i) with
      | some f => return some { s with same := (x, s.root f) :: s.same }
      | none => return some (borrow { s with part := ((s.root y, i), x) :: s.part } x [y])
    -- A word of several that are lent as one, a zero where the call that lends them aborted.
    | .var y .words =>
      if c ≠ .counted then return some s
      need names s y "is read"
      let s := borrow s x [y]
      return some (match s.pending with
        | .maybe zs => if zs.contains y then { s with pending := .maybe (x :: zs) } else s
        | _ => s)
    | _ => return some s
  | .hole cell i => do
    match cell with
    | .var y _ =>
      need names s y "is given a hole"
      let r := s.root y
      unless s.open'.contains (r, some i) || s.blanks.contains (r, i) do throw s!"slot {i} of {shown names y} is no hole"
      return some { s with
        facts := (x, s.known r) :: s.facts, part := s.part.filter (·.1 ≠ (r, i)), open' := (x, none) :: s.open'.erase (r, some i), blanks := s.blanks.erase (r, i), lender := (x, r) :: s.lender }
    | _ => throw "a hole of no cell"
  | .fill h v => do
    match h with
    | .var y _ =>
      let r := s.root y
      unless s.open'.contains (r, none) do throw s!"hole {shown names y} is filled twice"
      unless s.usable fuel y do throw s!"hole {shown names y} is filled after its cell is gone"
      let some cell := s.lender.lookup r | throw "a hole without a cell"
      if let .var z .counted := v then
        if s.owner fuel y = s.root z then throw s!"{shown names z} is filled into itself"
      store g names s (s.known r) v
      let s := { s with mixed := s.mixed || (s.known r).mine && !(known s v).mine }
      let s ← takeAtom names { s with open' := s.open'.erase (r, none) } v "is filled in"
      return some (settle (lend s cell v))
    | _ => throw "a fill of no hole"
  | .panic => return none
  | .runtime f aborts lent mask as => do
    if isPanic f || f == "fx_unreachable" then return none
    -- An array's element is a part of it, as a field of an open instance is.
    let f := if f.startsWith "fx_array_get_" then "fx_open_get" else f
    match f, as with
    | "fx_hole", _ => return some { s with own := x :: s.own, markers := x :: s.markers }
    | "fx_aborting", _ => return some { s with tests := (x, .aborting) :: s.tests }
    | "fx_abort_catch", _ => return some { s with tests := (x, .caught) :: s.tests }
    | "fx_yielding", _ => return some { s with tests := (x, .yielding) :: s.tests }
    | "fx_abort_suspend", _ => return some { s.aborted with kept := s.pending :: s.kept, pending := .no, tests := [] }
    | "fx_abort_resume", _ =>
      match s.kept with
      | k :: ks =>
        let pending := match s.pending, k with | .no, k => k | _, .yes => .yes | _, _ => .maybe []
        return some { s with pending, kept := ks, tests := [] }
      | [] => throw "an abort resumed that was not suspended"
    -- A word of a call's result, which an abort made a zero as it made the result: taken before the test for one too.
    | "fx_word", .var y _ :: _ => do
      match s.pending with
      | .maybe zs =>
        unless zs.contains y do enter s s!"{f} makes a value"
        return some { give s x c with pending := .maybe (x :: zs) }
      | _ =>
        enter s s!"{f} makes a value"
        return some (give s x c)
    | "fx_words_lent", _ => do
      let ys := as.filterMap fun | .var y .counted => some y | _ => none
      for y in ys do need names s y "is lent among other words"
      return some (borrow s x ys)
    | "fx_drop_moved", .var y _ :: _ => do
      if (s.known y).lends then throw s!"{shown names y} is taken apart, but it borrows"
      let s ← take names s y "is taken apart"
      some <$> movedOut names s y mask
    | "fx_open_get", .var y .counted :: _ => do
      need names s y "is read"
      filled names s.aborted (.var y .counted) "is read"
      return some (if c = .counted then borrow s x [y] else s)
    | _, _ =>
      if f.startsWith "fx_reuse" then
        match as with
        | .var y _ :: _ =>
          if (s.known y).lends then throw s!"{shown names y} is taken for reuse, but it borrows"
          let old := s.known y
          let excl := f.startsWith "fx_reuse_excl"
          if excl && !old.lasting then
            unless together g.sig.apart old old do throw s!"{shown names y}, which may be on a frame, is reused without a test"
          let s ← take names s y "is taken for reuse"
          let s ← if excl then spend g names { s with facts := (x, old) :: s.facts } y false else pure s
          let s ← movedOut names s y mask
          return some { s with own := x :: s.own, tokens := x :: s.tokens }
        | _ => throw "reuse of no variable"
      else
        -- It ends a level however the code there ended, and what it gives is owned after an abort too.
        if c = .counted && f != "fx_ev_back" then enter s s!"{f} makes a value"
        for a in as do filled names s.aborted a s!"is passed to {f}"
        let (lends, takes) := lentOf lent as
        -- A text is appended to in place only where its count is 1; none is on a frame, as no `k` makes one.
        unless f.startsWith "fx_str_append" do for a in takes do lasts names s a s!"is passed to {f}"
        -- What is lent has to live though the rest is gone: the runtime may free that before it reads on.
        let s ← takeAll names s takes s!"is passed to {f}"
        for a in lends do match a with
          | .var y .counted => need names s y s!"is lent to {f}"
          | .var y .words => if lentWords s y then need names s y s!"is lent to {f}"
          | _ => pure ()
        -- Several constants are lent, or owned, alike.
        let constant := f == "fx_words" && as.all fun | .var y .counted => s.isFree y && (s.known y).lasting | _ => true
        let s := if constant then { s with free := x :: s.free } else give s x c
        return some (if aborts then pend s x else s)
  | .cond c' t e => do
    match c' with
    | .bool b => branches s x c last [(s, if b then t else e)]
    | .var y _ =>
      match s.tests.lookup y with
      | some .yielding => branches s x c last [({ s with pending := .no, unsure := [] }, t), (s, e)]
      | some test =>
        let still := test matches .aborting
        let zeros := match s.pending with | .maybe zs => zs.map s.root | _ => []
        let gone := { s with free := zeros ++ s.free, own := s.own.filter (!zeros.contains ·) }
        let yes := { gone.aborted with pending := if still then .yes else .no }
        let no := if still then { s with pending := .no, unsure := [] } else s
        branches s x c last (if s.pending == .no then [(s, e)] else if still && s.pending == .yes then [(yes, t)] else [(yes, t), (no, e)])
      | none => branches s x c last [(s, t), (s, e)]
    | .none => branches s x c last [(s, t), (s, e)]
  | .switch v cases => do
    if let .var y .counted := v then need names s y "is matched"
    if cases.isEmpty then return none
    branches s x c last (cases.map (s, ·))

/-- Branches that each give a result to `x`: every one leaves the same references owned, but for the
    values that are zeros there because an abort was pending. The result is lent if a branch gives what it does not
    own: then none may give one that it does. -/
partial def branches (s : State) (x : Var) (c : Cls) (last : Bool) (bs : List (State × Expr)) : M (Option State) := do
  let handed := fun (a : Atom) (known : Facts) (t : State) => do
    let t' ← takeAtom names t a "is a branch's result"
    -- Several words that are not lent have owners that nothing names here.
    let constant := known.free && !(a matches .var _ .words)
    return if constant then { t' with free := x :: t'.free } else match a, t.pending with
      | .var y _, .maybe zs =>
        if (zs.map t.root).contains (t.root y) then { t' with pending := .maybe (x :: zs) } else t'
      | _, _ => t'
  let out := fun (a : Atom) (t : State) => do
    let known := known t a
    let t := { t with tests := [] }
    let t := match a with | .var y _ => t.tie x [y] | _ => t
    filled names t.aborted a "is a branch's result"
    if let .var y .words := a then
      if (t.lender.lookup (t.root y)).isNone && t.isFree y then return ({ t with free := x :: t.free }, known)
    if let .var y _ := a then
      if !t.own.contains (t.root y) && t.usable fuel y then return (borrow t x [y], known)
      if t.own.contains (t.root y) && s.own.contains (t.root y) then return ({ t with gives := some (a, known) }, known)
    return (← handed a known t, known)
  let mut ends : List State := []
  let mut known := static
  for (t, e) in bs do
    if let some (t', f) ← expr t last out e then
      ends := t' :: ends
      known := known.both f
  let given ← ends.mapM fun t => match t.gives with
    | some (a, k) => handed a k { t with gives := none }
    | none => pure t
  let lends := ends.any fun t => t.gives.isNone && (t.lender.lookup x).isSome && !t.free.contains x
  ends := if lends || (uneven given).isSome then ends.map fun t => match t.gives with
      | some (.var y _, _) => borrow { t with gives := none } x [y]
      | _ => t
    else given
  let some first := ends.head? | return none
  unless ends.all (·.kept.length = first.kept.length) do throw "branches leave different aborts suspended"
  -- The holes left open, unless an abort is pending: the same after every branch, and from before it.
  let going := ends.filter (·.pending != .yes)
  let going := going.map fun t => t.forsake g.self.params
    (t.unfilled.filter fun h => !(s.open'.contains h && going.all (·.unfilled.contains h)))
  let one := going.headD first
  let left := (going.head?.map (·.unfilled)).getD []
  unless going.all fun t => t.unfilled.all (fun h => left.contains h && s.open'.contains h) && left.all t.unfilled.contains do
    throw s!"branches of {shown names x} leave a hole unfilled"
  unless ends.all fun t => left.all fun h =>
      (t.pending == .yes && !t.open'.contains h) || t.owner fuel h.1 = one.owner fuel h.1 do
    throw s!"branches of {shown names x} leave a hole in different cells"
  -- The frame cells that a branch moved, a hole of theirs open, or gave to a call to fill.
  let moved := s.free.filter fun z => going.any (!·.free.contains z)
  let unsure := (ends.filter (·.pending != .no)).flatMap fun t =>
    (t.unsure ++ if t.pending == .yes then t.open'.map (·.1) else []).flatMap fun y => [y, t.owner fuel y]
  if let some z := uneven ends then throw s!"branches of {shown names x} leave {shown names z} owned differently"
  let mut own : List Var := []
  for z in (ends.flatMap (·.own)).eraseDups do
    own := List.replicate (((ends.filter (!·.free.contains z)).map (·.own.count z)).headD 0) z ++ own
  let waiting := ends.filter (·.pending != .no)
  let zero := fun z => waiting.all fun t =>
    t.free.contains z || match t.pending with | .maybe zs => (zs.map t.root).contains z | _ => false
  let pending : Pending :=
    if waiting.isEmpty then .no
    else if ends.all (·.pending == .yes) then .yes
    else .maybe ((x :: own).filter zero)
  let gone := s.own.filter fun z => ends.all (·.free.contains z)
  let lent := ends.any fun t => (t.lender.lookup x).isSome && !t.free.contains x
  let ours := fun z => s.own.contains z || s.free.contains z || (s.lender.lookup z).isSome
  let parts := (ends.flatMap fun t => ((t.lenders x).flatMap (t.origins ours fuel)).filter fun z =>
    ours z || !(t.known z).free).eraseDups
  unless !lent || ends.all fun t => (t.lender.lookup x).isSome || t.free.contains x do
    throw s!"branches of {shown names x} leave it owned differently"
  let result := fun (t : State) =>
    if lent then let t := borrow t x parts; { t with facts := (x, known) :: t.facts } else
      let t := give t x c known
      -- Several words that no branch counts: each is a constant, or lent by what no count changes.
      let t := if c = .words && known.free then { t with free := x :: t.free } else t
      match parts with
      | y :: more => if known.free then { t with lender := (x, y) :: t.lender, also := (x, more) :: t.also } else t
      | [] => t
  -- What the branches linked stays so, though the variables between are gone. With no frame cell there is nothing to ask.
  let within := if ends.all (·.facts.all (·.2.lasting)) then s.within else
    let reads := s.reads
    (ends.flatMap fun t => t.links ++ t.reads.filter (!reads.contains ·)).eraseDups
  return some (result { s with
    own, pending, mixed := ends.any (·.mixed), within, tests := [], kept := first.kept, free := gone ++ s.free.filter (!moved.contains ·)
    blanks := s.blanks.filter fun b => ends.all (·.blanks.contains b)
    open' := left, unsure := (unsure.filter (s.usable fuel)).eraseDups
    lender := ((one.lender.map (·.1)).filter fun z => s.own.contains z && !own.contains z || moved.contains z).filterMap (fun z =>
      let y := one.owner fuel z
      if y ≠ z && ends.all (·.owner fuel z = y) then some (z, y) else none) ++ s.lender })
end

/-- A whole function. -/
def function (entry : Bool) : M Unit := do
  let (f, sig) := (g.self, g.sig)
  let mut s : State := {}
  for (p, known) in f.params.zip sig.facts do
    s := { s with facts := (p.var, known) :: s.facts }
    if p.cls = .counted then
      if known.free then s := { s with free := p.var :: s.free }
      else if p.borrowed then s := { s with lender := (p.var, outer) :: s.lender, free := outer :: s.free }
      else s := { s with own := p.var :: s.own }
    -- Several words that it owns have owners that nothing names here.
    if p.cls = .words && p.borrowed then
      s := if known.free then { s with free := p.var :: s.free }
        else { s with lender := (p.var, outer) :: s.lender, free := outer :: s.free }
    if p.borrowed && entry then throw "code called through a pointer borrows a parameter"
  if f.lends && (entry || f.dest) then throw "code called through a pointer, or given a destination, lends its result"
  for (p, i) in f.params.zipIdx do
    if p.cls = .hole then
      let keeper := match f.params[i - 1]? with | some k => if k.cls = .counted then k.var else outer | none => outer
      s := { s with lender := (p.var, keeper) :: s.lender, open' := (p.var, none) :: s.open' }
  let out := fun (a : Atom) (t : State) => do
    let known := known t a
    let free := known.free
    let quiet := t.pending == .no
    unless known.outlives do throw s!"returns {match a with | .var y _ => shown names y | _ => "?"}, a cell of the frame that ends"
    if !f.lends && sig.ret.both known != sig.ret then demote (.ret f.name known)
    if sig.quiet && !quiet then demote (.quiet f.name)
    if let .var y .counted := a then unless known.lasting do
      let kin := t.kin y true
      for (p, i) in f.params.zipIdx do
        if kin.contains p.var && !sig.shares.contains i then demote (.shares f.name i)
    match a, t.pending with
    | .var y .counted, .maybe zs =>
      unless free || (zs.map t.root).contains (t.root y) do
        throw s!"returns {shown names y} while an abort may be pending"
    | .var y .counted, .yes => unless free do throw s!"returns {shown names y} while an abort is pending"
    | _, _ => pure ()
    filled names (if free then t.aborted else t) a "is returned"
    let t ← if f.lends then (do
        if let .var y _ := a then
          for z in t.origins t.own.contains fuel y do
            match f.params.zipIdx.find? (·.1.var = z) with
            | some (p, i) =>
              unless p.borrowed && t.usable fuel y do throw s!"lends {shown names y}, which it does not borrow"
              unless sig.source.contains i do demote (.source f.name i)
            | none => unless (t.known z).free && (t.known z).lasting do
                throw s!"lends {shown names y}, which is no part of what it borrows"
        return t)
      else takeAtom names t a "is returned"
    unless t.own.isEmpty do throw s!"ends still owning {t.own.map (shown names)}"
    let t := t.forsake f.params t.unfilled
    if t.pending != .yes ∧ ¬ t.unfilled.isEmpty then throw s!"ends with holes unfilled in {t.unfilled.map fun (y, _) => shown names y}"
    unless t.kept.isEmpty do throw "ends with an abort suspended"
    return (t, known)
  let _ ← expr g names s true out f.body

mutual
partial def recordsE : Expr → Bool
  | .ret _ => false
  | .dup _ b | .drop _ b => recordsE b
  | .bind _ _ r b => recordsR r || recordsE b
partial def recordsR : Rhs → Bool
  | .prim a => a
  | .runtime f a _ _ _ => a && f ≠ "fx_abort_rejoin"
  | .cond _ t e => recordsE t || recordsE e
  | .switch _ cs => cs.any recordsE
  | _ => false
end

mutual
partial def codesE : Expr → List (String × Bool)
  | .ret _ => []
  | .dup _ b | .drop _ b => codesE b
  | .bind _ _ r b => codesR r ++ codesE b
partial def codesR : Rhs → List (String × Bool)
  | .closure cs _ as => cs.map (·, as.isEmpty)
  | .cond _ t e => codesE t ++ codesE e
  | .switch _ cs => cs.flatMap codesE
  | _ => []
end

mutual
partial def callsE : Expr → List String
  | .ret _ => []
  | .dup _ b | .drop _ b => callsE b
  | .bind _ _ r b => callsR r ++ callsE b
partial def callsR : Rhs → List String
  | .call f _ _ | .catch f _ => [f]
  | .cond _ t e => callsE t ++ callsE e
  | .switch _ cs => cs.flatMap callsE
  | _ => []
end

/-- The problems of `p`, each with its function. -/
def program (p : Program) : List String := Id.run do
  let codes := p.fns.flatMap fun f => codesE f.body
  -- The program's list has the entries of tables too, which the code does not name.
  let entries := p.indirect ++ codes.map (·.1)
  let captured := (codes.filter (!·.2)).map (·.1)
  let closed := ((codes.filter (·.2)).map (·.1)).filter (!captured.contains ·)
  let aborts := p.fns.any fun f => recordsE f.body
  let called := Std.HashSet.ofList (p.fns.flatMap fun f => callsE f.body)
  let mut sigs : Std.HashMap String Sig := {}
  for f in p.fns do
    let entry := entries.contains f.name
    let facts := f.params.zipIdx.map fun (_, i) =>
      { static with from' := some [i], free := if entry then i = 0 && closed.contains f.name else called.contains f.name }
    sigs := sigs.insert f.name { params := f.params, facts, ret := { static with free := !entry, from' := if entry then none else some [] }, dest := f.dest, area := f.dest && !entry && called.contains f.name, lends := f.lends }
  let mut errors := []
  for _ in [0:1000] do
    errors := []
    let mut again := false
    for f in p.fns do
      let (r, ds) := (function ⟨sigs, aborts, f⟩ f.names (entries.contains f.name)).run #[]
      if let .error e := r then errors := s!"{f.name}: {e}" :: errors
      for d in ds do
        again := true
        let set := fun g (h : Sig → Sig) => sigs.insert g (h (sigs.getD g default))
        sigs := match d with
          | .param h i known => set h fun s => { s with facts := s.facts.modify i known.both }
          | .ret h known => set h fun s => { s with ret := s.ret.both known }
          | .apart h pair => set h fun s => { s with apart := s.apart.insert pair }
          | .spent h i => set h fun s => { s with spent := s.spent.insert i }
          | .shares h i => set h fun s => { s with shares := s.shares.insert i }
          | .area h => set h fun s => { s with area := false }
          | .quiet h => set h fun s => { s with quiet := false }
          | .source h i => set h fun s => { s with source := s.source.insert i }
    unless again do return errors.reverse
  return "what holds of the functions is not found" :: errors.reverse

end Fixed.Counting
