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

structure State where
  /-- The references owned, by the variable that names each, as often as it owns one. -/
  own : List Var := []
  /-- Another name for the same value. -/
  same : List (Var × Var) := []
  /-- A value read out of another, alive at least as long as the other is held. -/
  lender : List (Var × Var) := []
  /-- The variable that holds field `slot` of a variable. -/
  part : List ((Var × Nat) × Var) := []
  /-- Values no count changes: static and frame cells, and what is no reference. -/
  free : List Var := []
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
  /-- A test's result: if true, an abort was pending; whether it still is. -/
  tests : List (Var × Bool) := []
  deriving Inhabited

/-- What the checker assumes of a function until it finds otherwise. -/
structure Sig where
  params : List Param
  /-- The parameters that are always static or frame cells. -/
  free : List Bool
  /-- The result always is one. -/
  freeRet : Bool := true
  /-- Entered with no abort pending, it leaves none. -/
  quiet : Bool := true
  deriving Inhabited

inductive Demotion where
  | param (f : String) (i : Nat) | ret (f : String) | quiet (f : String)
  deriving Repr, Inhabited

structure Global where
  sigs : Std.HashMap String Sig
  /-- Whether any function records an abort. -/
  aborts : Bool

abbrev M := ExceptT String (StateM (Array Demotion))

def demote (d : Demotion) : M Unit := modify (·.push d)

variable (g : Global) (names : Array String)

def shown (x : Var) : String := names.getD x "?"

def State.root (s : State) (x : Var) : Var := (s.same.lookup x).getD x

def State.isFree (s : State) (x : Var) : Bool := s.free.contains (s.root x)

/-- Alive: owned, uncounted, or borrowed from what is alive. -/
def State.usable (s : State) : Nat → Var → Bool
  | 0, _ => false
  | n + 1, x =>
    let r := s.root x
    s.own.contains r || s.free.contains r || (s.lender.lookup r).any (s.usable n)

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

/-- `x` may reach an unfilled hole. A cell with one has one reference, so what reaches it holds it. -/
def State.holed (s : State) (x : Var) : Bool :=
  s.open'.any fun (y, _) => s.owner fuel y = s.owner fuel x

/-- The holes of cells not given up yet. -/
def State.unfilled (s : State) : List (Var × Option Nat) := s.open'.filter (s.usable fuel ·.1)

/-- An abort is pending: what it may have left unfilled is a hole. -/
def State.aborted (s : State) : State := { s with open' := s.unsure.map (·, none) ++ s.open', unsure := [] }

def need (s : State) (x : Var) (what : String) : M Unit := do
  unless s.usable fuel x do throw s!"{shown names x} {what} after its last reference is gone"
  if s.tokens.contains (s.root x) then throw s!"{shown names x}, a reuse token, {what}"

/-- Give up one owned reference to `x`. -/
def take (s : State) (x : Var) (what : String) : M State := do
  let r := s.root x
  if s.free.contains r then return s
  unless s.own.contains r do throw s!"{shown names x} {what}, but it is not owned"
  return { s with own := s.own.erase r }

def takeAtom (s : State) (a : Atom) (what : String) : M State :=
  match a with
  | .var x .counted => do
    if s.tokens.contains (s.root x) then throw s!"{shown names x}, a reuse token, {what}"
    take names s x what
  | _ => return s

/-- What leaves this code, or is read by other code, has no unfilled hole. -/
def filled (s : State) (a : Atom) (what : String) : M Unit := do
  if let .var x .counted := a then if s.holed x then throw s!"{shown names x} {what} with an unfilled hole"

def takeAll (s : State) (as : List Atom) (what : String) : M State :=
  as.foldlM (fun s a => takeAtom names s a what) s

def atomFree (s : State) : Atom → Bool
  | .var x .counted => s.isFree x
  | _ => true

def give (s : State) (x : Var) (c : Cls) (free : Bool := false) : State :=
  if c = .counted then
    if free then { s with free := x :: s.free } else { s with own := x :: s.own }
  else s

/-- After `x` was moved into cell `into`: what still names it borrows it from there. -/
def lend (s : State) (into : Var) (a : Atom) : State :=
  match a with
  | .var x .counted =>
    let r := s.root x
    if s.usable fuel r then s else { s with lender := (r, into) :: s.lender.filter (·.1 ≠ r) }
  | _ => s

/-- A cell `x` with fields `as`. -/
def build (s : State) (x : Var) (frame : Bool) (as : List Atom) : M State := do
  let marker := fun (a : Atom) => match a with | .var y _ => s.markers.contains (s.root y) | _ => false
  let blanks := (as.zipIdx.filter fun (a, _) => match a with | .var _ _ => false | _ => true).map fun (_, i) => (x, i)
  let holes := (as.zipIdx.filter fun (a, _) => marker a).map fun (_, i) => (x, some i)
  if frame then
    for a in as do unless atomFree s a do throw "a counted reference stored in a frame cell"
    unless holes.isEmpty do throw "a frame cell with a hole"
  let s1 ← takeAll names s as "is stored"
  let s2 := give s1 x .counted (frame || as.isEmpty)
  return { as.foldl (fun s a => if marker a then s else lend s x a) s2 with open' := holes ++ s2.open', blanks := if frame then s2.blanks else blanks ++ s2.blanks }

def enter (s : State) (what : String) : M Unit := do
  unless s.pending == .no do throw s!"{what} while an abort may be pending"

/-- Arguments of a call: the consumed ones given up, the borrowed ones alive after that. A hole's
    address goes with the parameter before it, which holds the cell. -/
def pass (s : State) (f : String) (sig : Sig) (as : List Atom) : M State := do
  unless as.length = sig.params.length do throw s!"{f} called with {as.length} arguments"
  let holders := (as.zip (as.drop 1)).map fun (_, b) => match b with | .var _ .hole => true | _ => false
  for (a, holder) in as.zip (holders ++ [false]) do unless holder do filled names s a s!"is passed to {f}"
  let mut s := s
  for (((a, p), free), i) in ((as.zip sig.params).zip sig.free).zipIdx do
    if free ∧ p.cls = .counted ∧ ¬ atomFree s a then demote (.param f i)
    if let .var h .hole := a then
      unless s.open'.contains (s.root h, none) do throw s!"hole {shown names h} passed twice"
      let keeper := match as[i - 1]? with | some (.var k .counted) => s.root k | _ => outer
      unless s.usable fuel h ∧ s.owner fuel h = keeper do
        throw s!"hole {shown names h} passed without the value that holds it"
      s := { s with open' := s.open'.erase (s.root h, none), unsure := (s.lender.lookup (s.root h)).toList ++ s.unsure }
  for (a, holder) in as.zip holders do if holder then filled names s a s!"is passed to {f}"
  for (a, p) in as.zip sig.params do
    unless p.borrowed do s ← takeAtom names s a s!"is passed to {f}"
  for (a, p) in as.zip sig.params do
    if p.borrowed then if let .var x .counted := a then need names s x s!"is lent to {f}"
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

def isPanic (f : String) : Bool := f.startsWith "fx_panic" && f ≠ "fx_panic_begin"

mutual
/-- The state after `e`, a branch or a body, with its result given to `out`; `none` where `e` never
    ends. `check` answers whether the result is uncounted. -/
partial def expr (s : State) (out : Atom → State → M (State × Bool)) : Expr → M (Option (State × Bool))
  | .ret a => some <$> out a s
  | .dup x body => do
    need names s x "is duplicated"
    filled names s.aborted (.var x .counted) "is duplicated"
    let r := s.root x
    let s := { s with blanks := s.blanks.filter (·.1 ≠ r) }
    expr (if s.free.contains r then s else { s with own := r :: s.own }) out body
  | .drop x body => do
    let s ← take names s x "is dropped"
    expr s out body
  | .bind x c r body => do
    match ← rhs s x c r with
    | none => return none
    | some s => expr s out body

partial def rhs (s : State) (x : Var) (c : Cls) : Rhs → M (Option State)
  | .move a => do
    match a with
    | .var y .counted =>
      if c = .counted then
        unless s.isFree y || s.own.contains (s.root y) do throw s!"{shown names y} is renamed, but not owned"
        return some { s with same := (x, s.root y) :: s.same }
      else some <$> takeAtom names s a "is converted"
    | _ => return some (give s x c true)
  | .prim aborts => return some (if aborts then pend s x else s)
  | .call f as => do
    let some sig := g.sigs[f]? | throw s!"unknown function {f}"
    enter s s!"{f} is called"
    let s ← pass names s f sig as
    let s := give s x c sig.freeRet
    return some (if sig.quiet then { s with unsure := [] } else pend s x)
  | .catch f as => do
    let some sig := g.sigs[f]? | throw s!"unknown function {f}"
    enter s s!"{f} is called"
    let s ← pass names s f sig as
    let s := give s x c sig.freeRet
    return some (if sig.quiet then { s with unsure := [] } else pend s x)
  | .indirect as => do
    enter s "a closure or a table entry is called"
    for a in as do filled names s a "is passed to unknown code"
    let s ← takeAll names s as "is passed to unknown code"
    let s := give s x c
    return some (if g.aborts then pend s x else s)
  | .con frame as => do
    enter s "a cell is made"
    some <$> build names s x frame as
  | .closure _ frame as => do
    enter s "a closure is made"
    some <$> build names s x frame as
  | .reuse tok as => do
    enter s "a cell is made"
    match tok with
    | .var t _ =>
      unless s.tokens.contains (s.root t) do throw s!"{shown names t} is reused, but no reuse token"
      let s ← build names s x false as
      let s ← take names s t "is reused"
      return some { s with free := s.free.erase x, own := if s.own.contains x then s.own else x :: s.own }
    | _ => throw "reuse of no variable"
  | .field o i => do
    match o with
    | .var y .counted =>
      need names s y "is read"
      let r := s.root y
      filled names s o "is read"
      if c ≠ .counted then return some s
      match s.part.lookup (r, i) with
      | some f => return some { s with same := (x, s.root f) :: s.same }
      | none =>
        let s := { s with part := ((r, i), x) :: s.part }
        return some (if s.free.contains r then { s with free := x :: s.free } else { s with lender := (x, r) :: s.lender })
    | _ => return some s
  | .hole cell i => do
    match cell with
    | .var y _ =>
      need names s y "is given a hole"
      let r := s.root y
      unless s.open'.contains (r, some i) || s.blanks.contains (r, i) do throw s!"slot {i} of {shown names y} is no hole"
      return some { s with
        open' := (x, none) :: s.open'.erase (r, some i), blanks := s.blanks.erase (r, i), lender := (x, r) :: s.lender }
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
      let s ← takeAtom names { s with open' := s.open'.erase (r, none) } v "is filled in"
      return some (lend s cell v)
    | _ => throw "a fill of no hole"
  | .panic => return none
  | .runtime f aborts borrows mask as => do
    if isPanic f || f == "fx_unreachable" then return none
    match f, as with
    | "fx_hole", _ => return some { s with own := x :: s.own, markers := x :: s.markers }
    | "fx_aborting", _ => return some { s with tests := (x, true) :: s.tests }
    | "fx_abort_catch", _ => return some { s with tests := (x, false) :: s.tests }
    | "fx_abort_suspend", _ => return some { s.aborted with kept := s.pending :: s.kept, pending := .no, tests := [] }
    | "fx_abort_resume", _ =>
      match s.kept with
      | k :: ks =>
        let pending := match s.pending, k with | .no, k => k | _, .yes => .yes | _, _ => .maybe []
        return some { s with pending, kept := ks, tests := [] }
      | [] => throw "an abort resumed that was not suspended"
    | "fx_drop_moved", .var y _ :: _ => do
      let s ← take names s y "is taken apart"
      some <$> movedOut names s y mask
    | "fx_open_get", .var y .counted :: _ => do
      need names s y "is read"
      if c ≠ .counted then return some s
      let r := s.root y
      return some (if s.free.contains r then { s with free := x :: s.free } else { s with lender := (x, r) :: s.lender })
    | _, _ =>
      if f.startsWith "fx_reuse" then
        match as with
        | .var y _ :: _ =>
          let s ← take names s y "is taken for reuse"
          let s ← movedOut names s y mask
          return some { s with own := x :: s.own, tokens := x :: s.tokens }
        | _ => throw "reuse of no variable"
      else
        if c = .counted then enter s s!"{f} makes a value"
        for a in as do filled names s a s!"is passed to {f}"
        let s ←
          if borrows then do
            for a in as do if let .var y .counted := a then need names s y s!"is lent to {f}"
            pure s
          else takeAll names s as s!"is passed to {f}"
        let s := give s x c
        return some (if aborts then pend s x else s)
  | .cond c' t e => do
    match c' with
    | .bool b => branches s x c [(s, if b then t else e)]
    | .var y _ =>
      match s.tests.lookup y with
      | some still =>
        let zeros := match s.pending with | .maybe zs => zs.map s.root | _ => []
        let gone := { s with free := zeros ++ s.free, own := s.own.filter (!zeros.contains ·) }
        let yes := { gone.aborted with pending := if still then .yes else .no }
        let no := if still then { s with pending := .no, unsure := [] } else s
        branches s x c (if s.pending == .no then [(s, e)] else if still && s.pending == .yes then [(yes, t)] else [(yes, t), (no, e)])
      | none => branches s x c [(s, t), (s, e)]
    | .none => branches s x c [(s, t), (s, e)]
  | .switch v cases => do
    if let .var y .counted := v then need names s y "is matched"
    if cases.isEmpty then return none
    branches s x c (cases.map (s, ·))

/-- Branches that each give a result to `x`: every one leaves the same references owned, but for the
    values that are zeros there because an abort was pending. -/
partial def branches (s : State) (x : Var) (c : Cls) (bs : List (State × Expr)) : M (Option State) := do
  let out := fun (a : Atom) (t : State) => do
    let free := atomFree t a
    unless t.pending == .yes do filled names t a "is a branch's result"
    let t' ← takeAtom names t a "is a branch's result"
    let t' := if free then { t' with free := x :: t'.free } else match a, t.pending with
      | .var y .counted, .maybe zs =>
        if (zs.map t.root).contains (t.root y) then { t' with pending := .maybe (x :: zs) } else t'
      | _, _ => t'
    return ({ t' with tests := [] }, free)
  let mut ends : List State := []
  let mut free := true
  for (t, e) in bs do
    if let some (t', f) ← expr t out e then
      ends := t' :: ends
      free := free && f
  let some first := ends.head? | return none
  unless ends.all (·.kept.length = first.kept.length) do throw "branches leave different aborts suspended"
  -- The holes left open, unless an abort is pending: the same after every branch, and from before it.
  let going := ends.filter (·.pending != .yes)
  let left := (going.head?.map (·.unfilled)).getD []
  unless going.all fun t => t.unfilled.all (fun h => left.contains h && s.open'.contains h) && left.all t.unfilled.contains do
    throw s!"branches of {shown names x} leave a hole unfilled"
  let unsure := (ends.filter (·.pending != .no)).flatMap fun t =>
    t.unsure ++ if t.pending == .yes then t.open'.map fun (y, i) => if i.isSome then y else (t.lender.lookup y).getD y else []
  let mut own : List Var := []
  for z in (ends.flatMap (·.own)).eraseDups do
    let counts := (ends.filter (!·.free.contains z)).map (·.own.count z)
    let n := counts.headD 0
    unless counts.all (· = n) && ends.all fun t => !t.free.contains z || t.pending != .no do
      throw s!"branches of {shown names x} leave {shown names z} owned differently"
    own := List.replicate n z ++ own
  let waiting := ends.filter (·.pending != .no)
  let zero := fun z => waiting.all fun t =>
    t.free.contains z || match t.pending with | .maybe zs => (zs.map t.root).contains z | _ => false
  let pending : Pending :=
    if waiting.isEmpty then .no
    else if ends.all (·.pending == .yes) then .yes
    else .maybe ((x :: own).filter zero)
  let gone := s.own.filter fun z => ends.all (·.free.contains z)
  return some (give { s with
    own, pending, tests := [], kept := first.kept, free := gone ++ s.free
    blanks := s.blanks.filter fun b => ends.all (·.blanks.contains b)
    open' := left, unsure := (unsure.filter (s.usable fuel)).eraseDups
    lender := (first.lender.filter fun (y, _) => s.own.contains y && !own.contains y) ++ s.lender } x c free)
end

/-- A whole function. -/
def function (f : Fn) (sig : Sig) (entry : Bool) : M Unit := do
  let mut s : State := {}
  for (p, free) in f.params.zip sig.free do
    if p.cls = .counted then
      if free then s := { s with free := p.var :: s.free }
      else if p.borrowed then s := { s with lender := (p.var, outer) :: s.lender, free := outer :: s.free }
      else s := { s with own := p.var :: s.own }
    if p.borrowed && entry then throw "code called through a pointer borrows a parameter"
  for (p, i) in f.params.zipIdx do
    if p.cls = .hole then
      let keeper := match f.params[i - 1]? with | some k => if k.cls = .counted then k.var else outer | none => outer
      s := { s with lender := (p.var, keeper) :: s.lender, open' := (p.var, none) :: s.open' }
  let out := fun (a : Atom) (t : State) => do
    let free := atomFree t a
    let quiet := t.pending == .no
    unless free do demote (.ret f.name)
    unless quiet do demote (.quiet f.name)
    match a, t.pending with
    | .var y .counted, .maybe zs =>
      unless free || (zs.map t.root).contains (t.root y) do
        throw s!"returns {shown names y} while an abort may be pending"
    | .var y .counted, .yes => unless free do throw s!"returns {shown names y} while an abort is pending"
    | _, _ => pure ()
    unless t.pending == .yes do filled names t a "is returned"
    let t ← takeAtom names t a "is returned"
    unless t.own.isEmpty do throw s!"ends still owning {t.own.map (shown names)}"
    if t.pending != .yes ∧ ¬ t.unfilled.isEmpty then throw s!"ends with holes unfilled in {t.unfilled.map fun (y, _) => shown names y}"
    unless t.kept.isEmpty do throw "ends with an abort suspended"
    return (t, free)
  let _ ← expr g names s out f.body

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
  | .call f _ | .catch f _ => [f]
  | .cond _ t e => callsE t ++ callsE e
  | .switch _ cs => cs.flatMap callsE
  | _ => []
end

/-- The problems of `p`, each with its function. -/
def program (p : Program) : List String := Id.run do
  let codes := p.fns.flatMap fun f => codesE f.body
  let captured := (codes.filter (!·.2)).map (·.1)
  let closed := ((codes.filter (·.2)).map (·.1)).filter (!captured.contains ·)
  let aborts := p.fns.any fun f => recordsE f.body
  let called := Std.HashSet.ofList (p.fns.flatMap fun f => callsE f.body)
  let mut sigs : Std.HashMap String Sig := {}
  for f in p.fns do
    let entry := p.indirect.contains f.name
    let free := f.params.zipIdx.map fun (_, i) => if entry then i = 0 && closed.contains f.name else called.contains f.name
    sigs := sigs.insert f.name { params := f.params, free, freeRet := !entry }
  let mut errors := []
  for _ in [0:1000] do
    errors := []
    let mut again := false
    for f in p.fns do
      let sig := sigs.getD f.name default
      let (r, ds) := (function ⟨sigs, aborts⟩ f.names f sig (p.indirect.contains f.name)).run #[]
      if let .error e := r then errors := s!"{f.name}: {e}" :: errors
      for d in ds do
        let set := fun g (h : Sig → Sig) => sigs.insert g (h (sigs.getD g default))
        match d with
        | .param h i => if (sigs.getD h default).free.getD i false then
            again := true; sigs := set h fun s => { s with free := s.free.set i false }
        | .ret h => if (sigs.getD h default).freeRet then
            again := true; sigs := set h fun s => { s with freeRet := false }
        | .quiet h => if (sigs.getD h default).quiet then
            again := true; sigs := set h fun s => { s with quiet := false }
    unless again do break
  return errors.reverse

end Fixed.Counting
