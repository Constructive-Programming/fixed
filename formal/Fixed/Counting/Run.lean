import Fixed.Counting.Code
import Fixed.Memory.Runtime.Model

/- Counted code run on the runtime's heap model (`Memory/Runtime/Model.lean`), one path at a time.
   What the code leaves out (a condition, whether an operation aborts) a list of bits decides. A run
   stops where a reference is used after its cell is gone or given up by nobody who owns it, and at
   its end no counted cell may be left. `CountingRuns.lean` compares this with what `Check.lean`
   accepts. A `switch` takes the case of its cell's number of fields, or the last: the code has no tags. -/
namespace Fixed.Counting.Run
open Fixed.Memory.Runtime (Addr Heap Slot)

inductive Value where
  /-- No reference: a scalar, or the zero an aborted call returns. -/
  | word
  /-- A reference to the cell at `p` as of its `n`th use (`Machine.uses`). -/
  | ref (p : Addr) (n : Nat)
  | marker
  | hole (p : Addr) (n i : Nat)
  /-- A reuse token; `none` where the cell was held elsewhere too. -/
  | token (p : Option Addr)
  | flag (b : Bool)
  deriving Repr, Inhabited, BEq

inductive Stop where
  /-- An ownership rule broken. -/
  | bad (what : String)
  /-- Nothing the checker claims to see: README, "Counted code". -/
  | outside (what : String)
  /-- The program ended itself, with whatever it held. -/
  | panic
  deriving Repr, Inhabited, BEq

structure Machine where
  heap : Heap := .empty
  /-- The references to counted cells that running code owns. -/
  roots : List Addr := []
  /-- How often the block at an address was taken for reuse: an older reference to it is stale. -/
  uses : List (Addr × Nat) := []
  codes : List (Addr × String) := []
  pending : Bool := false
  kept : List Bool := []
  /-- The bits still to use, and those used, the last first. -/
  bits : List Bool := []
  used : List Bool := []
  steps : Nat := 0

abbrev R := EStateM Stop Machine

def bad (what : String) : R α := throw (.bad what)

def choose : R Bool := do
  let s ← get
  let (b, bs) := match s.bits with | b :: bs => (b, bs) | [] => (false, [])
  set { s with bits := bs, used := b :: s.used }
  return b

/-- The cell a reference names, if it still is that cell. -/
def cell (p : Addr) (n : Nat) (what : String) : R Fixed.Memory.Runtime.Cell := do
  let s ← get
  let some c := s.heap.cells p | bad s!"{what} a freed cell"
  unless (s.uses.lookup p).getD 0 = n do bad s!"{what} a cell reused since"
  return c

def isCounted (c : Fixed.Memory.Runtime.Cell) : Bool := match c.count with | .counted _ => true | _ => false

def value (p : Addr) : R Value := return .ref p (((← get).uses.lookup p).getD 0)

/-- The model's own answer: `none` where the runtime would stop. -/
def heap (what : String) (f : Heap → Option α) : R α := do
  match f (← get).heap with
  | some a => return a
  | none => bad s!"the runtime stops: {what}"

def setHeap (h : Heap) : R Unit :=
  -- The same heap over an array, as in `Conformance.lean`.
  let a := Array.ofFn fun i : Fin h.next => h.cells i
  modify ({ · with heap := { h with cells := fun p => (a[p]?).join } })

def own (p : Addr) : R Unit := do
  if ((← get).heap.cells p).any isCounted then modify fun s => { s with roots := p :: s.roots }

/-- Give up one owned reference, to a cell or a callee that goes on owning it. -/
def giveUp (v : Value) (what : String) : R Unit := do
  match v with
  | .ref p n =>
    if isCounted (← cell p n what) then
      unless (← get).roots.contains p do bad s!"{what} a reference nobody owns"
      modify fun s => { s with roots := s.roots.erase p }
  | .token _ => bad s!"{what} a reuse token"
  | _ => return

def dropValue (v : Value) : R Unit := do
  match v with
  | .token (some p) => modify fun s => { s with roots := s.roots.erase p }; setHeap (← heap "drop" (Fixed.Memory.Runtime.drop · p))
  | .token none => return
  | _ =>
    giveUp v "drops"
    if let .ref p _ := v then setHeap (← heap "drop" (Fixed.Memory.Runtime.drop · p))

def alloc (count : Fixed.Memory.Runtime.Count) (ss : List Slot) : R Value := do
  let h := (← get).heap
  setHeap (Fixed.Memory.Runtime.alloc h count ss)
  own h.next
  return .ref h.next 0

abbrev Env := List (Var × Value)

def look (env : Env) : Atom → R Value
  | .var x _ => match env.lookup x with
    | some v => return v
    | none => throw (.outside "an unbound variable")
  | .bool b => return .flag b
  | .none => return .word

/-- The slots of a new cell, its fields given up to it. -/
def fields (env : Env) (as : List Atom) : R (List Slot) :=
  as.mapM fun a => do
    let v ← look env a
    giveUp v "stores"
    return match v with | .ref p _ => .ref p | .marker => .hole | _ => .word

def idle (what : String) : R Unit := do
  if (← get).pending then bad s!"{what} while an abort is pending"

/-- `mask` without the slots of `ss` that hold no reference. -/
def moving (mask : Nat) (ss : List Slot) : R Nat := do
  let mut m := 0
  for (s, i) in ss.zipIdx do
    if mask.testBit i then
      match s with
      | .ref _ => m := m + 2 ^ i
      | .word => pure ()
      | _ => bad "moves a hole out"
  return m

/-- The end of a cell taken apart, its memory kept (`take`) or freed; the fields named move out. -/
def takeApart (v : Value) (mask : Nat) (take exclusive : Bool) : R Value := do
  giveUp v "takes apart"
  let .ref p n := v | throw (.outside "no cell taken apart")
  let c ← cell p n "takes apart"
  let m ← moving mask c.slots
  if exclusive && c.count ≠ .counted 1 then throw (.outside "a cell taken without a test is held twice")
  let (h, tok) ← heap "reuse" (Fixed.Memory.Runtime.reuse · p m)
  setHeap (if take then h else if tok.isSome then h.put p none else h)
  for q in Fixed.Memory.Runtime.targets (Fixed.Memory.Runtime.split m c.slots).1 do own q
  if take then if let some q := tok then
    modify fun s => { s with roots := q :: s.roots, uses := (q, n + 1) :: s.uses.filter (·.1 ≠ q) }
  return .token (if take then tok else none)

/-- Whether `from'` reaches a cell with a slot that `test` holds of. -/
partial def reaches (h : Heap) (test : Addr → Slot × Nat → Bool) (from' : List Addr) (seen : List Addr := []) : Bool :=
  match from' with
  | [] => false
  | p :: ps =>
    if seen.contains p then reaches h test ps seen else
    let ss := ((h.cells p).map (·.slots)).getD []
    ss.zipIdx.any (test p) || reaches h test (Fixed.Memory.Runtime.targets ss ++ ps) (p :: seen)

mutual
partial def expr (fns : List Fn) (env : Env) : Expr → R Value
  | .ret a => look env a
  | .dup x body => do
    match ← look env (.var x .counted) with
    | .ref p n =>
      let _ ← cell p n "duplicates"
      setHeap (← heap "dup" (Fixed.Memory.Runtime.dup · p))
      own p
    | .token _ => bad "duplicates a reuse token"
    | _ => pure ()
    expr fns env body
  | .drop x body => do
    dropValue (← look env (.var x .counted))
    expr fns env body
  | .bind x c r body => do
    modify fun s => { s with steps := s.steps + 1 }
    if (← get).steps > 400 then throw (.outside "a long run")
    let v ← rhs fns env c r
    expr fns ((x, v) :: env) body

partial def call (fns : List Fn) (f : String) (vs : List Value) : R Value := do
  idle "calls"
  -- The callee may read all it is given, but for the holes it is to fill.
  let own := fun p (s : Slot × Nat) => s.1 == .hole && !vs.any fun | .hole q _ i => q == p && i == s.2 | _ => false
  if reaches (← get).heap own (vs.filterMap fun | .ref p _ => some p | _ => none) then bad "passes a cell with a hole"
  let some fn := fns.find? (·.name = f) | throw (.outside "an unknown function")
  let v ← expr fns ((fn.params.map (·.var)).zip vs) fn.body
  let s ← get
  if let .ref p _ := v then
    if !s.pending && reaches s.heap (fun _ s => s.1 == .hole) [p] then bad "returns a cell with a hole"
  return v

partial def rhs (fns : List Fn) (env : Env) (cls : Cls) : Rhs → R Value
  | .move a => look env a
  | .prim aborts => do
    if aborts then if ← choose then modify ({ · with pending := true })
    return .word
  | .call f as | .catch f as => do call fns f (← as.mapM (look env))
  | .indirect as => do
    let vs ← as.mapM (look env)
    let .ref p n :: _ := vs | throw (.outside "a call of no closure")
    let _ ← cell p n "calls"
    let some f := (← get).codes.lookup p | throw (.outside "a call of no closure")
    call fns f vs
  | .con frame as => do
    idle "makes a cell"
    let ss ← fields env as
    let h := (← get).heap
    if frame && (Fixed.Memory.Runtime.targets ss).any (fun p => (h.cells p).any isCounted) then
      bad "stores a counted reference in a frame cell"
    alloc (if frame || as.isEmpty then .static else .counted 1) ss
  | .closure codes _ as => do
    idle "makes a closure"
    let v ← alloc (if as.isEmpty then .static else .counted 1) (.word :: .word :: (← fields env as))
    if let .ref p _ := v then modify fun s => { s with codes := (p, codes.headD "") :: s.codes }
    return v
  | .reuse tok as => do
    idle "makes a cell"
    let v ← look env tok
    let ss ← fields env as
    match v with
    | .token none => alloc (.counted 1) ss
    | .token (some p) =>
      let some h := Fixed.Memory.Runtime.allocAt (← get).heap p ss | throw (.outside "a cell of another size")
      setHeap h
      value p
    | _ => bad "reuses what is no token"
  | .field o i => do
    match ← look env o with
    | .ref p n =>
      match (← cell p n "reads").slots[i]? with
      | some (.ref q) => value q
      | some .hole => bad "reads a hole"
      | some _ => return .word
      | none => throw (.outside "no such field")
    | _ => throw (.outside "a field of no cell")
  | .switch v cases => do
    match ← look env v with
    | .ref p n =>
      let some e := cases[min (← cell p n "matches").slots.length (cases.length - 1)]? | throw (.outside "no such case")
      expr fns env e
    | .word => match cases with | e :: _ => expr fns env e | [] => throw .panic
    | _ => throw (.outside "a match of no cell")
  | .hole c i => do
    let .ref p n ← look env c | throw (.outside "a hole of no cell")
    let c ← cell p n "takes a hole of"
    match c.slots[i]? with
    | some .hole => return .hole p n i
    -- A hole of a type the code does not know is built as a constant.
    | some .word => setHeap ((← get).heap.put p (some { c with slots := c.slots.set i .hole })); return .hole p n i
    | _ => bad "takes a hole that is none"
  | .fill h a => do
    let .hole p n i ← look env h | throw (.outside "a fill of no hole")
    let c ← cell p n "fills"
    unless c.slots[i]? = some .hole do bad "fills a hole twice"
    match ← look env a with
    | .ref q m =>
      if q = p || reaches (← get).heap (fun _ s => s.1 == .ref p) [q] then bad "ties a cycle"
      giveUp (.ref q m) "stores"
      setHeap (← heap "fill" (Fixed.Memory.Runtime.fill · p i q))
    | .token _ => bad "stores a reuse token"
    | _ => setHeap ((← get).heap.put p (some { c with slots := c.slots.set i .word }))
    return .word
  | .panic => throw .panic
  | .cond c t e => do
    match ← look env c with
    | .flag b => expr fns env (if b then t else e)
    | _ => if ← choose then expr fns env t else expr fns env e
  | .runtime f aborts borrows mask as => do
    let vs ← as.mapM (look env)
    match f with
    | "fx_hole" => return .marker
    | "fx_aborting" => return .flag (← get).pending
    | "fx_abort_catch" =>
      if (← get).pending then
        if ← choose then modify ({ · with pending := false }); return .flag true
      return .flag false
    | "fx_abort_suspend" => modify fun s => { s with kept := s.pending :: s.kept, pending := false }; return .word
    | "fx_abort_resume" =>
      let k :: ks := (← get).kept | bad "resumes what was not suspended"
      modify fun s => { s with kept := ks, pending := s.pending || k }
      return .word
    | "fx_drop_moved" => takeApart (vs.headD .word) mask false false
    | "fx_reuse" | "fx_reuse_moved" => takeApart (vs.headD .word) mask true false
    | "fx_reuse_excl" | "fx_reuse_excl_moved" => takeApart (vs.headD .word) mask true true
    | _ =>
      -- Any other: a counted result is a new cell without references.
      if cls = .counted then idle "makes a value"
      for v in vs do
        if borrows then if let .ref p n := v then let _ ← cell p n "lends"
        unless borrows do dropValue v
      if aborts then if ← choose then modify ({ · with pending := true }); return .word
      if cls = .counted then alloc (.counted 1) [.word] else return .word
end

/-- `main` run with the bits given: what stopped it, and the bits it used. -/
def main (p : Program) (bits : List Bool) : Option Stop × List Bool :=
  let run : R Unit := do
    dropValue (← call p.fns "main" [])
    let s ← get
    unless s.roots.isEmpty do bad s!"ends owning {s.roots.length} references"
    if (List.range s.heap.next).any fun p => (s.heap.cells p).any isCounted then bad "ends with a cell left"
    unless s.kept.isEmpty do bad "ends with an abort suspended"
  match run.run { bits } with
  | .ok _ s => (none, s.used.reverse)
  | .error e s => (some e, s.used.reverse)

/-- The bits of the next path after the one that used `bits`. -/
def next (bits : List Bool) : Option (List Bool) :=
  match bits.reverse.dropWhile id with
  | [] => none
  | _ :: rest => some (true :: rest).reverse

/-- What some paths of a program showed: the rule broken and the bits of that path, how many ended
    well, and why others stopped. -/
structure Seen where
  bad : Option (String × List Bool) := none
  ended : Nat := 0
  outside : List String := []

/-- The first `n` paths, up to one that breaks a rule. -/
def paths (p : Program) (n : Nat) (bits : List Bool := []) (seen : Seen := {}) : Seen :=
  match n with
  | 0 => seen
  | n + 1 =>
    let (stop, used) := main p bits
    let seen := match stop with
      | none => { seen with ended := seen.ended + 1 }
      | some .panic => seen
      | some (.outside what) => { seen with outside := what :: seen.outside }
      | some (.bad what) => { seen with bad := some (what, used) }
    if seen.bad.isSome then seen else match next used with
      | none => seen
      | some bits => paths p n bits seen

end Fixed.Counting.Run
