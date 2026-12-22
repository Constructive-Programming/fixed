import Fixed.Memory.Runtime.Machine
import Fixed.Memory.Runtime.Failure

/- Runs of the proved runtime model, for `conformance/replay.c` to repeat against the C runtime.
   Each line is a call; the lines after a heap call give every live cell the model has then. All
   short programs over small cells come first, then long random ones with a fixed seed. Every call is
   `legal`, so by `step_ok` the model takes it; each program ends by giving up all it owns.
   A function has at most one destination, as in the design: the runtime has two frame areas, and picks
   the one for a function's own cells as `Stacks.lean` does with `free` (`own_of_none`, `own_of_one`).

   A line is a list of numbers: an operation's code and arguments, a slot written 0 for a word, 1
   for a hole and `p + 2` for a reference; then the number of live cells, and for each its address,
   count (-1 for immortal), number of slots and slots. -/
open Fixed.Memory.Runtime

instance : Inhabited Op := ⟨.enter []⟩

def slot : Slot → Nat
  | .word => 0
  | .hole => 1
  | .ref p => p + 2
  | .junk => panic! "a legal program leaves no slot unwritten"

def slots (ss : List Slot) : List Nat := ss.length :: ss.map slot

/-- The code of an operation; for `reuse`, whether the model hands out a token. -/
def code (st : State) : Op → List Nat
  | .alloc ss => 0 :: slots ss
  | .static ss => 1 :: slots ss
  | .frame ss => 2 :: slots ss
  | .result d ss => 14 :: d :: slots ss
  | .dup p => [3, p]
  | .read p i => [4, p, i]
  | .drop p => [5, p]
  | .dropMoved p m => [6, p, m]
  | .reuse p m => [7, p, m, if unique st.heap p then 1 else 0]
  | .reuseExcl p m => [8, p, m]
  | .allocAt p ss => 9 :: p :: slots ss
  | .fill head path i v => [10, path.getLastD head, i, v]
  | .enter [] => [11, 0]
  | .enter [d] => [11, d + 1]
  | .enter _ => panic! "a function has one destination"
  | .leave => [12]

def cells (h : Heap) : List (Addr × Cell) :=
  (List.range h.next).filterMap fun p => (h.cells p).map (p, ·)

def show' (st : State) (op : Op) (after : State) : String :=
  let live := cells after.heap
  let cell := fun (p, c) => s!"{p} {match c.count with | .counted n => s!"{n}" | _ => "-1"} " ++
    " ".intercalate ((slots c.slots).map toString)
  " ".intercalate ((code st op).map toString) ++ s!"\n{live.length} " ++ " ".intercalate (live.map cell)

/-- The same heap over an array: a run's updates otherwise pile up as nested functions. -/
def compact (h : Heap) : Heap :=
  let a := Array.ofFn fun i : Fin h.next => h.cells i
  { h with cells := fun p => (a[p]?).join }

theorem compact_eq {rs} (e : Exact h rs) : compact h = h := by
  simp only [compact]
  congr 1
  funext p
  by_cases hp : p < h.next
  · simp [hp]
  · cases hc : h.cells p with
    | none => simp [hp]
    | some c => exact absurd (e.fresh p c hc) hp

def run (st : State) (op : Op) : IO State := do
  unless legal st op do throw <| IO.userError s!"not legal: {repr op}"
  match step st op with
  | none => throw <| IO.userError s!"the model refuses a legal call: {repr op}"
  | some after =>
    let after := { after with heap := compact after.heap }
    println! show' st op after
    return after

/-- Give up everything, innermost activation last: no counted cell may remain (`runs_no_leak`). -/
partial def close (st : State) : IO Unit := do
  match st.roots with
  | p :: _ => close (← run st (.drop p))
  | [] =>
    if 0 < st.scope then close (← run st .leave)
    else
      for (p, c) in cells st.heap do
        if let .counted _ := c.count then throw <| IO.userError s!"the model leaks {p}"
      println! "13"

def masks (ss : List Slot) : List Nat :=
  let rec go : Nat → List Slot → List Nat
    | _, [] => [0]
    | bit, .ref _ :: ss => (go (2 * bit) ss).flatMap fun m => [m, m + bit]
    | bit, _ :: ss => go (2 * bit) ss
  (go 1 ss).take 8

/-- The holes a builder that holds `head` may fill: the path to the cell and the slot. -/
def holes (h : Heap) : Nat → Addr → List (List Addr × Nat)
  | 0, _ => []
  | fuel + 1, p =>
    if !(unique h p || onFrame h p) then [] else
    let ss := slotsOf h p
    ((List.range ss.length).filter (ss[·]? == some .hole)).map ([], ·) ++
      (targets ss).eraseDups.flatMap fun q => (holes h fuel q).map fun (path, i) => (q :: path, i)

/-- The legal calls, by kind, given what a new cell may look like. -/
def calls (st : State) (shapes : List (List Slot)) : List (List Op) :=
  let owned := st.roots.eraseDups
  let at' := fun p => slotsOf st.heap p
  let taken := fun (f : Addr → Nat → Op) => owned.flatMap fun p => (masks (at' p)).map (f p)
  [ shapes.map .alloc, shapes.map .static, shapes.map .frame, owned.map .dup,
    owned.flatMap fun p => (List.range (at' p).length).map (.read p), owned.map .drop,
    taken .dropMoved, taken .reuse, taken .reuseExcl,
    owned.flatMap fun p => shapes.map fun ss => .allocAt p (ss.take (at' p).length),
    owned.flatMap fun head => (holes st.heap 8 head).flatMap fun (path, i) =>
      owned.map (.fill head path i),
    (st.dests.headD []).flatMap fun d => shapes.map (.result d),
    .enter [] :: (st.scope :: st.dests.headD []).map (.enter [·]), [.leave] ].map (·.filter (legal st)) |>.filter (!·.isEmpty)

/-- Every program of `n` calls that builds cells of at most two fields. -/
partial def every (n : Nat) (st : State) (done : List Op) : IO Unit := do
  if n = 0 then
    let mut st := State.empty
    for op in done.reverse do st ← run st op
    close st
  else
    let field := Slot.hole :: st.roots.eraseDups.map .ref
    let shapes := [.word] :: (field.map ([·]) ++ field.flatMap fun a => field.map ([a, ·]))
    for op in (calls st shapes).flatten do
      if let some after := step st op then every (n - 1) after (op :: done)

abbrev Random := StateT StdGen IO

def below (n : Nat) : Random Nat := do
  let (k, g) := randNat (← get) 0 (n - 1)
  set g
  return k

def pick [Inhabited α] (l : List α) : Random α := do return l[← below l.length]!

def shape (st : State) (n : Nat) : Random (List Slot) := do
  let mut ss := []
  for _ in List.range n do
    let k ← below 6
    if k = 0 ∨ st.roots.isEmpty then ss := .word :: ss
    else if k = 1 then ss := .hole :: ss
    else ss := .ref (← pick st.roots) :: ss
  return ss

partial def program (n : Nat) (st : State) : Random Unit := do
  if n = 0 then close st else
  let mut shapes := []
  for size in [0, 1, 2, 2, 3, 3, 4, 7, 20] do shapes := (← shape st size) :: shapes
  for p in st.roots.eraseDups do
    let n := (slotsOf st.heap p).length
    shapes := (← shape st n) :: shapes
  let kinds := calls st shapes
  let op ← pick (← pick kinds)
  program (n - 1) (← run st op)

/-- Failures: `20 n` records one, `21` suspends, `22` resumes, `23` gives the outcome in order. At
    most 9 failures and 32 suspended cleanups, which is what `fixed_rt_gpu.cpp` has room for. -/
partial def failures (n : Nat) (r : Failure.Record Nat) : Random Unit := do
  if n = 0 then
    match r.kept with
    | [] => println! "23 {(Failure.Failure.all r.pending).length} {" ".intercalate ((Failure.Failure.all r.pending).map toString)}"
    | _ :: _ => next .resume
  else match ← below 3 with
    | 0 => next (if r.pending.isNone ∧ recorded r < 9 then .abort n else suspend)
    | 1 => next suspend
    | _ => next (if r.kept.isEmpty then .suspend else .resume)
where
  recorded (r : Failure.Record Nat) : Nat :=
    ((r.pending :: r.kept).map fun f => (Failure.Failure.all f).length).sum
  suspend : Failure.Op Nat := if r.kept.length < 32 then .suspend else .resume
  next (op : Failure.Op Nat) : Random Unit := do
    match op with
    | .abort e => println! "20 {e}"
    | .suspend => println! "21"
    | .resume => println! "22"
    match r.step op with
    | some r => failures (n - 1) r
    | none => throw <| IO.userError "the model refuses a failure step"

def main : IO Unit := do
  every 4 .empty []
  let random : Random Unit := do
    for i in List.range 600 do program (20 + i % 100) .empty
    for i in List.range 2000 do failures (i % 40) ⟨none, []⟩
  let _ ← random.run (mkStdGen 20261222)
