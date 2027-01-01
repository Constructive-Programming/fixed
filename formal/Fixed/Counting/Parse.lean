import Fixed.Counting.Code
import Std.Data.HashMap

/- The text `CountedCore.scala` writes: words, a construct a letter and its parts. -/
namespace Fixed.Counting.Parse

structure Input where
  words : Array String
  at' : Nat := 0
  ids : Std.HashMap String Nat := {}
  names : Array String := #[]

abbrev P := EStateM String Input

def word : P String := do
  let s ← get
  if h : s.at' < s.words.size then
    set { s with at' := s.at' + 1 }
    return s.words[s.at']
  else throw "the input ends early"

def number : P Nat := do
  let w ← word
  match w.toNat? with
  | some n => return n
  | none => throw s!"not a number: {w}"

def flag : P Bool := return (← number) == 1

def place : P Place := do
  match ← number with
  | 0 => return .heap
  | 1 => return .own
  | 2 => return .dest
  | n => throw s!"not a place: {n}"

def ident (w : String) : P Var := do
  let s ← get
  match s.ids[w]? with
  | some n => return n
  | none =>
    let n := s.names.size
    set { s with ids := s.ids.insert w n, names := s.names.push w }
    return n

def cls (w : String) : Cls :=
  match w.toList.head? with
  | some 'b' | some 's' => .counted
  | some 'h' => .hole
  | some 'w' => .words
  | _ => .other

def variable' : P (Var × Cls) := do
  let w ← word
  return (← ident w, cls w)

def atom : P Atom := do
  let w ← word
  match w with
  | "_" | "\"" => return .none
  | "+" => return .bool true
  | "-" => return .bool false
  | _ => return .var (← ident w) (cls w)

def many (p : P α) : P (List α) := do
  let n ← number
  let mut out := #[]
  for _ in [0:n] do out := out.push (← p)
  return out.toList

mutual
partial def expr : P Expr := do
  match ← word with
  | "R" => return .ret (← atom)
  | "D" => return .dup (← variable').1 (← expr)
  | "X" => return .drop (← variable').1 (← expr)
  | "L" =>
    let (x, c) ← variable'
    let r ← rhs
    return .bind x c r (← expr)
  | w => throw s!"not an expression: {w}"
partial def rhs : P Rhs := do
  match ← word with
  | "m" => return .move (← atom)
  | "p" => let a ← flag; let _ ← many atom; return .prim a
  | "c" => return .call (← word) .heap (← many atom)
  | "d" => let to ← place; return .call (← word) to (← many atom)
  | "t" => return .catch (← word) (← many atom)
  | "r" => return .runtime (← word) (← flag) (← number) (← number) (← many atom)
  | "i" => return .cond (← atom) (← expr) (← expr)
  | "k" => return .con (← place) (← many atom)
  | "b" => return .lend (← number) (← many atom)
  | "l" => return .closure (← many word) (← place) (← many atom)
  | "g" => return .field (← atom) (← number)
  | "s" => return .switch (← atom) (← many expr)
  | "v" => return .indirect (← many atom)
  | "q" => return .holds (← atom) (← word)
  | "u" => return .reuse (← atom) (← many atom)
  | "h" => return .hole (← atom) (← number)
  | "f" => return .fill (← atom) (← atom)
  | "P" => return .panic
  | w => throw s!"not a right-hand side: {w}"
end

def fn : P Fn := do
  let kind ← word
  unless kind == "fn" || kind == "fd" || kind == "fl" do throw "expected a function"
  modify fun s => { s with ids := {}, names := #[] }
  let name ← word
  let params ← many do
    let (x, c) ← variable'
    return { var := x, cls := c, borrowed := ← flag }
  let body ← expr
  return { name, dest := kind == "fd", lends := kind == "fl", params, body, names := (← get).names }

partial def programs (done : Array Program := #[]) : P (Array Program) := do
  let s ← get
  if s.at' == s.words.size then return done
  unless (← word) == "program" do throw "expected a program"
  let name ← word
  let indirect ← many word
  programs (done.push { name, indirect, fns := ← many fn })

def read (text : String) : Except String (Array Program) :=
  let lines := (text.splitOn "\n").filter (!·.startsWith "#")
  let words := lines.flatMap fun l => (l.splitOn " ").filter (· ≠ "")
  match programs.run { words := words.toArray } with
  | .ok ps _ => .ok ps
  | .error e s => .error s!"{e} at word {s.at'}"

end Fixed.Counting.Parse
