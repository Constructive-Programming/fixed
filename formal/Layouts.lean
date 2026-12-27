import Fixed.Layout

/- Types with their sizes, for the compiler's `Size` (`SizeSuite`) and the C runtime's `fx_w_data`
   (`conformance/layouts.c`) to compute again. The list is in `compiler/src/test/fixed/layouts.txt`, and `run.sh`
   fails where it is not what this program prints.

   A line is a list of numbers. First the type: 0 `()`, 1 `bool`, 2 `u8`, 3 `u16`, 4 `u32`, 5 `char`, 6 `u64`, 7 a
   reference, 8 data: its number of variants, and for each its number of fields and the fields. Then its size: the bytes
   it uses of its word if it is an immediate, else 0; its words; the map of them as a number, the first word lowest; the
   spare patterns (byte, first, how many). Then, for data with a tag word, the word of each field. -/
open Fixed.Layout

inductive Plain where
  | leaf (code : Nat)
  | data (variants : List (List Plain))
  deriving Inhabited

partial def Plain.codes : Plain → List Nat
  | .leaf c => [c]
  | .data vs => 8 :: vs.length :: vs.flatMap fun fs => fs.length :: fs.flatMap codes

instance : Inhabited (Ty 0) := ⟨.cell⟩

partial def Plain.type : Plain → Ty 0
  | .leaf 0 => .prim 1 1
  | .leaf 1 => .prim 1 2
  | .leaf 2 => .prim 1 (2 ^ 8)
  | .leaf 3 => .prim 2 (2 ^ 16)
  | .leaf 4 => .prim 4 (2 ^ 32)
  | .leaf 5 => .prim 4 0x110000
  | .leaf 6 => .prim 8 (2 ^ 64)
  | .leaf _ => .cell
  | .data vs => .data (cases (vs.map (·.map type)))

def bits (m : List Bool) : Nat := m.foldr (fun b n => 2 * n + b.toNat) 0

/-- The words of the fields, if the type has a tag word. -/
def places (t : Plain) : List Nat :=
  match t with
  | .leaf _ => []
  | .data vs =>
    let cs := vs.map (·.map fun f => size closed f.type)
    let all := overlaid cs
    if sum cs = .words all ⟨0, cs.length, 256 - cs.length⟩ then
      (cs.foldl (fun (laid, out) ss => let (l, ps) := place laid 1 ss; (l, out ++ ps)) ([false], [])).2
    else []

def line (t : Plain) : String :=
  let s := size closed t.type
  let bytes := match s with | .packed b _ => b | .words _ _ => 0
  let u := s.spare
  " ".intercalate ((t.codes ++ [bytes, s.count, bits s.map, u.pos, u.first, u.free] ++ places t).map toString)

def below (n : Nat) : StateM StdGen Nat := modifyGet fun g => let (k, g) := randNat g 0 (n - 1); (k, g)

def several {α} (n : Nat) (one : StateM StdGen α) : StateM StdGen (List α) := (List.replicate n ()).mapM fun _ => one

partial def some' (depth : Nat) : StateM StdGen Plain := do
  if depth = 0 || (← below 3) = 0 then return .leaf (← below 8)
  let variants := 1 + (← below 4)
  .data <$> several variants do several (← below 4) (some' (depth - 1))

def main : IO Unit := do
  for c in List.range 8 do println! line (.leaf c)
  /- Every one of up to two variants of up to one field, then more than 256 values and more than 256 variants. -/
  let few := [] :: (List.range 8).map fun c => [Plain.leaf c]
  println! line (.data [])
  for a in few do println! line (.data [a])
  for a in few do for b in few do println! line (.data [a, b])
  println! line (.data (List.replicate 256 []))
  println! line (.data (List.replicate 257 []))
  println! line (.data (List.replicate 200 [.leaf 1]))
  println! line (.data (List.replicate 257 [] ++ [[.leaf 7]]))
  let (ts, _) := (several 600 (some' 3)).run (mkStdGen 1)
  for t in ts do println! line t
