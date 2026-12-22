import Fixed.Memory.Runtime.Stacks
import Fixed.Memory.Runtime.Total
import Fixed.Memory.Runtime.Failure

/- The shapes derived code builds (MM7.1, §11), as calls of the runtime. -/
namespace Fixed.Memory.Runtime.Examples

/-- The live cells after a program, and what it still owns; `none` where a call is refused. -/
def outcome (ops : List Op) : Option (List (Addr × Cell) × List Addr) :=
  (exec .empty ops).map fun st =>
    ((List.range st.heap.next).filterMap fun p => (st.heap.cells p).map (p, ·), st.roots)

/-- `[a, b]` in order: each cell before the next, the empty list a static cell. -/
def list : List Op :=
  [.static [], .alloc [.word, .hole], .alloc [.word, .hole], .fill 1 [] 1 2, .fill 1 [2] 1 0]

example : outcome list = some
    ([(0, ⟨.static, []⟩), (1, ⟨.counted 1, [.word, .ref 2]⟩), (2, ⟨.counted 1, [.word, .ref 0]⟩)], [1]) := by
  decide

/- Its one owner gone, no counted cell is left. -/
example : outcome (list ++ [.drop 1]) = some ([(0, ⟨.static, []⟩)], []) := by decide

/- An abort part-way: the holes hold markers, and the drop of the first cell frees what was built. -/
example : outcome ((list.take 4) ++ [.drop 1]) = some ([(0, ⟨.static, []⟩)], [0]) := by decide

/- The same drop without the markers reads an unwritten slot. -/
example : (drop (alloc .empty (.counted 1) [.word, .junk]) 0).isNone := by decide

/- A hole is filled once. -/
example : outcome (list ++ [.static [], .fill 1 [] 1 3]) = none := by decide

/- A builder cannot tie a cycle: its own cell is not a value it can give away and still hold. -/
example : outcome [.alloc [.hole], .fill 0 [] 0 0] = none := by decide

/- A cell that something else holds is not under construction. -/
example : outcome [.static [], .alloc [.hole], .dup 1, .fill 1 [] 0 0] = none := by decide

/- A tree node before its children: older cells point to younger ones. -/
example : outcome [.alloc [.hole, .word, .hole], .alloc [.word], .fill 0 [] 0 1, .alloc [.word],
    .fill 0 [] 2 2] = some
    ([(0, ⟨.counted 1, [.ref 1, .word, .ref 2]⟩), (1, ⟨.counted 1, [.word]⟩), (2, ⟨.counted 1, [.word]⟩)],
      [0]) := by decide

/- A list rebuilt in place: the tail moves out (mask 2), the cell becomes a token, and the new cell
   takes its block, hole first. The addresses stay. -/
example : outcome (list ++ [.reuse 1 2, .allocAt 1 [.word, .hole], .reuse 2 2, .allocAt 2 [.word, .hole],
    .fill 1 [] 1 2, .fill 1 [2] 1 0]) = outcome list := by decide

/- The same list held twice: the test fails, the moved tail is counted, and the old list stays. -/
example : outcome (list ++ [.dup 1, .reuse 1 2]) = some
    ([(0, ⟨.static, []⟩), (1, ⟨.counted 1, [.word, .ref 2]⟩), (2, ⟨.counted 2, [.word, .ref 0]⟩)],
      [2, 1]) := by decide

/- Without the test (`fx_reuse_excl`), a list held twice is refused. -/
example : outcome (list ++ [.dup 1, .reuseExcl 1 2]) = none := by decide

/- A frame cell may point to older frames and to static cells, not to the heap; its scope ends only
   when nothing owned points into it, and the reset drops nothing. -/
example : outcome [.static [], .enter [], .frame [.ref 0], .leave] = none := by decide
example : outcome [.static [], .enter [], .frame [.ref 0], .drop 1, .leave] = some
    ([(0, ⟨.static, []⟩)], []) := by decide
example : outcome [.alloc [], .enter [], .frame [.ref 0]] = none := by decide

/-- `list` on a frame: the holes are filled with cells of the same frame and the static empty list. -/
def frameList : List Op :=
  [.static [], .enter [], .frame [.word, .hole], .frame [.word, .hole], .fill 1 [] 1 2, .fill 1 [2] 1 0]

example : outcome frameList = some
    ([(0, ⟨.static, []⟩), (1, ⟨.frame 1, [.word, .ref 2]⟩), (2, ⟨.frame 1, [.word, .ref 0]⟩)], [1]) := by
  decide

/- The reset takes the list back whole, and part-way, a hole still open, as an abort leaves it. -/
example : outcome (frameList ++ [.drop 1, .leave]) = some ([(0, ⟨.static, []⟩)], []) := by decide
example : outcome (frameList.take 4 ++ [.drop 1, .drop 2, .leave]) = some ([(0, ⟨.static, []⟩)], [0]) := by
  decide

/- A tree node before its children, on a frame. -/
example : outcome [.enter [], .frame [.hole, .word, .hole], .frame [.word], .fill 0 [] 0 1, .frame [.word],
    .fill 0 [] 2 2, .drop 0, .leave] = some ([], []) := by decide

/- A hole of a frame cell takes a cell of an outer frame, not of an inner one, nor a heap cell. -/
example : outcome [.enter [], .frame [], .enter [], .frame [.hole], .fill 1 [] 0 0, .drop 1, .leave, .leave] =
    some ([], []) := by decide
example : outcome [.enter [], .frame [.hole], .enter [], .frame [], .fill 0 [] 0 1] = none := by decide
example : outcome [.alloc [], .enter [], .frame [.hole], .fill 1 [] 0 0] = none := by decide

/- Why not: the runtime would fill it, and the reset would leave a heap cell nobody owns. -/
example : (((fill (alloc (alloc .empty (.counted 1) []) (.frame 1) [.hole]) 1 0 0).map (reset · 1)).bind
    (·.cells 0)) = some ⟨.counted 1, []⟩ := by decide

/- Nor a value that reaches the cell itself: the runtime reads no count that would tell. -/
example : outcome [.enter [], .frame [.hole], .dup 0, .fill 0 [] 0 0] = none := by decide
example : outcome [.enter [], .frame [.hole], .dup 0, .frame [.ref 0], .fill 0 [] 0 1] = none := by decide

/-! ## Results on another stack (`Stacks.lean`)

A loop's jump to its own start is its return and the same call again. -/

/-- What lies on stacks 0 to 2 after a program, from the bottom; `none` where a call is refused. -/
def layout (own : List Nat → Nat) (ops : List Op) : Option (List (List Addr)) :=
  (run own .empty .empty ops).map fun (_, sk) =>
    (List.range 3).map fun b => ((sk.now b).map Prod.fst).reverse

/-- An `unfold` that builds a list of three in its caller's scope, 1. Each step makes a temporary, then
    the list's next cell, fills the cell before and jumps. The temporaries are 1, 3 and 5. -/
def unfold : List Op :=
  [.static [], .enter [], .enter [1],
    .frame [.word], .result 1 [.word, .hole], .drop 1, .leave, .enter [1],
    .frame [.word], .result 1 [.word, .hole], .fill 2 [] 1 4, .drop 3, .leave, .enter [1],
    .frame [.word], .result 1 [.word, .hole], .fill 2 [4] 1 6, .drop 5, .fill 2 [4, 6] 1 0, .leave]

/- On two stacks the list's cells are neighbours and each temporary is gone at the jump. -/
example : layout free unfold = some [[2, 4, 6], [], []] := by decide
example : layout free (unfold.take 11) = some [[2, 4], [3], []] := by decide

/- On one stack the first jump would free the list's first cell, which the loop still holds. -/
example : ((run (fun _ => 0) .empty .empty (unfold.take 7)).map fun (st, _) =>
    (st.roots, st.heap.cells 2)) = some ([2, 0], none) := by decide
example : layout (fun _ => 0) unfold = none := by decide

/- So on one stack a temporary has to last as long as the list, and lies between its cells. -/
example : layout free (unfold.map fun | .frame ss => .result 1 ss | op => op) =
    some [[1, 2, 3, 4, 5, 6], [], []] := by decide

/-- A `partition` with two destinations: the scope of its caller's caller, 1, for one list and its
    caller's own, 2, for the other. The temporaries are 0, 2, 4 and 6. -/
def partition : List Op :=
  [.enter [], .enter [1], .enter [1, 2],
    .frame [.word], .result 1 [.word], .drop 0, .leave, .enter [1, 2],
    .frame [.word], .result 2 [.word], .drop 2, .leave, .enter [1, 2],
    .frame [.word], .result 1 [.word, .ref 1], .drop 4, .leave, .enter [1, 2],
    .frame [.word], .result 2 [.word, .ref 3], .drop 6, .leave]

/- Three stacks: each list has its own, and the temporaries are on the third. The caller's return
   takes back the second list and leaves the first. -/
example : layout free (partition.take 19) = some [[1, 5], [3], [6]] := by decide
example : layout free partition = some [[1, 5], [3, 7], []] := by decide
example : layout free (partition ++ [.drop 7, .leave]) = some [[1, 5], [], []] := by decide

/- A callee cannot be given a scope that its caller could not build in. -/
example : outcome [.enter [], .enter [], .enter [1]] = none := by decide
example : outcome [.enter [], .enter [], .result 1 [.word]] = none := by decide

end Fixed.Memory.Runtime.Examples
