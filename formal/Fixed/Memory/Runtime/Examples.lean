import Fixed.Memory.Runtime.Machine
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
example : outcome [.static [], .enter, .frame [.ref 0], .leave] = none := by decide
example : outcome [.static [], .enter, .frame [.ref 0], .drop 1, .leave] = some
    ([(0, ⟨.static, []⟩)], []) := by decide
example : outcome [.alloc [], .enter, .frame [.ref 0]] = none := by decide

end Fixed.Memory.Runtime.Examples
