import Fixed.Memory.Runtime.Stacks
import Fixed.Memory.Runtime.Lanes

/- Lanes that build a result on a frame (Rules MM7.1, MM17.1). One stack cannot serve two lanes: both
   would move its top. So a side that another thread runs builds in an area of its own, and at the join
   the parent links the chunks of that area into the area of its destination. No cell moves.

   First the cells: after the join every frame cell lies on the stack of its scope, as if the parent had
   built it, so all of `Stacks.lean` goes on to hold (`join_on`), and the return that ends the scope frees
   the lanes' cells with the others (`join_reset`). Then the chunks: a mark taken before the fork still
   finds its place (`link_reset`), and every chunk stays in one area or is freed once (`link_chunks`). -/
namespace Fixed.Memory.Runtime

variable {own : List Nat → Nat} {st st' : State} {sk : Stacks} {areas : List (Nat × Bumps)}

/-! ## The cells -/

/-- The areas that go on stack `b`, each with the scope it is for. The sides of a tree's `unfold` all build
    for one scope; the arguments of a `par` may each have another. -/
def linked (sk : Stacks) (areas : List (Nat × Bumps)) (b : Nat) : Bumps :=
  areas.flatMap fun a => if stackOf sk.acts a.1 = b then a.2 else []

/-- The stacks after the join of sides that each built in an area of its own. -/
def Stacks.link (sk : Stacks) (areas : List (Nat × Bumps)) : Stacks :=
  { sk with now := fun b => linked sk areas b ++ sk.now b }

theorem mem_linked {b : Nat} {x : Nat × Nat} :
    x ∈ linked sk areas b ↔ ∃ a ∈ areas, stackOf sk.acts a.1 = b ∧ x ∈ a.2 := by
  simp only [linked, List.mem_flatMap]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  split <;> simp [*]

/-- What the sides did to the heap, the parent's own new cells counted as more areas. Of the frame
    cells that were there none has another scope now, and each new one is in the area of a side, whose own
    scopes have ended: what is left there is the result. -/
structure Sides (st st' : State) (areas : List (Nat × Bumps)) : Prop where
  dests : st'.dests = st.dests
  next : st.heap.next ≤ st'.heap.next
  kept : ∀ p, p < st.heap.next → ∀ c, st'.heap.cells p = some c →
    ∃ c', st.heap.cells p = some c' ∧ c'.count.kind = c.count.kind
  made : ∀ p, st.heap.next ≤ p → ∀ k ss, st'.heap.cells p = some ⟨.frame k, ss⟩ → ∃ a ∈ areas, (p, k) ∈ a.2
  area : ∀ a ∈ areas, ∀ x ∈ a.2, x.2 = a.1 ∧ st.heap.next ≤ x.1 ∧ x.1 < st'.heap.next ∧
    ∀ c, st'.heap.cells x.1 = some c → c.count.kind = .frame a.1

/-- Lanes as in `Lanes.lean` do that, whatever the order of their calls, if at the join each lane's area has
    the frame cells it made and only those, for the scope its result goes to. -/
theorem Fork.sides {f : Fork} (k : f.Ok) {ds : List (List Nat)} (dest : Lane → Nat) (area : Lane → Bumps)
    (all : ∀ l ∈ f.lanes, ∀ p ∈ l.own, ∀ n ss, f.heap.cells p = some ⟨.frame n, ss⟩ → (p, n) ∈ area l)
    (only : ∀ l ∈ f.lanes, ∀ x ∈ area l, x.2 = dest l ∧ x.1 ∈ l.own ∧
      ∀ c, f.heap.cells x.1 = some c → c.count.kind = .frame (dest l)) :
    Sides ⟨f.before, f.base, ds⟩ (f.join ds) (f.lanes.map fun l => (dest l, area l)) where
  dests := rfl
  next := k.next
  kept p hp c hc := by
    by_cases e : p = f.out
    · subst e
      obtain ⟨_, h⟩ := k.one
      obtain ⟨_, h'⟩ := k.still
      have := h'.symm.trans hc
      cases this; exact ⟨_, h, rfl⟩
    · exact ⟨c, (k.kept p hp e).symm.trans hc, rfl⟩
  made p hp n ss hc := by
    obtain ⟨l, hl, hm⟩ := k.new p _ hp hc
    exact ⟨(dest l, area l), List.mem_map.mpr ⟨l, hl, rfl⟩, all l hl p hm n ss hc⟩
  area a ha x hx := by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hd, hm, tag⟩ := only l hl x hx
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hl
    have own := (k.lane i l hi).own x.1 hm
    exact ⟨hd, own.1, own.2, tag⟩

/-- **The join.** The parent goes on with stacks that agree with the heap. -/
theorem join_on (o : On st sk) (s : Sides st st' areas)
    (hd : ∀ a ∈ areas, a.1 = st.scope ∨ a.1 ∈ st.dests.headD []) : On st' (sk.link areas) where
  dests := s.dests.trans o.dests
  within := o.within.grow fun b => by
    refine ⟨linked sk areas b, rfl, fun x hx => ?_⟩
    obtain ⟨a, ha, hb, hx⟩ := mem_linked.mp hx
    rw [(s.area a ha x hx).1]; exact ⟨o.dest (hd a ha), hb⟩
  held p k ss hc := by
    by_cases old : p < st.heap.next
    · obtain ⟨c, hp, hk⟩ := s.kept p old _ hc
      obtain ⟨b, hb⟩ := o.held p k _ (hp.trans (congrArg some (kind_frame hk)))
      exact ⟨b, List.mem_append_right _ hb⟩
    · obtain ⟨a, ha, hm⟩ := s.made p (Nat.not_lt.mp old) k ss hc
      exact ⟨stackOf sk.acts a.1, List.mem_append_left _ (mem_linked.mpr ⟨a, ha, rfl, hm⟩)⟩
  tags b p k hm := by
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨a, ha, _, hm⟩ := mem_linked.mp hm
      obtain ⟨hk, _, lt, tag⟩ := s.area a ha _ hm
      simp only at hk; subst hk; exact ⟨lt, tag⟩
    · have old := o.tags b p k hm
      refine ⟨Nat.lt_of_lt_of_le old.1 s.next, fun c hc => ?_⟩
      obtain ⟨c', hp, hk⟩ := s.kept p old.1 c hc
      exact hk.symm.trans (old.2 c' hp)

/-- **One reset frees the lanes' cells too.** The return that ends a scope moves one top back, and that
    frees the cells of the scope, those the sides built for it among them, and no other. -/
theorem join_reset (o : On st sk) (s : Sides st st' areas)
    (hd : ∀ a ∈ areas, a.1 = st.scope ∨ a.1 ∈ st.dests.headD []) (h : 0 < st'.scope) :
    pop st'.heap (sk.link areas).popped = reset st'.heap st'.scope :=
  pop_is_reset (join_on o s hd) h

/-- **After the join** the parent runs on, on its stacks, as `Machine.lean` says. -/
theorem join_run (own_ok : ∀ used, own used ∉ used) (g : Good st') (o : On st sk) (s : Sides st st' areas)
    (hd : ∀ a ∈ areas, a.1 = st.scope ∨ a.1 ∈ st.dests.headD []) (ops : List Op) :
    (run own st' (sk.link areas) ops).map Prod.fst = exec st' ops :=
  (run_ok own_ok ops g (join_on o s hd)).1

/- A `par` in scope 2 with a side for the caller's result, scope 1, and one for its own frame: each area goes
   on its own stack, above what is there. -/
example : let sk : Stacks := ⟨fun b => if b = 0 then [(3, 1)] else [(4, 2)],
      [⟨[1], 1, fun _ => []⟩, ⟨[], 0, fun _ => []⟩]⟩
    let now := (sk.link [(1, [(6, 1), (5, 1)]), (2, [(7, 2)])]).now
    (now 0, now 1) = ([(6, 1), (5, 1), (3, 1)], [(7, 2), (4, 2)]) := by decide

/-! ## The chunks -/

/-- A chunk in use: its name, and its cells, the last one first. -/
abbrev Chunk := Nat × Bumps

/-- An area as the runtime has it: the chunks in use, the current one first, and those above the top, kept
    for reuse. -/
structure Area where
  used : List Chunk
  spare : List Nat

def Area.cells (a : Area) : Bumps := a.used.flatMap Prod.snd

def Area.chunks (a : Area) : List Nat := a.used.map Prod.fst ++ a.spare

/-- A mark: how many chunks were in use, and how many cells were in the current one. -/
def Area.mark (a : Area) : Nat × Nat := (a.used.length, (a.used.head?.map (·.2.length)).getD 0)

/-- Back to a mark: whole chunks are set aside, and the one the mark is in loses the cells above it. -/
def Area.reset (a : Area) (m : Nat × Nat) : Area :=
  let above := a.used.length - m.1
  ⟨match a.used.drop above with
    | [] => []
    | (n, cs) :: rest => (n, cs.drop (cs.length - m.2)) :: rest,
   (a.used.take above).map Prod.fst ++ a.spare⟩

/-- The chunks of `x`, which is above all of `a` from now on; and the chunks this frees, the spare ones of
    `a`: kept as well, they would add up where a program forks in a loop. -/
def Area.link (a x : Area) : Area × List Nat := (⟨x.used ++ a.used, x.spare⟩, a.spare)

variable {a x : Area}

/-- What `Stacks.link` says of cells is what linking the chunks does. -/
theorem link_cells : (a.link x).1.cells = x.cells ++ a.cells := by simp [Area.link, Area.cells]

/-- **A mark survives.** Back to a mark that the parent took before the fork, the area has the cells it had. -/
theorem link_reset : ((a.link x).1.reset a.mark).cells = a.cells ∧
    ((a.link x).1.reset a.mark).used = a.used := by
  have h : ((a.link x).1.reset a.mark).used = a.used := by
    obtain ⟨used, spare⟩ := a
    have n : (x.used ++ used).length - used.length = x.used.length := by simp
    simp only [Area.link, Area.reset, Area.mark, n, List.drop_left]
    cases used with
    | nil => rfl
    | cons c rest => simp
  exact ⟨by simp only [Area.cells, h], h⟩

/-- **No chunk is lost, and none is in two places.** -/
theorem link_chunks : ((a.link x).1.chunks ++ (a.link x).2).Perm (a.chunks ++ x.chunks) := by
  refine List.perm_iff_count.mpr fun c => ?_
  simp only [Area.link, Area.chunks, List.map_append, List.count_append]; omega

/-- A reset frees no chunk and makes none. -/
theorem reset_chunks {m : Nat × Nat} : (a.reset m).chunks.Perm a.chunks := by
  obtain ⟨used, spare⟩ := a
  have names : (match used.drop (used.length - m.1) with
      | [] => []
      | (n, cs) :: rest => (n, cs.drop (cs.length - m.2)) :: rest).map Prod.fst =
      (used.drop (used.length - m.1)).map Prod.fst := by split <;> simp_all
  have all : used.map Prod.fst = (used.take (used.length - m.1)).map Prod.fst ++
      (used.drop (used.length - m.1)).map Prod.fst := by rw [← List.map_append, List.take_append_drop]
  refine List.perm_iff_count.mpr fun c => ?_
  simp only [Area.reset, Area.chunks, names, all, List.count_append]; omega

end Fixed.Memory.Runtime
