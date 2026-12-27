import Fixed.Memory.Runtime.Lanes

/- References that the parent gives (spec/memory_management.md, Rule MM17.1.a).

   A lane of a `par` may put a counted value that was there before the fork into its result, though it
   changes no count of it. The parent makes the reference before the fork (`give_ok`), so the count
   already says what the join will find, and the lane only moves it.

   A cell the lane moves it into is one that the lane does nothing more with than to hand it on. In the
   model such cells belong to a lane of their own, `j`, and are allocated with a hole for each
   reference that is moved into them; the parent owns the references and fills the holes at the join.
   The code writes them at once. No other lane can tell (`Fork.Ok.unseen`), and the fills change no
   count and leave the parent with what a sequential program has (`Fork.keep_ok`). A lane that aborts
   has kept nothing, so the parent still owns what it gave, and drops it (`Fork.take_back`). -/
namespace Fixed.Memory.Runtime

variable {f : Fork} {l b l' : Lane} {st : State} {h' g : Heap} {p v head : Addr} {ds : List (List Nat)}
  {i j n : Nat}

/-- **The parent can give any number of references** to what it owns. -/
theorem give_ok : ∀ (k : Nat) {st : State}, Good st → p ∈ st.roots → ∃ h, exec st (List.replicate k (.dup p)) =
    some { st with heap := h, roots := List.replicate k p ++ st.roots } ∧
      Good { st with heap := h, roots := List.replicate k p ++ st.roots }
  | 0, st, good, _ => ⟨st.heap, rfl, good⟩
  | k + 1, st, good, hp => by
    have hl : legal st (.dup p) = true := by simpa [legal] using hp
    obtain ⟨st1, h1, g1, _⟩ := step_ok good _ hl
    obtain ⟨h, hd, e⟩ : ∃ h, dup st.heap p = some h ∧ { st with heap := h, roots := p :: st.roots } = st1 := by
      simpa [step, Option.bind_eq_some_iff] using h1
    subst e
    obtain ⟨h2, r, g2⟩ := give_ok k g1 (List.mem_cons_self ..)
    have e : List.replicate k p ++ p :: st.roots = List.replicate (k + 1) p ++ st.roots := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    dsimp only at r g2
    rw [e] at r g2
    exact ⟨h2, by rw [List.replicate_succ, exec, ite_eq_left hl, h1]; exact r, g2⟩

/-- **No other lane sees what a kept cell holds**: the call of lane `i` does the same in a heap `g` that differs from
    the model's in the cells of lane `j` only, such as one where their holes are filled already. -/
theorem Fork.Ok.unseen (k : f.Ok) (ne : i ≠ j) (hi : f.lanes[i]? = some l) (hj : f.lanes[j]? = some b) {o : LaneOp}
    (hl : laneLegal f.depth f.heap l o = true) (r : laneStep f.out f.heap l o = some (h', l'))
    (next : g.next = f.heap.next) (same : ∀ q, q ∉ b.own → g.cells q = f.heap.cells q) :
    ∃ g', laneStep f.out g l o = some (g', l') ∧ Sees (· ∈ l'.own) (Immortal f.before) h' g' := by
  have old : ∀ q, q < f.before.next → q ∉ b.own := fun q hq ho =>
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hq ((k.lane j b hj).own q ho).1)
  obtain ⟨ss, hs⟩ := k.still
  refine Fork.Ok.alone k hi hl r ⟨next, fun q hq => same q ?_⟩ (ss := ss) ((same _ (old _ k.out_old)).trans hs) fun n hn => ?_
  · exact hq.elim (fun hq => (k.apart i j l b ne hi hj).1 q hq) fun hq => old q (k.lent hq).1
  · have := (k.lane i l hi).holes n hn
    simpa [slotsOf, hs] using this

/-- **The join of a kept reference.** Slot `n` of the cell at the end of `path`, which the parent holds from `head`, is
    a hole, and the parent has given `v`. Then `v` is there after the fill, the parent no longer owns it, every count
    is exact, and no cell but that one has changed: the counts are those from before. -/
theorem Fork.keep_ok (k : f.Ok) {path : List Addr} (hv : v ∈ f.base) (heap : kindOf f.heap v = .heap)
    (hh : head ∈ (f.join ds).roots.erase v) (hole : (slotsOf f.heap (path.getLastD head))[n]? = some .hole)
    (hangs : hangs (unique f.heap) f.heap head path = true) :
    ∃ h, Runtime.step (f.join ds) (.fill head path n v) = some ⟨h, (f.join ds).roots.erase v, ds⟩ ∧
      Good ⟨h, (f.join ds).roots.erase v, ds⟩ ∧
      (slotsOf h (path.getLastD head))[n]? = some (.ref v) ∧
      (∀ q, q ≠ path.getLastD head → h.cells q = f.heap.cells q) ∧
      ∀ q, (h.cells q).map Cell.count = (f.heap.cells q).map Cell.count := by
  have good := (Fork.join_good (ds := ds) k).1
  have own : v ∈ (f.join ds).roots := List.mem_append_left _ hv
  obtain ⟨cv, hcv⟩ := good.valid.live v own
  have one := hangs_last path hangs
  generalize hc : path.getLastD head = c at *
  have hp := unique_ok one
  have hl : legal (f.join ds) (.fill head path n v) = true := by
    have hk : kindOf f.heap c = .heap := by simp only [kindOf, hp]; rfl
    have hf : fields (f.join ds) .heap [.ref v] = true := by
      have hcv : f.heap.cells v = some cv := hcv
      have : cv.count.kind = .heap := by simpa [kindOf, hcv] using heap
      have own := List.count_pos_iff.mpr own
      simp only [fields, targets, List.filterMap_cons, Slot.target, List.filterMap_nil, List.all_cons,
        List.count_cons_self, List.count_nil, Fork.join, hcv, Option.any_some, this] at own ⊢
      simp [Kind.mayPoint]; simp only [List.count_append] at own; omega
    have hh' : ((f.join ds).roots.erase v).contains head = true := by simpa using hh
    have hole' : ((slotsOf (f.join ds).heap c)[n]? == some .hole) = true := by
      simp only [Fork.join]; rw [hole]; rfl
    have hk' : kindOf (f.join ds).heap c = .heap := hk
    have hg : Runtime.hangs (unique (f.join ds).heap) (f.join ds).heap head path = true := hangs
    simp only [legal, hc, hh', hole', hk', hf, hg, Bool.true_or, Bool.and_self]
  obtain ⟨st2, h2, g2, _⟩ := step_ok good _ hl
  have hfill : fill f.heap c n v = some (f.heap.put c (some ⟨.counted 1, (slotsOf f.heap c).set n (.ref v)⟩)) := by
    simp only [fill, hp]; rw [ite_eq_left ⟨by simp, .inl hole⟩]
  have e : st2 = ⟨f.heap.put c (some ⟨.counted 1, (slotsOf f.heap c).set n (.ref v)⟩), (f.join ds).roots.erase v, ds⟩ := by
    simp only [Runtime.step, hc] at h2
    rw [show fill (f.join ds).heap c n v = _ from hfill] at h2
    exact (Option.some.inj h2).symm
  subst e
  refine ⟨_, h2, g2, ?_, fun q hq => put_other hq, fun q => ?_⟩
  · have lt : n < (slotsOf f.heap c).length := (List.getElem?_eq_some_iff.mp hole).1
    simp only [slotsOf, put_same, Option.map_some, Option.getD_some]
    exact List.getElem?_set_self lt
  · by_cases hq : q = c
    · subst hq; rw [put_same, hp]; rfl
    · rw [put_other hq]

/-- **The parent takes back** what it gave a lane that did not end: it owns it still. -/
theorem Fork.take_back (k : f.Ok) (hv : v ∈ f.base) :
    ∃ st, Runtime.step (f.join ds) (.drop v) = some st ∧ Good st ∧ st.roots = (f.join ds).roots.erase v := by
  have hl : legal (f.join ds) (.drop v) = true := by simp [legal, Fork.join, hv]
  obtain ⟨st, hs, g, _⟩ := step_ok (Fork.join_good (ds := ds) k).1 _ hl
  refine ⟨st, hs, g, ?_⟩
  simp only [Runtime.step, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at hs
  obtain ⟨_, _, e⟩ := hs
  cases e; rfl

namespace Examples

/- `par (List.Cons(1, xs), List.Cons(2, xs))`, with `xs` as cell 1: the parent gives two references, each lane builds
   its cell, and the join leaves `xs` with the count 3 that a sequential program gives it. -/
def xs : State := ⟨alloc (alloc .empty (.counted 1) [.hole, .hole]) (.counted 1) [.word], [0, 1], []⟩
def conses : Option Fork := (exec xs [.dup 1, .dup 1]).map fun st =>
  ⟨st.heap, st.roots, 0, 0, st.heap, [⟨[], [], [[]], [0]⟩, ⟨[], [], [[]], [1]⟩]⟩
def joined : Option State := do
  let f ← (← conses).exec [(1, .op (.alloc [.word, .hole])), (0, .op (.alloc [.word, .hole])), (0, .put 0 3), (1, .put 1 2)]
  exec (f.join []) [.fill 0 [2] 1 1, .fill 0 [3] 1 1]
example : joined.map (fun st => ((List.range st.heap.next).map (countOf st.heap), st.roots)) =
    some ([some (.counted 1), some (.counted 3), some (.counted 1), some (.counted 1)], [0, 1]) := by decide
/- All of it goes with the last references. -/
example : (joined.bind (exec · [.drop 0, .drop 1])).map (fun st => (List.range st.heap.next).map (countOf st.heap)) =
    some [none, none, none, none] := by decide

end Examples

end Fixed.Memory.Runtime
