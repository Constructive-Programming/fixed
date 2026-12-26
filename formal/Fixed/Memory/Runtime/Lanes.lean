import Fixed.Memory.Runtime.Local

/- Lanes over one heap (spec/memory_management.md §17), whose calls interleave in any order.

   A lane only borrows: it starts with no counted reference, so every count it changes is that of a
   cell it made (Rule MM17.1). Its elements go into slots of the parent's cell `out`, which no other
   lane writes. Then the plain, non-atomic counts of the runtime are enough (Rule MM17.2): no lane
   touches a cell that another one writes (`Local.lean`), and the parent goes on at the join as if it
   had made the calls itself.

   A lane's loads from what it borrows are no calls of the runtime, so they are not here; `kept` says
   that those cells do not change. Not modelled: the allocators of the lanes (`next` hands out names,
   not memory), and scalar elements, which are plain stores. -/
namespace Fixed.Memory.Runtime

/-- A lane: the cells it made, the references it owns, its open activations with the parent's below
    them, and the slots of `out` it still has to fill. -/
structure Lane where
  own : List Addr
  roots : List Addr
  dests : List (List Nat)
  slots : List Nat

inductive LaneOp where
  | op (o : Op)
  /-- Element `i` is done: `v` moves into its slot of `out`. -/
  | put (i : Nat) (v : Addr)
  deriving DecidableEq, Repr

def Lane.state (h : Heap) (l : Lane) : State := ⟨h, l.roots, l.dests⟩

/-- `legal`, for the lane alone; it fills no cell but its own, and leaves no scope of the parent. -/
def laneLegal (depth : Nat) (h : Heap) (l : Lane) : LaneOp → Bool
  | .op (.fill head path i v) =>
    legal (l.state h) (.fill head path i v) && l.own.contains (path.getLastD head)
  | .op .leave => legal (l.state h) .leave && decide (depth < l.dests.length)
  | .op o => legal (l.state h) o
  | .put i v => l.slots.contains i && fields (l.state h) .heap [.ref v]

def laneStep (out : Addr) (h : Heap) (l : Lane) : LaneOp → Option (Heap × Lane)
  | .op .leave => some (resetIn l.own.contains h l.dests.length, { l with dests := l.dests.tail })
  | .op o => (step (l.state h) o).map fun st => (st.heap,
      { l with
        own := if (placed (l.state h) o).isSome then h.next :: l.own else l.own
        roots := st.roots
        dests := st.dests })
  | .put i v => (fill h out i v).map fun h' =>
      (h', { l with roots := l.roots.erase v, slots := l.slots.erase i })

/-- A fork: the heap as it was, what the parent owns, `out` among it, and the heap now. -/
structure Fork where
  before : Heap
  base : List Addr
  depth : Nat
  out : Addr
  heap : Heap
  lanes : List Lane

def Fork.owned (ls : List Lane) : List Addr := ls.flatMap Lane.roots

/-- One call of lane `i`. -/
def Fork.step (f : Fork) (i : Nat) (o : LaneOp) : Option Fork := do
  let l ← f.lanes[i]?
  if laneLegal f.depth f.heap l o then
    let (h, l') ← laneStep f.out f.heap l o
    some { f with heap := h, lanes := f.lanes.set i l' }
  else none

/-- The calls of all lanes, in the order they happen. -/
def Fork.exec (f : Fork) : List (Nat × LaneOp) → Option Fork
  | [] => some f
  | (i, o) :: os => (f.step i o).bind (Fork.exec · os)

/-- The parent goes on, with what the lanes own. -/
def Fork.join (f : Fork) (dests : List (List Nat)) : State := ⟨f.heap, f.base ++ Fork.owned f.lanes, dests⟩

structure Lane.Ok (f : Fork) (l : Lane) : Prop where
  own : ∀ p ∈ l.own, f.before.next ≤ p ∧ p < f.heap.next
  part : Part (· ∈ l.own) (Immortal f.before) f.heap
  roots : ∀ p ∈ l.roots, p ∈ l.own ∨ Immortal f.before p
  nodup : l.slots.Nodup
  holes : ∀ i ∈ l.slots, (slotsOf f.heap f.out)[i]? = some .hole

structure Fork.Ok (f : Fork) : Prop where
  was : Good ⟨f.before, f.base, []⟩
  mem : f.out ∈ f.base
  one : ∃ ss, f.before.cells f.out = some ⟨.counted 1, ss⟩
  /-- `out` stays the parent's alone. -/
  still : ∃ ss, f.heap.cells f.out = some ⟨.counted 1, ss⟩
  good : Good ⟨f.heap, f.base ++ Fork.owned f.lanes, []⟩
  next : f.before.next ≤ f.heap.next
  /-- What the lanes borrow is as it was, its counts included. -/
  kept : ∀ p, p < f.before.next → p ≠ f.out → f.heap.cells p = f.before.cells p
  new : ∀ p c, f.before.next ≤ p → f.heap.cells p = some c → ∃ l ∈ f.lanes, p ∈ l.own
  lane : ∀ (i : Nat) (l : Lane), f.lanes[i]? = some l → l.Ok f
  apart : ∀ (i j : Nat) (a b : Lane), i ≠ j → f.lanes[i]? = some a → f.lanes[j]? = some b →
    (∀ p ∈ a.own, p ∉ b.own) ∧ ∀ k ∈ a.slots, k ∉ b.slots

variable {f f' : Fork} {l l' : Lane} {h h' g : Heap} {p q : Addr} {rs rest : List Addr}
  {ds : List (List Nat)} {i j : Nat} {op : Op} {M I : Addr → Prop}

theorem Immortal.old (v : Exact h rs) (hq : Immortal h q) : q < h.next :=
  have ⟨c, hc, _⟩ := hq; v.fresh q c hc

theorem Immortal.deep (v : Exact h rs) {c : Cell} (hq : Immortal h q) (hc : h.cells q = some c)
    (hp : p ∈ targets c.slots) : Immortal h p := by
  obtain ⟨d, hd, hk⟩ := hq
  rw [hc] at hd; cases hd
  obtain ⟨t, ht, hm⟩ := v.points q c hc p hp
  refine ⟨t, ht, fun e => hk ?_⟩
  rw [e] at hm
  cases hc : c.count.kind <;> simp [hc, Kind.mayPoint] at hm ⊢

/-! ## A lane's call is a call of the whole program -/

theorem without_append : ∀ (ts : List Addr) {rs : List Addr}, (∀ q, ts.count q ≤ rs.count q) →
    without (rs ++ rest) ts = without rs ts ++ rest
  | [], _, _ => rfl
  | t :: ts, rs, hc => by
    have ht : t ∈ rs := List.count_pos_iff.mp (by have := hc t; simp at this; omega)
    simp only [without, List.foldl_cons]
    rw [List.erase_append_left _ ht]
    refine without_append ts fun q => ?_
    have := hc q
    rw [List.count_cons] at this; rw [List.count_erase]; omega

theorem fields_le {k : Kind} {ss : List Slot} (hf : fields ⟨h, rs, ds⟩ k ss = true) :
    ∀ q, (targets ss).count q ≤ rs.count q := fun q => by
  have := (fields_ok hf).2.2 q; rw [List.count_append] at this; dsimp only at this; omega

theorem fields_append {k : Kind} {ss : List Slot} (hf : fields ⟨h, rs, ds⟩ k ss = true) :
    fields ⟨h, rs ++ rest, ds⟩ k ss = true := by
  simp only [fields, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hf ⊢
  refine ⟨hf.1, fun q hq => ⟨?_, (hf.2 q hq).2⟩⟩
  rw [List.count_append]; have := (hf.2 q hq).1; omega

/-- What the others own does not matter to a call. -/
theorem step_rest (nl : op ≠ .leave) (hl : legal ⟨h, rs, ds⟩ op = true) :
    legal ⟨h, rs ++ rest, ds⟩ op = true ∧ step ⟨h, rs ++ rest, ds⟩ op =
      (step ⟨h, rs, ds⟩ op).map fun st => { st with roots := st.roots ++ rest } := by
  cases op with
  | alloc ss | static ss | frame ss =>
    exact ⟨fields_append hl, by simp [step, State.scope, without_append _ (fields_le hl)]⟩
  | result d ss =>
    simp only [legal, Bool.and_eq_true] at hl ⊢
    exact ⟨⟨hl.1, fields_append hl.2⟩, by simp [step, without_append _ (fields_le hl.2)]⟩
  | dup p =>
    simp only [legal, List.contains_eq_mem, decide_eq_true_eq] at hl
    exact ⟨by simp [legal, hl], by cases hd : dup h p <;> simp [step, hd]⟩
  | read p i =>
    simp only [legal, List.contains_eq_mem, Bool.and_eq_true, decide_eq_true_eq] at hl
    refine ⟨by simp [legal, hl.1, hl.2], ?_⟩
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hl.2
    simp only [step, hq, Option.bind_eq_bind, Option.bind_some]
    cases hd : dup h q <;> simp
  | drop p =>
    simp only [legal, List.contains_eq_mem, decide_eq_true_eq] at hl
    exact ⟨by simp [legal, hl], by cases hd : drop h p <;> simp [step, hd, List.erase_append_left _ hl]⟩
  | dropMoved p mask =>
    simp only [legal, List.contains_eq_mem, Bool.and_eq_true, decide_eq_true_eq] at hl
    exact ⟨by simp [legal, hl.1, hl.2],
      by cases hd : dropMoved h p mask <;> simp [step, hd, List.erase_append_left _ hl.1]⟩
  | reuse p mask =>
    simp only [legal, List.contains_eq_mem, Bool.and_eq_true, decide_eq_true_eq] at hl
    exact ⟨by simp [legal, hl.1, hl.2],
      by cases hd : reuse h p mask <;> simp [step, hd, List.erase_append_left _ hl.1]⟩
  | reuseExcl p mask =>
    simp only [legal, List.contains_eq_mem, Bool.and_eq_true, decide_eq_true_eq] at hl
    exact ⟨by simp [legal, hl.1.1, hl.1.2, hl.2],
      by cases hd : reuseExcl h p mask <;> simp [step, hd, List.erase_append_left _ hl.1.1]⟩
  | allocAt p ss =>
    simp only [legal, Bool.and_eq_true] at hl ⊢
    have hp : p ∈ rs := by simpa using hl.1.1.1.2
    have he := List.erase_append_left rest hp
    refine ⟨⟨⟨⟨⟨?_, by simp [hp]⟩, hl.1.1.2⟩, hl.1.2⟩, hl.2⟩, ?_⟩
    · rw [he]; exact fields_append hl.1.1.1.1
    · cases hd : allocAt h p ss <;>
        simp [step, hd, he, without_append _ (fields_le hl.1.1.1.1)]
  | fill head path i v =>
    simp only [legal, Bool.and_eq_true] at hl ⊢
    have hv : v ∈ rs := List.count_pos_iff.mp (by
      have := fields_le hl.1.2 v
      simp only [targets, List.filterMap_cons, Slot.target, List.filterMap_nil, List.count_cons_self] at this
      omega)
    have he := List.erase_append_left rest hv
    refine ⟨⟨⟨⟨?_, hl.1.1.2⟩, fields_append hl.1.2⟩, hl.2⟩, ?_⟩
    · have := hl.1.1.1; simp only [List.contains_eq_mem, decide_eq_true_eq] at this ⊢
      rw [he]; exact List.mem_append_left _ this
    · simp only [step, he]
      cases hd : fill h (path.getLastD head) i v <;> simp
  | enter ds' => exact ⟨hl, rfl⟩
  | leave => exact absurd rfl nl

/-! ## The lanes stay apart -/

theorem owned_set {ls : List Lane} (hi : ls[i]? = some l) :
    ∃ rest, (∀ p ∈ rest, ∃ j b, j ≠ i ∧ ls[j]? = some b ∧ p ∈ b.roots) ∧
      (∀ q, (Fork.owned ls).count q = (l.roots ++ rest).count q) ∧
      ∀ l' q, (Fork.owned (ls.set i l')).count q = (l'.roots ++ rest).count q := by
  induction ls generalizing i with
  | nil => simp at hi
  | cons a ls ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
      refine ⟨Fork.owned ls, fun p hp => ?_, fun q => by simp [Fork.owned], fun l' q => by simp [Fork.owned]⟩
      obtain ⟨b, hb, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hb
      exact ⟨j + 1, b, by omega, by simpa using hj, hp⟩
    | succ i =>
      obtain ⟨rest, mem, c1, c2⟩ := ih (by simpa using hi)
      refine ⟨a.roots ++ rest, fun p hp => ?_, fun q => ?_, fun l' q => ?_⟩
      · rcases List.mem_append.mp hp with hp | hp
        · exact ⟨0, a, by omega, rfl, hp⟩
        · obtain ⟨j, b, hj, hb, hp⟩ := mem p hp
          exact ⟨j + 1, b, by omega, by simpa using hb, hp⟩
      · have := c1 q; simp only [Fork.owned, List.flatMap_cons, List.count_append] at *; omega
      · have := c2 l' q
        simp only [Fork.owned, List.set_cons_succ, List.flatMap_cons, List.count_append] at *; omega

theorem Good.congr {st : State} {ds : List (List Nat)} (g : Good st) (hc : ∀ q, st.roots.count q = rs.count q) :
    Good ⟨st.heap, rs, ds⟩ := ⟨g.valid.congr hc, g.written, g.acyclic⟩

theorem Part.congr (a : Part M I h) (same : ∀ q, M q ∨ I q → h'.cells q = h.cells q) : Part M I h' where
  lent q hq := ⟨(a.lent q hq).1, by simpa only [Immortal, same q (.inr hq)] using (a.lent q hq).2⟩
  deep p c hp hc := a.deep p c hp (same p (.inr hp) ▸ hc)
  closed p c hp hc := a.closed p c hp (same p (.inl hp) ▸ hc)

/-- What a lane's call may change: its own cells, a new one, and its slots of `out`. -/
structure Mine (f : Fork) (l l' : Lane) (h' : Heap) : Prop where
  next : f.heap.next ≤ h'.next
  cells : ∀ q, q ∉ l.own → q ≠ f.out → q ≠ f.heap.next → h'.cells q = f.heap.cells q
  fresh : ∀ c, h'.cells f.heap.next = some c → f.heap.next ∈ l'.own
  still : ∃ ss, h'.cells f.out = some ⟨.counted 1, ss⟩
  slots : ∀ k, k ∉ l.slots ∨ k ∈ l'.slots → (slotsOf h' f.out)[k]? = (slotsOf f.heap f.out)[k]?
  own : ∀ p ∈ l'.own, p ∈ l.own ∨ (p = f.heap.next ∧ p < h'.next)
  grows : ∀ p ∈ l.own, p ∈ l'.own
  open_ : l'.slots.Nodup ∧ ∀ k ∈ l'.slots, k ∈ l.slots

/-- `omega` for addresses, which it does not see to be numbers. -/
local macro "addr" : tactic => `(tactic| (simp only [Addr] at *; omega))

theorem Fork.Ok.out_old (k : f.Ok) : f.out < f.before.next := by
  obtain ⟨ss, hs⟩ := k.one; exact k.was.valid.fresh _ _ hs

theorem Fork.Ok.lent (k : f.Ok) (hq : Immortal f.before q) :
    q < f.before.next ∧ q ≠ f.out ∧ f.heap.cells q = f.before.cells q := by
  have lt := hq.old k.was.valid.toExact
  have ne : q ≠ f.out := by
    rintro rfl
    obtain ⟨ss, hs⟩ := k.one; obtain ⟨c, hc, hk⟩ := hq
    rw [hs] at hc; cases hc; exact hk rfl
  exact ⟨lt, ne, k.kept q lt ne⟩

/-- A lane that changes only what is its own keeps the fork in order. -/
theorem Fork.Ok.advance (k : f.Ok) (hi : f.lanes[i]? = some l) (m : Mine f l l' h')
    (good : Good ⟨h', f.base ++ Fork.owned (f.lanes.set i l'), []⟩)
    (part : Part (· ∈ l'.own) (Immortal f.before) h')
    (roots : ∀ p ∈ l'.roots, p ∈ l'.own ∨ Immortal f.before p) :
    Fork.Ok { f with heap := h', lanes := f.lanes.set i l' } := by
  have lt : i < f.lanes.length := (List.getElem?_eq_some_iff.mp hi).1
  have get : ∀ {j b}, (f.lanes.set i l')[j]? = some b → (j = i ∧ b = l') ∨ (j ≠ i ∧ f.lanes[j]? = some b) := by
    intro j b hb
    rw [List.getElem?_set] at hb
    split at hb
    · next e => subst e; simp at hb; exact .inl ⟨rfl, hb.symm⟩
    · next e => exact .inr ⟨fun h => e h.symm, hb⟩
  have okl := k.lane i l hi
  have old := k.out_old
  have ownEq : ∀ {j b p}, j ≠ i → f.lanes[j]? = some b → p ∈ b.own → h'.cells p = f.heap.cells p := by
    intro j b p hj hb hp
    have okb := (k.lane j b hb).own p hp
    exact m.cells p (fun hl => (k.apart j i b l hj hb hi).1 p hp hl) (by addr) (by addr)
  refine ⟨k.was, k.mem, k.one, m.still, good, Nat.le_trans k.next m.next, fun p hp ne => ?_, fun p c hp hc => ?_,
    fun j b hb => ?_, fun a b x y ne ha hb => ?_⟩
  · refine (m.cells p (fun hl => ?_) ne ?_).trans (k.kept p hp ne)
    · have := okl.own p hl; addr
    · have := k.next; intro e; subst e; exact absurd hp (by dsimp only; addr)
  · have self : l' ∈ f.lanes.set i l' := List.mem_of_getElem? (i := i) (by simp [lt])
    by_cases e : p = f.heap.next
    · subst e; exact ⟨l', self, m.fresh c hc⟩
    · by_cases hl : p ∈ l.own
      · exact ⟨l', self, m.grows p hl⟩
      · have hc' : f.heap.cells p = some c := by
          rw [← m.cells p hl (by dsimp only at hp; addr) e]; exact hc
        obtain ⟨b, hb, hpb⟩ := k.new p c hp hc'
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hb
        have ne : j ≠ i := by rintro rfl; rw [hi] at hj; cases hj; exact hl hpb
        exact ⟨b, List.mem_of_getElem? (i := j) (by rw [List.getElem?_set_ne (Ne.symm ne)]; exact hj), hpb⟩
  · rcases get hb with ⟨rfl, rfl⟩ | ⟨ne, hb⟩
    · refine ⟨fun p hp => ?_, part, roots, m.open_.1, fun n hn => ?_⟩
      · rcases m.own p hp with hp | ⟨rfl, hp⟩
        · have := okl.own p hp; have := m.next; dsimp only; addr
        · exact ⟨k.next, hp⟩
      · dsimp only
        rw [m.slots n (.inr hn)]; exact okl.holes n (m.open_.2 n hn)
    · have okb := k.lane j b hb
      refine ⟨fun p hp => ?_, okb.part.congr fun q hq => ?_, okb.roots, okb.nodup, fun n hn => ?_⟩
      · have := okb.own p hp; have := m.next; dsimp only; addr
      · rcases hq with hq | hq
        · exact ownEq ne hb hq
        · have ⟨h1, h2, _⟩ := k.lent hq
          have := k.next
          exact m.cells q (fun hl => by have := okl.own q hl; addr) h2 (by addr)
      · dsimp only
        rw [m.slots n (.inl fun hl => (k.apart j i b l ne hb hi).2 n hn hl)]; exact okb.holes n hn
  · rcases get ha with ⟨rfl, rfl⟩ | ⟨na, ha'⟩ <;> rcases get hb with ⟨rfl, rfl⟩ | ⟨nb, hb'⟩
    · exact absurd rfl ne
    · have ap := k.apart _ _ _ _ ne hi hb'
      refine ⟨fun p hp hy => ?_, fun n hn => ap.2 n (m.open_.2 n hn)⟩
      rcases m.own p hp with hp | ⟨rfl, _⟩
      · exact ap.1 p hp hy
      · have := (k.lane _ _ hb').own _ hy; addr
    · have ap := k.apart _ _ _ _ ne ha' hi
      refine ⟨fun p hx hp => ?_, fun n hn hl => ap.2 n hn (m.open_.2 n hl)⟩
      rcases m.own p hp with hp | ⟨rfl, _⟩
      · exact ap.1 p hx hp
      · have := (k.lane _ _ ha').own _ hx; addr
    · exact k.apart _ _ _ _ ne ha' hb'

theorem Lane.Ok.sees (_ : l.Ok f) : Sees (· ∈ l.own) (Immortal f.before) f.heap f.heap :=
  ⟨rfl, fun _ _ => rfl⟩

/-- **Lanes are safe.** Whatever the other lanes are doing, a legal call of a lane does not make the
    runtime stop, and it leaves every count exact, for all lanes and the parent. -/
theorem Fork.Ok.step (k : f.Ok) (hi : f.lanes[i]? = some l) {o : LaneOp}
    (hl : laneLegal f.depth f.heap l o = true) :
    ∃ h' l', laneStep f.out f.heap l o = some (h', l') ∧ Mine f l l' h' ∧
      Fork.Ok { f with heap := h', lanes := f.lanes.set i l' } := by
  have okl := k.lane i l hi
  have old := k.out_old
  have nxt := k.next
  obtain ⟨rest, mem, c1, c2⟩ := owned_set hi
  have outOwn : f.out ∉ l.own := fun ho => by have := okl.own _ ho; addr
  have whole : ∀ ds, Good ⟨f.heap, l.roots ++ (f.base ++ rest), ds⟩ := fun ds =>
    k.good.congr fun q => by have := c1 q; simp only [List.count_append] at *; addr
  have back : ∀ {h' l' ds}, Good ⟨h', l'.roots ++ (f.base ++ rest), ds⟩ →
      Good ⟨h', f.base ++ Fork.owned (f.lanes.set i l'), []⟩ := fun {h' l' ds} g =>
    g.congr fun q => by have := c2 l' q; simp only [List.count_append] at *; addr
  have restOwn : ∀ p ∈ f.base ++ rest, p ∉ l.own := by
    intro p hp ho
    have := okl.own p ho
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨c, hc⟩ := k.was.valid.live p hp
      have := k.was.valid.fresh p c hc; dsimp only at *; addr
    · obtain ⟨j, b, hj, hb, hp⟩ := mem p hp
      rcases (k.lane j b hb).roots p hp with hp | hp
      · exact (k.apart j i b l hj hb hi).1 p hp ho
      · have := (k.lent hp).1; addr
  /- Every call but a return is a call of `Machine.lean`. -/
  have call : ∀ {op : Op}, op ≠ .leave → legal (l.state f.heap) op = true →
      (∀ head path n v, op = .fill head path n v → path.getLastD head ∈ l.own) →
      ∃ h' l', (Runtime.step (l.state f.heap) op).map (fun st => (st.heap,
          { l with
            own := if (placed (l.state f.heap) op).isSome then f.heap.next :: l.own else l.own
            roots := st.roots
            dests := st.dests })) = some (h', l') ∧ Mine f l l' h' ∧
        Fork.Ok { f with heap := h', lanes := f.lanes.set i l' } := by
    intro op nl hl hf
    obtain ⟨hl', hs⟩ := step_rest (rest := f.base ++ rest) nl hl
    obtain ⟨st2, h2, g2, keeps⟩ := Runtime.step_ok (whole l.dests) op hl'
    rw [hs] at h2
    obtain ⟨st1, h1, rfl⟩ := Option.map_eq_some_iff.mp h2
    obtain ⟨p1, r1, w1, _⟩ := step_within nl okl.part okl.sees
      (fun hn => by have := (k.lent hn).1; dsimp only [Lane.state] at this; addr) okl.roots hf hl h1
    have pl : placed ⟨f.heap, l.roots ++ (f.base ++ rest), l.dests⟩ op = placed (l.state f.heap) op := by
      cases op <;> rfl
    rw [pl] at keeps
    have own' : ∀ q, q ∈ (if (placed (l.state f.heap) op).isSome then f.heap.next :: l.own else l.own) ↔
        (q = f.heap.next ∧ (placed (l.state f.heap) op).isSome) ∨ q ∈ l.own := by
      intro q; split <;> simp [*]
    have p1' : Part (· ∈ (if (placed (l.state f.heap) op).isSome then f.heap.next :: l.own else l.own))
        (Immortal f.before) st1.heap := by
      rw [show (· ∈ (if (placed (l.state f.heap) op).isSome then f.heap.next :: l.own else l.own)) = _ from
        funext fun q => propext (own' q)]
      exact p1
    have out1 : st1.heap.cells f.out = f.heap.cells f.out := w1 _ (by
      rintro (⟨e, _⟩ | e)
      · dsimp only [Lane.state] at e; addr
      · exact outOwn e)
    let l' : Lane := { l with
      own := if (placed (l.state f.heap) op).isSome then f.heap.next :: l.own else l.own
      roots := st1.roots
      dests := st1.dests }
    have mine : Mine f l l' st1.heap := by
      refine ⟨by rw [keeps.next]; exact Nat.le_add_right .., fun q hq _ hn => w1 q (by simp [hq, Lane.state, hn]),
        fun c hc => ?_, by rw [out1]; exact k.still, fun n _ => by simp only [slotsOf, out1], fun p hp => ?_,
        fun p hp => (own' p).mpr (.inr hp), okl.nodup, fun _ h => h⟩
      · refine (own' _).mpr (.inl ⟨rfl, ?_⟩)
        rcases keeps.cells _ c hc with ⟨d, hd, _⟩ | ⟨_, hn⟩
        · exact absurd (k.good.valid.fresh _ _ hd) (Nat.lt_irrefl _)
        · simp [hn]
      · refine ((own' p).mp hp).elim (fun ⟨e, hs⟩ => .inr ⟨e, ?_⟩) .inl
        rw [keeps.next, hs, e]; simp
    exact ⟨st1.heap, l', by simp only [Lane.state, h1]; rfl, mine,
      k.advance hi mine (back (ds := st1.dests) g2) p1' fun p hp => (r1 p hp).imp (own' p).mpr id⟩
  match o with
  | .put n v =>
    simp only [laneLegal, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hl
    obtain ⟨hn, hf⟩ := hl
    obtain ⟨ss, hs⟩ := k.still
    have hv : v ∈ l.roots := List.count_pos_iff.mp (by
      have := fields_le hf v
      simp only [targets, List.filterMap_cons, Slot.target, List.filterMap_nil, List.count_cons_self] at this
      addr)
    have he := List.erase_append_left (f.base ++ rest) hv
    have hole := okl.holes n hn
    have hsl : slotsOf f.heap f.out = ss := by simp [slotsOf, hs]
    rw [hsl] at hole
    /- For the whole program it is a fill of a cell the parent builds. -/
    have hl' : legal ⟨f.heap, l.roots ++ (f.base ++ rest), []⟩ (.fill f.out [] n v) = true := by
      have hk : kindOf f.heap f.out = .heap := by simp [kindOf, hs, Count.kind]
      have hf' : fields ⟨f.heap, l.roots ++ (f.base ++ rest), []⟩ .heap [.ref v] = true := fields_append hf
      simp only [legal, List.getLastD_nil, hk, hsl, hole, he, hangs, unique, hs, hf']
      simp [k.mem]
    obtain ⟨st2, h2, g2, keeps⟩ := Runtime.step_ok (whole []) (.fill f.out [] n v) hl'
    have hfill : fill f.heap f.out n v = some (f.heap.put f.out (some ⟨.counted 1, ss.set n (.ref v)⟩)) := by
      simp [fill, hs, hole]
    simp only [Runtime.step, List.getLastD_nil, hfill, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq] at h2
    subst h2
    have mine : Mine f l { l with roots := l.roots.erase v, slots := l.slots.erase n }
        (f.heap.put f.out (some ⟨.counted 1, ss.set n (.ref v)⟩)) := by
      refine ⟨Nat.le_refl _, fun q _ hq _ => put_other hq, fun c hc => ?_, ⟨_, put_same⟩, fun m hm => ?_,
        fun p hp => .inl hp, fun p hp => hp, okl.nodup.erase n, fun m hm => List.mem_of_mem_erase hm⟩
      · rw [put_other (by addr)] at hc
        exact absurd (k.good.valid.fresh _ _ hc) (Nat.lt_irrefl _)
      · have ne : n ≠ m := by
          rintro rfl
          rcases hm with hm | hm
          · exact hm hn
          · exact (okl.nodup.not_mem_erase) hm
        simp only [slotsOf, put_same, hs, Option.map_some, Option.getD_some]
        exact List.getElem?_set_ne ne
    refine ⟨_, _, by simp only [laneStep, hfill]; rfl, mine, k.advance hi mine
      (back (l' := { l with roots := l.roots.erase v, slots := l.slots.erase n }) (ds := []) (by rw [he] at g2; exact g2)) ?_
      fun p hp => okl.roots p (List.mem_of_mem_erase hp)⟩
    exact okl.part.congr fun q hq => put_other fun e => hq.elim (fun h => outOwn (e ▸ h)) fun h => (k.lent h).2.1 e
  | .op .leave =>
    simp only [laneLegal, legal, Lane.state, State.scope, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at hl
    have same : ∀ q, q ∉ l.own → (resetIn l.own.contains f.heap l.dests.length).cells q = f.heap.cells q := by
      intro q hq; simp [resetIn, hq]
    have good : Good ⟨resetIn l.own.contains f.heap l.dests.length, l.roots ++ (f.base ++ rest), []⟩ := by
      have w := whole []
      refine ⟨resetIn_ok w.valid _ (fun p hp => ?_) fun p c hc q hq ho hs => ?_,
        resetIn_shrinks.thins.written w.written, resetIn_shrinks.thins.acyclic w.acyclic⟩
      · rcases List.mem_append.mp hp with hp | hp
        · simp [hl.1.2 p hp]
        · simp [restOwn p hp]
      · /- Only a frame cell points to a frame cell, and no other lane's points to one of these. -/
        simp only [List.contains_eq_mem, decide_eq_true_eq] at ho ⊢
        have hq' := okl.own q ho
        by_cases lt : p < f.before.next
        · by_cases e : p = f.out
          · obtain ⟨ss, hs'⟩ := k.still
            obtain ⟨d, hd, hk⟩ := w.valid.points p c hc q hq
            subst e; rw [hs'] at hc; cases hc
            obtain ⟨kd, _⟩ := d
            dsimp only at hd; rw [hd] at hs
            cases kd <;> simp [inScope, Count.kind, Kind.mayPoint] at hs hk
          · rw [k.kept p lt e] at hc
            obtain ⟨d, hd, _⟩ := k.was.valid.points p c hc q hq
            have := k.was.valid.fresh q d hd; dsimp only at this; addr
        · obtain ⟨b, hb, hp⟩ := k.new p c (by addr) hc
          obtain ⟨j, hj⟩ := List.getElem?_of_mem hb
          by_cases e : j = i
          · subst e; rw [hi] at hj; cases hj; exact hp
          · rcases (k.lane j b hj).part.closed p c hp hc q hq with h | h
            · exact absurd ho ((k.apart j i b l e hj hi).1 q h)
            · have := (k.lent h).1; addr
    have mine : Mine f l { l with dests := l.dests.tail } (resetIn l.own.contains f.heap l.dests.length) := by
      refine ⟨Nat.le_refl _, fun q hq _ _ => same q hq, fun c hc => ?_, by rw [same _ outOwn]; exact k.still,
        fun m _ => by simp only [slotsOf, same _ outOwn], fun p hp => .inl hp, fun p hp => hp, okl.nodup,
        fun _ h => h⟩
      exact absurd (k.good.valid.fresh _ _ (resetIn_get hc).1) (Nat.lt_irrefl _)
    refine ⟨_, _, rfl, mine, k.advance hi mine (back (l' := { l with dests := l.dests.tail }) good) ?_ okl.roots⟩
    have a := okl.part
    have lentSame : ∀ q, Immortal f.before q → q ∉ l.own := fun q hq => (a.lent q hq).1
    exact ⟨fun q hq => ⟨lentSame q hq, by simpa only [Immortal, same q (lentSame q hq)] using (a.lent q hq).2⟩,
      fun p c hp hc => a.deep p c hp (resetIn_get hc).1, fun p c hp hc => a.closed p c hp (resetIn_get hc).1⟩
  | .op (.fill head path n v) =>
    simp only [laneLegal, Bool.and_eq_true] at hl
    exact call (by simp) hl.1 (by rintro _ _ _ _ ⟨⟩; simpa using hl.2)
  | .op (.alloc ss) => exact call (op := .alloc ss) (by simp) hl (by simp)
  | .op (.static ss) => exact call (op := .static ss) (by simp) hl (by simp)
  | .op (.frame ss) => exact call (op := .frame ss) (by simp) hl (by simp)
  | .op (.result d ss) => exact call (op := .result d ss) (by simp) hl (by simp)
  | .op (.dup p) => exact call (op := .dup p) (by simp) hl (by simp)
  | .op (.read p n) => exact call (op := .read p n) (by simp) hl (by simp)
  | .op (.drop p) => exact call (op := .drop p) (by simp) hl (by simp)
  | .op (.dropMoved p m) => exact call (op := .dropMoved p m) (by simp) hl (by simp)
  | .op (.reuse p m) => exact call (op := .reuse p m) (by simp) hl (by simp)
  | .op (.reuseExcl p m) => exact call (op := .reuseExcl p m) (by simp) hl (by simp)
  | .op (.allocAt p ss) => exact call (op := .allocAt p ss) (by simp) hl (by simp)
  | .op (.enter ds) => exact call (op := .enter ds) (by simp) hl (by simp)

/-- **Any interleaving.** Lanes that make legal calls only, in any order, keep the fork in order. -/
theorem Fork.exec_ok : ∀ (os : List (Nat × LaneOp)) {f : Fork}, f.Ok → f.exec os = some f' → f'.Ok
  | [], _, k, r => by cases r; exact k
  | (i, o) :: os, f, k, r => by
    simp only [Fork.exec, Fork.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at r
    obtain ⟨f1, ⟨l, hi, r1⟩, r2⟩ := r
    split at r1
    · next hl =>
      obtain ⟨h', l', hs, _, k'⟩ := k.step hi hl
      simp only [hs, Option.bind_some, Option.some.injEq] at r1
      subst r1
      exact Fork.exec_ok os k' r2
    · cases r1

/-- **No race.** The call of a lane does the same in any heap `g` that agrees on the lane's own cells,
    on the immortal cells it may point to, and on its open slots. The other cells may hold anything,
    half-written or missing, so the call neither writes nor reads what another lane writes. -/
theorem Fork.Ok.alone (k : f.Ok) (hi : f.lanes[i]? = some l) {o : LaneOp}
    (hl : laneLegal f.depth f.heap l o = true) (r : laneStep f.out f.heap l o = some (h', l'))
    (s : Sees (· ∈ l.own) (Immortal f.before) f.heap g) {ss : List Slot}
    (ho : g.cells f.out = some ⟨.counted 1, ss⟩) (hs : ∀ n ∈ l.slots, ss[n]? = some .hole) :
    ∃ g', laneStep f.out g l o = some (g', l') ∧ Sees (· ∈ l'.own) (Immortal f.before) h' g' := by
  have okl := k.lane i l hi
  have old := k.out_old
  have call : ∀ {op : Op}, op ≠ .leave → legal (l.state f.heap) op = true →
      (∀ head path n v, op = .fill head path n v → path.getLastD head ∈ l.own) →
      laneStep f.out f.heap l (.op op) = some (h', l') →
      ∃ g', laneStep f.out g l (.op op) = some (g', l') ∧ Sees (· ∈ l'.own) (Immortal f.before) h' g' := by
    intro op nl hl hf r
    have eq : ∀ h, laneStep f.out h l (.op op) = (Runtime.step (l.state h) op).map fun st => (st.heap,
        { l with
          own := if (placed (l.state h) op).isSome then h.next :: l.own else l.own
          roots := st.roots
          dests := st.dests }) := by intro h; cases op <;> first | rfl | exact absurd rfl nl
    rw [eq] at r ⊢
    obtain ⟨st, hst, e⟩ := Option.map_eq_some_iff.mp r
    cases e
    obtain ⟨_, _, _, g', hg, s'⟩ := step_within nl okl.part s
      (fun hn => by have := (k.lent hn).1; have := k.next; simp only [Lane.state] at *; addr) okl.roots hf hl hst
    have pl : placed (l.state g) op = placed (l.state f.heap) op := by cases op <;> rfl
    refine ⟨g', by
      rw [show l.state g = { l.state f.heap with heap := g } from rfl] at pl ⊢
      rw [hg, pl, s.next]; rfl, s'.next, fun q hq => s'.cells q (hq.imp (fun h => ?_) id)⟩
    split at h
    · next hp => exact (List.mem_cons.mp h).imp (⟨·, hp⟩) id
    · exact .inr h
  match o with
  | .put n v =>
    simp only [laneLegal, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hl
    simp only [laneStep, Option.map_eq_some_iff] at r ⊢
    obtain ⟨h1, hf, e⟩ := r
    cases e
    have hg : fill g f.out n v = some (g.put f.out (some ⟨.counted 1, ss.set n (.ref v)⟩)) := by
      simp [fill, ho, hs n hl.1]
    have hx : ∀ q, q ∈ l.own ∨ Immortal f.before q → q ≠ f.out := by
      rintro q (hq | hq) rfl
      · have := okl.own _ hq; addr
      · exact (k.lent hq).2.1 rfl
    refine ⟨_, ⟨_, hg, rfl⟩, ?_, fun q hq => ?_⟩ <;>
      (simp only [fill] at hf; split at hf <;> try cases hf
       split at hf <;> cases hf)
    · exact s.next
    · rw [put_other (hx q hq), put_other (hx q hq)]; exact s.cells q hq
  | .op .leave =>
    cases r
    refine ⟨_, rfl, s.next, fun q hq => ?_⟩
    simp only [resetIn, s.cells q hq]
  | .op (.fill head path n v) =>
    simp only [laneLegal, Bool.and_eq_true] at hl
    exact call (by simp) hl.1 (by rintro _ _ _ _ ⟨⟩; simpa using hl.2) r
  | .op (.alloc ss) => exact call (op := .alloc ss) (by simp) hl (by simp) r
  | .op (.static ss) => exact call (op := .static ss) (by simp) hl (by simp) r
  | .op (.frame ss) => exact call (op := .frame ss) (by simp) hl (by simp) r
  | .op (.result d ss) => exact call (op := .result d ss) (by simp) hl (by simp) r
  | .op (.dup p) => exact call (op := .dup p) (by simp) hl (by simp) r
  | .op (.read p n) => exact call (op := .read p n) (by simp) hl (by simp) r
  | .op (.drop p) => exact call (op := .drop p) (by simp) hl (by simp) r
  | .op (.dropMoved p m) => exact call (op := .dropMoved p m) (by simp) hl (by simp) r
  | .op (.reuse p m) => exact call (op := .reuse p m) (by simp) hl (by simp) r
  | .op (.reuseExcl p m) => exact call (op := .reuseExcl p m) (by simp) hl (by simp) r
  | .op (.allocAt p ss) => exact call (op := .allocAt p ss) (by simp) hl (by simp) r
  | .op (.enter ds) => exact call (op := .enter ds) (by simp) hl (by simp) r

/-! ## The fork and the join -/

/-- A reference to an immortal cell is no obligation. -/
theorem Valid.lend (v : Valid h rs) : ∀ {ts : List Addr}, (∀ p ∈ ts, Immortal h p) → Valid h (ts ++ rs)
  | [], _ => v
  | p :: ts, ht => by
    have v' := Valid.lend v (ts := ts) fun q hq => ht q (by simp [hq])
    obtain ⟨⟨c, ss⟩, hc, hk⟩ := ht p (by simp)
    obtain ⟨h1, hd, v1, _⟩ := dup_ok v' ⟨_, hc⟩
    have : h1 = h := by
      cases c with
      | counted n => exact absurd rfl hk
      | _ => simpa [dup, hc] using hd.symm
    exact this ▸ v1

/-- **The fork.** The parent holds `out` alone. A lane starts with nothing of its own, with references
    to immortal cells only, and with slots of `out` that are holes and that no other lane has. -/
theorem Fork.start_ok (good : Good ⟨f.before, f.base, []⟩) (here : f.heap = f.before) (mem : f.out ∈ f.base)
    (one : unique f.before f.out = true)
    (lane : ∀ (i : Nat) (l : Lane), f.lanes[i]? = some l → l.own = [] ∧ (∀ p ∈ l.roots, Immortal f.before p) ∧
      l.slots.Nodup ∧ ∀ n ∈ l.slots, (slotsOf f.before f.out)[n]? = some .hole)
    (apart : ∀ (i j : Nat) (a b : Lane), i ≠ j → f.lanes[i]? = some a → f.lanes[j]? = some b →
      ∀ n ∈ a.slots, n ∉ b.slots) : f.Ok := by
  have one' := unique_ok one
  refine ⟨good, mem, ⟨_, one'⟩, here ▸ ⟨_, one'⟩, ?_, by rw [here]; exact Nat.le_refl _, fun p _ _ => by rw [here],
    fun p c hp hc => ?_, fun i l hi => ?_, fun i j a b ne ha hb => ⟨?_, apart i j a b ne ha hb⟩⟩
  · have := good.valid.lend (ts := Fork.owned f.lanes) fun p hp => by
      obtain ⟨l, hl, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hl
      exact (lane i l hi).2.1 p hp
    rw [here]
    exact ⟨this.congr fun q => by simp only [List.count_append]; omega, good.written, good.acyclic⟩
  · rw [here] at hc
    exact absurd (good.valid.fresh p c hc) (Nat.not_lt.mpr hp)
  · obtain ⟨own, roots, nodup, holes⟩ := lane i l hi
    refine ⟨by simp [own], ⟨fun q hq => ⟨by simp [own], here ▸ hq⟩, fun p c hp hc q hq => ?_, by simp [own]⟩,
      fun p hp => .inr (roots p hp), nodup, by rw [here]; exact holes⟩
    rw [here] at hc
    exact hp.deep good.valid.toExact hc hq
  · simp [(lane i a ha).1]

/-- **The join.** The parent goes on as after any legal program: every count is exact, with the lanes'
    references its own. What the lanes borrowed is as it was, so it can now be dropped. -/
theorem Fork.join_good (k : f.Ok) : Good (f.join ds) ∧
    ∀ p, p < f.before.next → p ≠ f.out → f.heap.cells p = f.before.cells p :=
  ⟨⟨k.good.valid, k.good.written, k.good.acyclic⟩, k.kept⟩

/-- **A lane can stop anywhere.** It drops what it owns, and that is legal at every point, whatever the
    others do: the end of a lane that aborted, or that lost a `race`. -/
theorem Fork.stop_ok : ∀ (n : Nat) {f : Fork} {l : Lane}, f.Ok → f.lanes[i]? = some l → l.roots.length = n →
    ∃ f' l', f.exec (l.roots.map fun p => (i, .op (.drop p))) = some f' ∧ f'.Ok ∧ f'.lanes[i]? = some l' ∧
      l'.roots = []
  | 0, f, l, k, hi, hn => by
    have := List.length_eq_zero_iff.mp hn
    exact ⟨f, l, by simp [this, Fork.exec], k, hi, this⟩
  | n + 1, f, l, k, hi, hn => by
    obtain ⟨p, ps, hp⟩ : ∃ p ps, l.roots = p :: ps := List.exists_cons_of_length_eq_add_one hn
    have hl : laneLegal f.depth f.heap l (.op (.drop p)) = true := by simp [laneLegal, legal, Lane.state, hp]
    obtain ⟨h1, l1, hs, _, k1⟩ := k.step hi hl
    have hr : l1.roots = ps := by
      simp only [laneStep, Runtime.step, Lane.state, Option.bind_eq_bind, Option.pure_def,
        Option.map_eq_some_iff, Option.bind_eq_some_iff] at hs
      obtain ⟨_, ⟨_, _, e⟩, e'⟩ := hs
      cases e; cases e'; simp [hp]
    have lt : i < f.lanes.length := (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨f2, l2, r2, k2, hi2, e2⟩ := Fork.stop_ok n k1 (l := l1) (by simp [lt]) (by simp [hr, hp] at hn ⊢; exact hn)
    refine ⟨f2, l2, ?_, k2, hi2, e2⟩
    rw [hr] at r2
    simp [hp, Fork.exec, Fork.step, hi, hl, hs, r2]

/-! ## Functions of the runtime -/

/-- What a function of the runtime, such as the comparison of two strings, does to counts: it makes its
    result, if that is a new cell, and gives up what it `takes`. What it is lent it only loads from, which is
    no call. -/
def runtimeOps (fresh : Bool) (takes : List Addr) : List Op :=
  (if fresh then [.alloc [.word]] else []) ++ takes.map .drop

/-- **The caller can drop instead.** A function that takes its arguments over does to the heap what one that is lent
    them does, followed by the caller's drops. -/
theorem runtime_lend (st : State) (fresh : Bool) (takes : List Addr) :
    Runtime.exec st (runtimeOps fresh takes) =
      (Runtime.exec st (runtimeOps fresh [])).bind (Runtime.exec · (takes.map .drop)) := by
  cases fresh
  · simp [runtimeOps, Runtime.exec]
  · simp only [runtimeOps, ite_true, List.map_nil, List.append_nil, List.singleton_append, Runtime.exec]
    split
    · simp
    · rfl

/-- **A lane may call what is only lent its arguments**, whatever they are and whatever the other lanes do. -/
theorem Fork.runtime_ok (k : f.Ok) (hi : f.lanes[i]? = some l) (fresh : Bool) :
    ∃ f', f.exec ((runtimeOps fresh []).map fun o => (i, .op o)) = some f' ∧ f'.Ok := by
  cases fresh
  · exact ⟨f, by simp [runtimeOps, Fork.exec], k⟩
  · have hl : laneLegal f.depth f.heap l (.op (.alloc [.word])) = true := by
      simp [laneLegal, legal, fields, Lane.state, targets, Slot.target]
    obtain ⟨h1, l1, hs, _, k1⟩ := k.step hi hl
    exact ⟨_, by simp [runtimeOps, Fork.exec, Fork.step, hi, hl, hs], k1⟩

/-- **It may not call what takes one over** that the lane does not own, such as one that was there before the fork. -/
theorem Fork.runtime_no (hi : f.lanes[i]? = some l) (hp : p ∉ l.roots) (hn : p ≠ f.heap.next) (fresh : Bool)
    (ps : List Addr) : f.exec ((runtimeOps fresh (p :: ps)).map fun o => (i, .op o)) = none := by
  have no : ∀ {g : Fork} {a : Lane}, g.lanes[i]? = some a → p ∉ a.roots → ∀ os,
      g.exec ((i, .op (.drop p)) :: os) = none := fun hg ha os => by
    simp [Fork.exec, Fork.step, hg, laneLegal, legal, Lane.state, ha]
  cases fresh
  · exact no hi hp _
  · have lt : i < f.lanes.length := (List.getElem?_eq_some_iff.mp hi).1
    have hl : laneLegal f.depth f.heap l (.op (.alloc [.word])) = true := by
      simp [laneLegal, legal, fields, Lane.state, targets, Slot.target]
    simp only [runtimeOps, ite_true, List.map_cons, List.singleton_append, Fork.exec, Fork.step, hi]
    simp only [laneStep, Runtime.step, Lane.state, Option.bind_eq_bind, Option.bind_some, Option.map_some]
    exact no (List.getElem?_set_self lt) (show p ∉ f.heap.next :: l.roots by simp [hp, hn]) _

/-! ## Examples -/

namespace Examples

/-- The parent holds an array of two holes, cell 1; cell 0 is static. Lane 0 fills slot 0, lane 1 slot 1. -/
def two : Fork :=
  let h := alloc (alloc .empty .static []) (.counted 1) [.hole, .hole]
  ⟨h, [1], 0, 1, h, [⟨[], [0], [[]], [0]⟩, ⟨[], [], [[]], [1]⟩]⟩

/-- The live cells after a run of the lanes, and what each one owns; `none` where a call is refused. -/
def lanesOutcome (f : Fork) (os : List (Nat × LaneOp)) : Option (List (Addr × Cell) × List (List Addr)) :=
  (f.exec os).map fun f => ((List.range f.heap.next).filterMap fun p => (f.heap.cells p).map (p, ·),
    f.lanes.map Lane.roots)

/- Both lanes build their element at the same time, lane 0 with a temporary, lane 1 with a frame cell. -/
example : lanesOutcome two [(0, .op (.alloc [.word])), (1, .op (.enter [])), (1, .op (.frame [.word])),
    (0, .op (.alloc [.ref 0])), (1, .op (.alloc [.word])), (1, .put 1 5), (0, .op (.drop 2)),
    (1, .op (.drop 3)), (1, .op .leave), (0, .put 0 4)] = some
    ([(0, ⟨.static, []⟩), (1, ⟨.counted 1, [.ref 4, .ref 5]⟩), (4, ⟨.counted 1, [.ref 0]⟩),
      (5, ⟨.counted 1, [.word]⟩)], [[], []]) := by decide

/- A lane fills no slot of another lane, and gives away no cell of another lane. -/
example : lanesOutcome two [(0, .op (.alloc [])), (0, .put 1 2)] = none := by decide
example : lanesOutcome two [(0, .op (.alloc [])), (1, .put 1 2)] = none := by decide

/-- Why a lane borrows. `Node(t, t)`: the node, cell 1, is held once, and `t`, cell 0, twice. -/
def shared : List Op := [.alloc [.word], .dup 0, .alloc [.ref 0, .ref 0]]

/- Two lanes compare a string they share, cell 1 of the parent: right if they are lent it, not if they take it over. -/
def strings : Fork :=
  let h := alloc (alloc .empty (.counted 1) [.hole, .hole]) (.counted 1) [.word]
  ⟨h, [0, 1], 0, 0, h, [⟨[], [], [[]], [0]⟩, ⟨[], [], [[]], [1]⟩]⟩
example : (strings.exec (([0, 1] : List Nat).flatMap fun i => (runtimeOps true []).map fun o => (i, .op o))).isSome := by
  decide
example : (strings.exec ((runtimeOps false [1]).map fun o => (0, .op o))).isNone := by decide

/- One lane for each field, each consuming its field: both would own `t`. -/
example : (exec .empty (shared ++ [.dropMoved 1 3])).map State.roots = some [0, 0] := by decide

/- A plain count is read, changed and written back. Where both lanes read 2 before either writes, both
   write 1, and `t` stays with a count of 1 that nobody holds. In turn, they free it. -/
def countOf (h : Heap) (p : Addr) : Option Count := (h.cells p).map Cell.count
def dropped : Heap := ((exec .empty (shared ++ [.dropMoved 1 3])).map State.heap).getD .empty
example : countOf dropped 0 = some (.counted 2) := by decide
example : ((drop dropped 0).map (countOf · 0)) = some (some (.counted 1)) := by decide
example : (((drop dropped 0).bind (drop · 0)).map (countOf · 0)) = some none := by decide

end Examples

end Fixed.Memory.Runtime
