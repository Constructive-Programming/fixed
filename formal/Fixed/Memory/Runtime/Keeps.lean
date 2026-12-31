import Fixed.Memory.Runtime.Gifts

/- A lane keeps what it is lent: the model of a proposal (docs/plans/parallel-lanes.md, "Proposal: a lane keeps what
   it is lent"), which the compiler does not follow. The rule it has is Rule MM17.1.a of spec/memory_management.md, whose
   model is `Gifts.lean`.

   A lane may put a value that was there before the fork, or a part of one, into its result. That needs a
   reference, and so a change of a count that other lanes may change too. No lane reads that count: what a
   lane does depends on its own cells only (`Fork.Ok.alone`). So the reference can be made at any moment of
   the fork (`Fork.Ok.keep`), by the lane itself with an atomic addition, by the parent before the fork or
   by the parent at the join, and the heap at the end is the same (`Fork.run_join`). It can be given back
   at any moment as well (`release_gain`).

   The new cell that holds the reference is one that the lane does nothing more with than to hand it on. In
   the model such cells belong to a lane of their own, and are allocated with a hole for each reference that
   is moved into them; the parent fills the holes at the join (`Fork.keep_ok`). The code writes them at once.
   No other lane can tell (`Fork.Ok.unseen`). -/
namespace Fixed.Memory.Runtime

variable {f f' : Fork} {l l' : Lane} {h g h' : Heap} {p q v head : Addr} {rs : List Addr} {i n : Nat} {M I : Addr → Prop}

/-- The heap with one more reference to `v`: what `fx_dup` leaves, whoever calls it. -/
def gain (h : Heap) (v : Addr) : Heap := (dup h v).getD h

theorem gain_eq (val : Valid h rs) (hv : ∃ c, h.cells v = some c) :
    dup h v = some (gain h v) ∧ Valid (gain h v) (v :: rs) ∧ SameShape h (gain h v) := by
  obtain ⟨h1, hd, v1, s1⟩ := dup_ok val hv
  have e : gain h v = h1 := by simp [gain, hd]
  exact e ▸ ⟨hd, v1, s1⟩

theorem gain_other (ne : q ≠ v) : (gain h v).cells q = h.cells q := by
  simp only [gain, dup]
  split <;> simp [put_other ne]

@[simp] theorem gain_next : (gain h v).next = h.next := by simp only [gain, dup]; split <;> rfl

/-- A gain reads `v` alone. -/
theorem gain_same (e : g.cells v = h.cells v) : (gain g v).cells v = (gain h v).cells v := by
  have hp : ∀ {h : Heap} {c}, (h.put v c).cells v = c := put_same
  simp only [gain, dup, e]
  split <;> simp_all

theorem Good.gain {st : State} (good : Good st) (hv : ∃ c, st.heap.cells v = some c) :
    Good ⟨gain st.heap v, v :: st.roots, st.dests⟩ := by
  obtain ⟨_, v1, s1⟩ := gain_eq good.valid hv
  exact ⟨v1, good.written.shape s1, s1.shrinks.thins.acyclic good.acyclic⟩

theorem Immortal.shape (s : SameShape h g) (hq : Immortal h q) : Immortal g q := by
  obtain ⟨c, hc, hk⟩ := hq
  obtain ⟨c', hc', _, e⟩ := s.get hc
  exact ⟨c', hc', e ▸ hk⟩

theorem slots_gain (val : Valid h rs) (hv : ∃ c, h.cells v = some c) : slotsOf (gain h v) q = slotsOf h q := by
  have := (gain_eq val hv).2.2.cells q
  simp only [slotsOf]
  cases a : h.cells q <;> cases b : (gain h v).cells q <;> simp_all

/-- Somebody makes a reference to `v` while the lanes run, and the parent owns it. -/
def Fork.keep (f : Fork) (v : Addr) : Fork :=
  { f with before := gain f.before v, base := v :: f.base, heap := gain f.heap v }

/-- What a lane may keep: a counted value that was there before the fork, and is not the array the lanes fill. -/
structure Fork.Lent (f : Fork) (v : Addr) : Prop where
  ne : v ≠ f.out
  here : ∃ n ss, f.before.cells v = some ⟨.counted n, ss⟩

theorem Fork.Lent.live (t : f.Lent v) (k : f.Ok) :
    (∃ c, f.before.cells v = some c) ∧ v < f.before.next ∧ f.heap.cells v = f.before.cells v := by
  obtain ⟨n, ss, hc⟩ := t.here
  have lt := k.was.valid.fresh _ _ hc
  exact ⟨⟨_, hc⟩, lt, k.kept v lt t.ne⟩

/-- **A reference to a lent value can be made at any moment of the fork**, and the fork is in order as before. -/
theorem Fork.Ok.keep (k : f.Ok) (t : f.Lent v) : (f.keep v).Ok := by
  obtain ⟨hb, lt, same⟩ := t.live k
  have hh : ∃ c, f.heap.cells v = some c := same ▸ hb
  obtain ⟨_, _, sb⟩ := gain_eq k.was.valid hb
  obtain ⟨_, _, sh⟩ := gain_eq k.good.valid hh
  have imm : ∀ {q}, Immortal (gain f.before v) q → Immortal f.before q := .shape sb.symm
  refine ⟨k.was.gain hb, List.mem_cons_of_mem _ k.mem, ?_, ?_, k.good.gain hh, ?_, fun p hp ne => ?_, fun p c hp hc => ?_,
    fun i l hi => ?_, k.apart⟩
  · simpa only [Fork.keep, gain_other t.ne.symm] using k.one
  · simpa only [Fork.keep, gain_other t.ne.symm] using k.still
  · simpa only [Fork.keep, sb.next, sh.next] using k.next
  · simp only [Fork.keep, sb.next] at *
    by_cases e : p = v
    · subst e; exact gain_same same
    · rw [gain_other e, gain_other e]; exact k.kept p hp ne
  · simp only [Fork.keep, sb.next] at *
    rw [gain_other (by rintro rfl; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le lt hp))] at hc
    exact k.new p c hp hc
  · have okl := k.lane i l hi
    refine ⟨by simpa only [Fork.keep, sb.next, sh.next] using okl.own, ⟨fun q hq => ?_, fun p c hp hc q hq => ?_,
      fun p c hp hc q hq => ?_⟩, fun p hp => (okl.roots p hp).imp id (.shape sb), okl.nodup, ?_⟩
    · exact (okl.part.lent q (imm hq)).imp id (.shape sh)
    · obtain ⟨c', hc', e, _⟩ := sh.symm.get hc
      exact .shape sb (okl.part.deep p c' (imm hp) hc' q (e ▸ hq))
    · obtain ⟨c', hc', e, _⟩ := sh.symm.get hc
      exact (okl.part.closed p c' hp hc' q (e ▸ hq)).imp id (.shape sb)
    · simpa only [Fork.keep, slots_gain k.good.valid hh] using okl.holes

/-! ## The moment does not matter -/

/-- Heaps that differ in the counts of cells outside a part only are the same to `legal`. -/
theorem legal_same {st : State} {op : Op} (a : Part M I st.heap) (s : Sees M I st.heap g) (sh : SameShape st.heap g)
    (hr : ∀ p ∈ st.roots, M p ∨ I p) : legal { st with heap := g } op = legal st op := by
  obtain ⟨h, rs, ds⟩ := st
  dsimp only at a s sh hr
  have slots : ∀ p, slotsOf g p = slotsOf h p := fun p => by
    have := sh.cells p
    simp only [slotsOf]
    cases x : h.cells p <;> cases y : g.cells p <;> simp_all
  have kinds : ∀ p, (g.cells p).map (·.count.kind) = (h.cells p).map (·.count.kind) := fun p => by
    have := sh.cells p
    cases x : h.cells p <;> cases y : g.cells p <;> simp_all
  have kind : ∀ p, kindOf g p = kindOf h p := fun p => by simp only [kindOf, kinds]
  have frame : onFrame g = onFrame h := funext fun p => by simp only [onFrame, kind]
  have field : ∀ {rs k ss}, fields ⟨g, rs, ds⟩ k ss = fields ⟨h, rs, ds⟩ k ss := fun {rs k ss} => by
    have : ∀ q, ((g.cells q).any fun d => decide (k.mayPoint d.count.kind)) =
        (h.cells q).any fun d => decide (k.mayPoint d.count.kind) := fun q => by
      have := kinds q
      cases x : h.cells q <;> cases y : g.cells q <;> simp_all
    simp only [fields, this]
  have one : ∀ {p}, M p ∨ I p → unique g p = unique h p := fun hp => by simp only [unique, s.cells _ hp]
  have hang : ∀ path {p}, M p ∨ I p → hangs (unique g) g p path = hangs (unique h) h p path := by
    intro path
    induction path with
    | nil => exact fun hp => one hp
    | cons q path ih =>
      intro p hp
      simp only [hangs, slots, one hp]
      by_cases hq : q ∈ targets (slotsOf h p)
      · have : M q ∨ I q := by
          cases hc : h.cells p with
          | none => simp [slotsOf, hc, targets] at hq
          | some c => exact a.targets hp hc q (by simpa [slotsOf, hc] using hq)
        rw [ih this]
      · simp [hq]
  have hangF : ∀ path p, hangs (onFrame g) g p path = hangs (onFrame h) h p path := by
    intro path
    induction path with
    | nil => intro p; simp only [hangs, frame]
    | cons q path ih => intro p; rw [hangs, hangs, ih, slots, frame]
  have reach : ∀ n p v, reaches g p n v = reaches h p n v := by
    intro n p
    induction n with
    | zero => intro v; rfl
    | succ n ih => intro v; simp only [reaches, slots, funext ih]
  have scope : ∀ n p, inScope n (g.cells p) = inScope n (h.cells p) := fun n p => by
    have := kinds p
    cases x : h.cells p with
    | none => cases y : g.cells p <;> simp_all
    | some c =>
      cases y : g.cells p with
      | none => simp_all
      | some d =>
        obtain ⟨cc, cs⟩ := c; obtain ⟨dc, ds⟩ := d
        cases cc <;> cases dc <;> simp_all [inScope, Count.kind]
  have mine : ∀ {p}, rs.contains p = true → M p ∨ I p := fun hp => hr _ (by simpa using hp)
  cases op with
  | reuseExcl p mask =>
    simp only [legal, movable, slots]
    cases hp : rs.contains p
    · simp
    · rw [one (mine hp)]
  | allocAt p ss =>
    simp only [legal, slots, field]
    cases hp : rs.contains p
    · simp
    · rw [one (mine hp)]
  | fill head path n v =>
    simp only [legal, slots, field, kind, hangF, reach, sh.next]
    cases hp : (rs.erase v).contains head
    · simp
    · rw [hang path (hr _ (List.mem_of_mem_erase (by simpa using hp)))]
  | leave => simp only [legal, State.scope, scope]; rfl
  | _ => simp only [legal, movable, slots, field, State.scope]

theorem Fork.Ok.keep_sees (k : f.Ok) (t : f.Lent v) (hi : f.lanes[i]? = some l) :
    Sees (· ∈ l.own) (Immortal f.before) f.heap (gain f.heap v) := by
  obtain ⟨hb, lt, same⟩ := t.live k
  refine ⟨(gain_eq k.good.valid (same ▸ hb)).2.2.next, fun q hq => gain_other ?_⟩
  rintro rfl
  rcases hq with hq | ⟨c, hc, hk⟩
  · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le lt ((k.lane i l hi).own _ hq).1)
  · obtain ⟨n, ss, hc'⟩ := t.here
    rw [hc'] at hc; cases hc; exact hk rfl

/-- A lane may do with the reference made what it might do without it. -/
theorem Fork.Ok.keep_legal (k : f.Ok) (t : f.Lent v) (hi : f.lanes[i]? = some l) (o : LaneOp) :
    laneLegal f.depth (gain f.heap v) l o = laneLegal f.depth f.heap l o := by
  obtain ⟨hb, lt, same⟩ := t.live k
  obtain ⟨_, _, sh⟩ := gain_eq k.good.valid (same ▸ hb)
  have okl := k.lane i l hi
  have sees := k.keep_sees t hi
  have eq : ∀ op, legal (l.state (gain f.heap v)) op = legal (l.state f.heap) op := fun op =>
    legal_same (st := l.state f.heap) okl.part sees sh okl.roots
  cases o with
  | put n w => have := eq (.alloc [.ref w]); simp only [legal] at this; simp only [laneLegal, this]
  | op o => cases o <;> simp only [laneLegal, eq]

theorem Fork.Ok.keep_heap (k : f.Ok) (t : f.Lent v) (hi : f.lanes[i]? = some l) {o : LaneOp}
    (hl : laneLegal f.depth f.heap l o = true) (r : laneStep f.out f.heap l o = some (h', l')) :
    laneStep f.out (gain f.heap v) l o = some (gain h' v, l') := by
  obtain ⟨hb, lt, same⟩ := t.live k
  have ho : (gain f.heap v).cells f.out = f.heap.cells f.out := gain_other t.ne.symm
  obtain ⟨ss, hs⟩ := k.still
  have okl := k.lane i l hi
  obtain ⟨g, rg, s⟩ := k.alone hi hl r (k.keep_sees t hi) (ss := ss) (ho.trans hs) fun n hn => by
    simpa [slotsOf, hs] using okl.holes n hn
  obtain ⟨_, _, r1, m1, _⟩ := k.step hi hl
  rw [r] at r1; cases r1
  obtain ⟨_, _, r2, m2, _⟩ := (k.keep t).step hi (by rw [← k.keep_legal t hi o] at hl; exact hl)
  rw [show laneStep (f.keep v).out (f.keep v).heap l o = some (g, l') from rg] at r2; cases r2
  have own : v ∉ l.own := fun ho => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le lt (okl.own _ ho).1)
  have old : v ≠ f.heap.next := fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (e ▸ lt) k.next)
  have nx : (gain f.heap v).next = f.heap.next := gain_next
  have atOut : g.cells f.out = h'.cells f.out := by
    obtain ⟨s1, e1⟩ := m1.still
    obtain ⟨s2, e2⟩ := m2.still
    cases o with
    | put n w =>
      simp only [laneStep, fill, hs, ho] at r rg
      split at r <;> simp_all
      rw [← e1, ← rg.1, ← r, put_same, put_same]
    | op o =>
      have sl : l'.slots = l.slots := by
        cases o <;> simp only [laneStep, Option.map_eq_some_iff] at r <;>
          first | (obtain ⟨_, _, e⟩ := r; cases e; rfl) | (cases r; rfl)
      have : s2 = s1 := List.ext_getElem? fun n => by
        have all : n ∉ l.slots ∨ n ∈ l'.slots := by rw [sl]; exact (Decidable.em _).symm
        have x1 := m1.slots n all
        have x2 := m2.slots n all
        have x3 := slots_gain (q := f.out) k.good.valid (same ▸ hb)
        simp only [Fork.keep] at x2 e2
        rw [x3, ← x1] at x2
        simpa only [slotsOf, e1, e2, Option.map_some, Option.getD_some] using x2
      simp only [Fork.keep] at e2
      rw [e1, e2, this]
  have cells : ∀ q, g.cells q = (gain h' v).cells q := fun q => by
    by_cases ev : q = v
    · subst ev
      rw [m2.cells q own t.ne (by simpa only [Fork.keep, nx] using old)]
      exact gain_same (m1.cells q own t.ne old).symm
    · rw [gain_other ev]
      by_cases hm : q ∈ l'.own ∨ Immortal f.before q
      · exact s.cells q hm
      · by_cases eo : q = f.out
        · exact eo ▸ atOut
        · have no : q ∉ l.own := fun h => hm (.inl (m1.grows q h))
          by_cases en : q = f.heap.next
          · have n1 : h'.cells q = none := by
              cases hc : h'.cells q with
              | none => rfl
              | some c => exact absurd (.inl (en ▸ m1.fresh c (en ▸ hc))) hm
            have n2 : g.cells q = none := by
              cases hc : g.cells q with
              | none => rfl
              | some c =>
                have e' : (f.keep v).heap.next = q := nx.trans en.symm
                exact absurd (.inl (e' ▸ m2.fresh c (e' ▸ hc))) hm
            rw [n1, n2]
          · rw [m1.cells q no eo en, m2.cells q no eo (by simpa only [Fork.keep, nx] using en)]
            exact gain_other ev
  have : g = gain h' v := by
    have hn : g.next = (gain h' v).next := s.next.trans gain_next.symm
    cases g; cases hh : gain h' v
    simp only [hh] at hn cells
    exact congr (congrArg _ hn) (funext cells)
  rw [rg, this]

/-- **Before, during or after: it is the same.** A call of a lane and the making of a reference to a lent value can
    change places: what is left is the same heap, count for count. So the lane that keeps the value can make the
    reference when it needs it, or the parent for all lanes before the fork, or at the join. -/
theorem Fork.Ok.keep_step (k : f.Ok) (t : f.Lent v) (i : Nat) (o : LaneOp) :
    (f.keep v).step i o = (f.step i o).map (·.keep v) := by
  simp only [Fork.step, Fork.keep]
  cases hi : f.lanes[i]? with
  | none => rfl
  | some l =>
    simp only [Option.bind_eq_bind, Option.bind_some, k.keep_legal t hi o]
    split
    · next hl =>
      obtain ⟨h', l', r, _⟩ := k.step hi hl
      rw [k.keep_heap t hi hl r, r]; rfl
    · rfl

theorem Fork.Lent.keep {w : Addr} (t : f.Lent v) : (f.keep w).Lent v := by
  obtain ⟨n, ss, hc⟩ := t.here
  refine ⟨t.ne, ?_⟩
  by_cases e : v = w
  · subst e
    cases n <;> simp [Fork.keep, gain, dup, hc, put_same]
  · exact ⟨n, ss, by rw [Fork.keep, gain_other e, hc]⟩

theorem Fork.Lent.step (t : f.Lent v) {o : LaneOp} (r : f.step i o = some f') : f'.Lent v := by
  simp only [Fork.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at r
  obtain ⟨l, _, r⟩ := r
  split at r
  · obtain ⟨⟨h', l'⟩, _, e⟩ := Option.bind_eq_some_iff.mp r
    cases e; exact ⟨t.ne, t.here⟩
  · cases r

/-- What happens while the lanes run: calls of a lane, and references that somebody makes to a lent value. -/
def Fork.run (f : Fork) : List ((Nat × LaneOp) ⊕ Addr) → Option Fork
  | [] => some f
  | .inl (i, o) :: es => (f.step i o).bind (Fork.run · es)
  | .inr v :: es => (f.keep v).run es

def callsOf (es : List ((Nat × LaneOp) ⊕ Addr)) : List (Nat × LaneOp) := es.filterMap Sum.getLeft?
def keptOf (es : List ((Nat × LaneOp) ⊕ Addr)) : List Addr := es.filterMap Sum.getRight?

theorem Fork.Ok.keep_exec : ∀ (os : List (Nat × LaneOp)) {f : Fork}, f.Ok → f.Lent v →
    (f.keep v).exec os = (f.exec os).map (·.keep v)
  | [], _, _, _ => rfl
  | (i, o) :: os, f, k, t => by
    simp only [Fork.exec, k.keep_step t]
    cases r : f.step i o with
    | none => rfl
    | some f1 =>
      have k1 : f1.Ok := Fork.exec_ok [(i, o)] k (by simp [Fork.exec, r])
      exact Fork.Ok.keep_exec os k1 (t.step r)

/-- **Any order at all.** Whenever the references to lent values are made, and by whom, the run ends as if the lanes
    had made none and the parent all of them at the join. -/
theorem Fork.run_join : ∀ (es : List ((Nat × LaneOp) ⊕ Addr)) {f : Fork}, f.Ok → (∀ v ∈ keptOf es, f.Lent v) →
    f.run es = (f.exec (callsOf es)).map fun f' => (keptOf es).foldl Fork.keep f'
  | [], _, _, _ => rfl
  | .inl (i, o) :: es, f, k, t => by
    simp only [Fork.run, callsOf, keptOf, List.filterMap_cons, Sum.getLeft?, Sum.getRight?, Fork.exec]
    cases r : f.step i o with
    | none => rfl
    | some f1 =>
      have k1 : f1.Ok := Fork.exec_ok [(i, o)] k (by simp [Fork.exec, r])
      exact Fork.run_join es k1 fun v hv => (t v hv).step r
  | .inr v :: es, f, k, t => by
    have tv := t v (by simp [keptOf])
    have := Fork.run_join es (k.keep tv) fun w hw => (t w (List.mem_cons_of_mem _ hw)).keep
    simp only [Fork.run, this, callsOf, keptOf, List.filterMap_cons, Sum.getLeft?, Sum.getRight?, List.foldl_cons,
      k.keep_exec _ tv, Option.map_map]
    rfl

/-- **A lane may give back what it kept**, at any moment too: the lender still has a reference, so the count does not
    reach zero, and the heap is as if nothing had been kept. -/
theorem release_gain (val : Valid h rs) (hv : ∃ n ss, h.cells v = some ⟨.counted n, ss⟩) :
    release (gain h v) v = some (h, false) := by
  obtain ⟨n, ss, hc⟩ := hv
  cases n with
  | zero => exact absurd hc (val.positive v ss)
  | succ n =>
    have e : gain h v = h.put v (some ⟨.counted (n + 2), ss⟩) := by simp [gain, dup, hc]
    rw [e]
    simp only [release, put_same, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, by simp⟩
    cases h
    simp only [Heap.put, Heap.mk.injEq, true_and]
    funext q
    by_cases e : q = v
    · subst e; simpa using hc.symm
    · simp [e]

namespace Keeps.Examples

/-- What the parent has after the events `es` and the fills `ops`: every count, and what it owns. -/
def after (st : State) (lanes : Nat) (es : List ((Nat × LaneOp) ⊕ Addr)) (ops : List Op) :
    Option (List (Option Count) × List Addr) := do
  let f ← Fork.run ⟨st.heap, st.roots, 0, 0, st.heap, (List.range lanes).map fun i => ⟨[], [], [[]], [i]⟩⟩ es
  (exec (f.join []) ops).map fun st => ((List.range st.heap.next).map fun p => (st.heap.cells p).map Cell.count, st.roots)

/- `par (List.Cons(1, xs), List.Cons(2, xs))`, with `xs` as cell 1: each lane makes its reference where it needs it, and
   the join leaves `xs` with the count 3 that a sequential program gives it. -/
def xs : State := ⟨alloc (alloc .empty (.counted 1) [.hole, .hole]) (.counted 1) [.word], [0, 1], []⟩
def conses : List ((Nat × LaneOp) ⊕ Addr) :=
  [.inl (1, .op (.alloc [.word, .hole])), .inr 1, .inr 1, .inl (0, .op (.alloc [.word, .hole])), .inl (0, .put 0 3), .inl (1, .put 1 2)]
example : after xs 2 conses [.fill 0 [2] 1 1, .fill 0 [3] 1 1] =
    some ([some (.counted 1), some (.counted 3), some (.counted 1), some (.counted 1)], [0, 1]) := by decide

/- `ps.parMap((p) -> if p.old: Row(p.name) else: Row(""))` over two people that share a name, cell 1: a part of a lent
   value, kept by one lane and not by the other. -/
def people : State := ⟨alloc (alloc (alloc (alloc .empty (.counted 1) [.hole, .hole]) (.counted 2) [.word])
  (.counted 1) [.ref 1]) (.counted 1) [.ref 1], [0, 2, 3], []⟩
def rows : List ((Nat × LaneOp) ⊕ Addr) :=
  [.inl (0, .op (.alloc [.word])), .inr 1, .inl (1, .op (.alloc [.hole])), .inl (0, .put 0 4), .inl (1, .put 1 5)]
example : after people 2 rows [.fill 0 [5] 0 1] = some ([some (.counted 1), some (.counted 3), some (.counted 1),
    some (.counted 1), some (.counted 1), some (.counted 1)], [0, 2, 3]) := by decide

end Keeps.Examples

end Fixed.Memory.Runtime
