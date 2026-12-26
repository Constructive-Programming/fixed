import Fixed.Memory.Runtime.Holes

/- Programs over the runtime heap: the calls emitted code makes, in any order that respects
   ownership. `legal` is what the compiler owes at each call, `step` what the runtime does. A legal
   program never makes the runtime touch a freed cell, keeps every count exact, ties no cycle and
   leaks nothing. Every hole has its marker here (`Holes.lean` covers the marker left out).

   That `Rc.scala` emits only legal programs is not proved; the runtime's checked builds
   (`FX_CHECK_FREE`, `FX_CHECK_EXCL`, `FX_CHECK_FRAME`) test it. -/
namespace Fixed.Memory.Runtime

/-- The heap, the references the program owns, and the open activations, innermost first: for each,
    the scopes its results go to (its destinations, Rule MM7.1). A result that goes to the heap needs
    none. -/
structure State where
  heap : Heap
  roots : List Addr
  dests : List (List Nat)

/-- The scope of the innermost activation; 0 is the program's own, which nothing resets. -/
def State.scope (st : State) : Nat := st.dests.length

inductive Op where
  /-- A constructor, a static cell, or a frame cell of the innermost activation. -/
  | alloc (ss : List Slot) | static (ss : List Slot) | frame (ss : List Slot)
  /-- A frame cell of scope `d`, a destination of the innermost activation. -/
  | result (d : Nat) (ss : List Slot)
  /-- `fx_dup` of an owned reference, and of a field read out of an owned cell. -/
  | dup (p : Addr) | read (p : Addr) (i : Nat)
  | drop (p : Addr)
  | dropMoved (p : Addr) (mask : Nat) | reuse (p : Addr) (mask : Nat) | reuseExcl (p : Addr) (mask : Nat)
  | allocAt (p : Addr) (ss : List Slot)
  /-- Fill slot `i` of the last cell of `path`, which the builder holds from its first: heap cells,
      or frame cells. -/
  | fill (head : Addr) (path : List Addr) (i : Nat) (v : Addr)
  /-- A call, given the scopes its results go to; and its return, or its jump to its own start. -/
  | enter (ds : List Nat) | leave
  deriving DecidableEq, Repr

def without (rs ts : List Addr) : List Addr := ts.foldl List.erase rs

def slotsOf (h : Heap) (p : Addr) : List Slot := ((h.cells p).map Cell.slots).getD []

/-- The fields are written, owned, and of a class the new cell may hold. -/
def fields (st : State) (k : Kind) (ss : List Slot) : Bool :=
  !ss.contains .junk && (targets ss).all fun q =>
    decide ((targets ss).count q ≤ st.roots.count q) &&
      (st.heap.cells q).any fun d => decide (k.mayPoint d.count.kind)

def unique (h : Heap) (p : Addr) : Bool := (h.cells p).any fun c => c.count == .counted 1

def kindOf (h : Heap) (p : Addr) : Kind := ((h.cells p).map (·.count.kind)).getD .static

def onFrame (h : Heap) (p : Addr) : Bool :=
  match kindOf h p with
  | .frame _ => true
  | _ => false

/-- The cells of `path` hang from `p`, each a field of the one before it and all of them `own`. -/
def hangs (own : Addr → Bool) (h : Heap) : Addr → List Addr → Bool
  | p, [] => own p
  | p, q :: path => own p && (targets (slotsOf h p)).contains q && hangs own h q path

/-- Whether `v` reaches `p` in fewer than `fuel` steps; true where the fuel does not tell. -/
def reaches (h : Heap) (p : Addr) : Nat → Addr → Bool
  | 0, _ => true
  | fuel + 1, v => v == p || (targets (slotsOf h v)).any (reaches h p fuel)

def movable (h : Heap) (p : Addr) (mask : Nat) : Bool :=
  (split mask (slotsOf h p)).1.all fun s => s.target.isSome

/-- What a fill owes, whatever the class of the cell: the slot is a hole, and the value is owned and
    of a class the cell may point to (Rule MM4.1), so in a frame cell a static cell or a cell of the
    same frame or an outer one, and a reset still owes no drop. The value was built without the cell:
    in the heap the counts say so, each cell on the way to it being held once; a frame cell has no
    count, so there it is asked for. -/
def legal (st : State) : Op → Bool
  | .alloc ss => fields st .heap ss
  | .static ss => fields st .static ss
  | .frame ss => fields st (.frame st.scope) ss
  | .result d ss => (st.dests.headD []).contains d && fields st (.frame d) ss
  | .dup p | .drop p => st.roots.contains p
  | .read p i => st.roots.contains p && (((slotsOf st.heap p)[i]?).bind Slot.target).isSome
  | .dropMoved p mask | .reuse p mask => st.roots.contains p && movable st.heap p mask
  | .reuseExcl p mask => st.roots.contains p && movable st.heap p mask && unique st.heap p
  | .allocAt p ss =>
    fields ⟨st.heap, st.roots.erase p, st.dests⟩ .heap ss && st.roots.contains p && unique st.heap p &&
      slotsOf st.heap p == emptied (slotsOf st.heap p) && (slotsOf st.heap p).length == ss.length
  | .fill head path i v =>
    let p := path.getLastD head
    (st.roots.erase v).contains head && (slotsOf st.heap p)[i]? == some .hole &&
      fields st (kindOf st.heap p) [.ref v] &&
      (hangs (unique st.heap) st.heap head path ||
        (hangs (onFrame st.heap) st.heap head path && !reaches st.heap p (st.heap.next + 1) v))
  | .enter ds => ds.all fun d => d == st.scope || (st.dests.headD []).contains d
  | .leave => decide (0 < st.scope) && st.roots.all fun p => !inScope st.scope (st.heap.cells p)

def step (st : State) : Op → Option State
  | .alloc ss => some { st with
      heap := alloc st.heap (.counted 1) ss, roots := st.heap.next :: without st.roots (targets ss) }
  | .static ss => some { st with
      heap := alloc st.heap .static ss, roots := st.heap.next :: without st.roots (targets ss) }
  | .frame ss => some { st with
      heap := alloc st.heap (.frame st.scope) ss, roots := st.heap.next :: without st.roots (targets ss) }
  | .result d ss => some { st with
      heap := alloc st.heap (.frame d) ss, roots := st.heap.next :: without st.roots (targets ss) }
  | .dup p => return { st with heap := ← dup st.heap p, roots := p :: st.roots }
  | .read p i => do
    let q ← ((slotsOf st.heap p)[i]?).bind Slot.target
    return { st with heap := ← dup st.heap q, roots := q :: st.roots }
  | .drop p => return { st with heap := ← drop st.heap p, roots := st.roots.erase p }
  | .dropMoved p mask => return { st with
      heap := ← dropMoved st.heap p mask
      roots := targets (split mask (slotsOf st.heap p)).1 ++ st.roots.erase p }
  | .reuse p mask => do
    let (h, token) ← reuse st.heap p mask
    return { st with
      heap := h
      roots := token.toList ++ (targets (split mask (slotsOf st.heap p)).1 ++ st.roots.erase p) }
  | .reuseExcl p mask => return { st with
      heap := ← reuseExcl st.heap p mask
      roots := p :: (targets (split mask (slotsOf st.heap p)).1 ++ st.roots.erase p) }
  | .allocAt p ss => return { st with
      heap := ← allocAt st.heap p ss, roots := p :: without (st.roots.erase p) (targets ss) }
  | .fill head path i v => return { st with
      heap := ← fill st.heap (path.getLastD head) i v, roots := st.roots.erase v }
  | .enter ds => some { st with dests := ds :: st.dests }
  | .leave => some { st with heap := reset st.heap st.scope, dests := st.dests.tail }

/-- The class of the cell a call allocates. -/
def placed (st : State) : Op → Option Kind
  | .alloc _ => some .heap
  | .static _ => some .static
  | .frame _ => some (.frame st.scope)
  | .result d _ => some (.frame d)
  | _ => none

/-- What a call does to the cells there were: some are gone, the others keep their class, and at most
    one is new, of class `new`. -/
structure Keeps (new : Option Kind) (h h' : Heap) : Prop where
  next : h'.next = h.next + if new.isSome then 1 else 0
  cells : ∀ p c', h'.cells p = some c' → (∃ c, h.cells p = some c ∧ c'.count.kind = c.count.kind) ∨
    (p = h.next ∧ new = some c'.count.kind)

structure Good (st : State) : Prop where
  valid : Valid st.heap st.roots
  written : JunkHeld st.heap []
  acyclic : Acyclic st.heap

def State.empty : State := ⟨.empty, [], []⟩

theorem empty_good : Good .empty :=
  ⟨empty_valid, fun p c hp => by simp [State.empty, Heap.empty] at hp, empty_acyclic⟩

variable {st st' : State} {mask : Nat} {h : Heap} {rs ts : List Addr} {p q : Addr} {ss : List Slot} {k : Kind}

theorem count_without : (without rs ts).count q = rs.count q - ts.count q := by
  induction ts generalizing rs with
  | nil => simp [without]
  | cons t ts ih =>
    have := ih (rs := rs.erase t)
    simp only [without, List.foldl_cons] at *
    rw [this, List.count_erase, List.count_cons]; omega

theorem fields_ok (hl : fields st k ss = true) :
    .junk ∉ ss ∧ Fits st.heap k ss ∧
      ∀ q, (targets ss ++ without st.roots (targets ss)).count q = st.roots.count q := by
  simp only [fields, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    List.all_eq_true, decide_eq_true_eq, Option.any_eq_true] at hl
  refine ⟨hl.1, fun q hq => ?_, fun q => ?_⟩
  · obtain ⟨_, d, hd, hk⟩ := hl.2 q hq; exact ⟨d, hd, hk⟩
  · rw [List.count_append, count_without]
    by_cases hq : q ∈ targets ss
    · have := (hl.2 q hq).1; omega
    · rw [List.count_eq_zero.mpr hq]; omega

theorem erase_valid (v : Valid h rs) (hp : p ∈ rs) : Valid h (p :: rs.erase p) :=
  v.congr fun q => (List.perm_cons_erase hp).count_eq q

theorem unheld : ¬ Held h [] p := by
  intro x; induction x <;> simp_all

theorem alloc_written (w : JunkHeld h []) (nj : .junk ∉ ss) {c : Count} :
    JunkHeld (alloc h c ss) [] := by
  intro p d hp hm
  rcases alloc_get hp with ⟨_, rfl⟩ | ⟨_, hp⟩
  · exact absurd hm nj
  · exact absurd (w p d hp hm) unheld

theorem written_iff : JunkHeld h [] ↔ ∀ p c, h.cells p = some c → .junk ∉ c.slots :=
  ⟨fun w p c hp hm => unheld (w p c hp hm), fun w p c hp hm => absurd hm (w p c hp)⟩

theorem put_written (w : JunkHeld h []) (nj : .junk ∉ ss) {c : Count} :
    JunkHeld (h.put p (some ⟨c, ss⟩)) [] := by
  rw [written_iff] at *
  intro q d hq
  by_cases e : q = p
  · subst e; rw [put_same] at hq; cases hq; exact nj
  · rw [put_other e] at hq; exact w q d hq

theorem Thins.written (t : Thins h h') (w : JunkHeld h []) : JunkHeld h' [] := by
  rw [written_iff] at *
  intro p c hp hm
  obtain ⟨d, hd, _, js, _⟩ := t.cells p c hp
  exact w p d hd (js hm)

theorem Thins.keeps (t : Thins h h') : Keeps none h h' :=
  ⟨by simp [t.next], fun p c hp => have ⟨d, hd, _, _, hk⟩ := t.cells p c hp; .inl ⟨d, hd, hk⟩⟩

theorem alloc_keeps {c : Count} {new : Option Kind} (hn : new = some c.kind) :
    Keeps new h (alloc h c ss) :=
  hn ▸ ⟨rfl, fun p d hp => by
    rcases alloc_get hp with ⟨rfl, rfl⟩ | ⟨_, hp⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl ⟨d, hp, rfl⟩⟩

theorem put_keeps {c : Count} {old : List Slot} (hp : h.cells p = some ⟨c, old⟩) :
    Keeps none h (h.put p (some ⟨c, ss⟩)) :=
  ⟨rfl, fun q d hq => by
    by_cases e : q = p
    · subst e; rw [put_same] at hq; cases hq; exact .inl ⟨_, hp, rfl⟩
    · rw [put_other e] at hq; exact .inl ⟨d, hq, rfl⟩⟩

theorem unique_ok (hu : unique h p = true) : h.cells p = some ⟨.counted 1, slotsOf h p⟩ := by
  cases hp : h.cells p with
  | none => simp [unique, hp] at hu
  | some c => obtain ⟨k, ss⟩ := c; simp [unique, hp] at hu; simp [slotsOf, hp, hu]

theorem movable_ok (hm : movable h p mask = true) : Moved (slotsOf h p) mask := by
  intro s hs
  have := List.all_eq_true.mp hm s hs
  cases s <;> simp [Slot.target] at this ⊢

theorem hangs_ok : ∀ (path : List Addr) {head p}, Chain h rs head p → hangs (unique h) h p path = true →
    Chain h rs head (path.getLastD p)
  | [], _, _, c, _ => c
  | q :: path, head, p, c, hl => by
    simp only [hangs, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hl
    have hq : unique h q = true := by
      cases path <;> simp only [hangs, Bool.and_eq_true] at hl
      · exact hl.2
      · exact hl.2.1.1
    have := hangs_ok path (.next c (unique_ok hl.1.1) hl.1.2 (unique_ok hq)) hl.2
    cases path <;> simpa [List.getLastD, List.getLast?_cons_cons] using this

theorem hangs_last {own : Addr → Bool} : ∀ (path : List Addr) {p}, hangs own h p path = true →
    own (path.getLastD p) = true
  | [], _, hl => hl
  | q :: path, p, hl => by
    simp only [hangs, Bool.and_eq_true] at hl
    have := hangs_last path hl.2
    cases path <;> simpa [List.getLastD, List.getLast?_cons_cons] using this

theorem onFrame_ok (ho : onFrame h p = true) : ∃ s, h.cells p = some ⟨.frame s, slotsOf h p⟩ := by
  cases hp : h.cells p with
  | none => simp [onFrame, kindOf, hp] at ho
  | some c =>
    obtain ⟨k, ss⟩ := c
    cases k with
    | frame s => exact ⟨s, by simp [slotsOf, hp]⟩
    | _ => simp [onFrame, kindOf, hp, Count.kind] at ho

/-- Whatever `v` reaches does not reach `p` either, so it is not `p`. -/
theorem reaches_ok {v fuel} (hr : reaches h p fuel v = false) : ¬ Held h [v] p := by
  have down : ∀ {q}, Held h [v] q → ∃ fuel, reaches h p fuel q = false := by
    intro q hq
    induction hq with
    | root he => simp at he; subst he; exact ⟨_, hr⟩
    | @field q r c _ hc hm ih =>
      obtain ⟨n, hn⟩ := ih
      cases n with
      | zero => simp [reaches] at hn
      | succ n =>
        simp only [reaches, Bool.or_eq_false_iff, List.any_eq_false] at hn
        exact ⟨n, by simpa using hn.2 r (by simpa [slotsOf, hc] using hm)⟩
  intro hp
  obtain ⟨n, hn⟩ := down hp
  cases n <;> simp [reaches] at hn

theorem live_slots (v : Valid h rs) (hp : p ∈ rs) : ∃ k, h.cells p = some ⟨k, slotsOf h p⟩ := by
  obtain ⟨⟨k, ss⟩, hc⟩ := v.live p hp
  exact ⟨k, by simp [slotsOf, hc]⟩

/-- A legal call does what it should: the runtime does not stop, the state stays good, and every cell
    that stays keeps its class. -/
theorem step_ok (g : Good st) (op : Op) (hl : legal st op = true) :
    ∃ st', step st op = some st' ∧ Good st' ∧ Keeps (placed st op) st.heap st'.heap := by
  obtain ⟨v, w, a⟩ := g
  have build : ∀ {c : Count} {ss}, c = .counted 1 ∨ c.kind ≠ .heap → fields st c.kind ss = true →
      Good ⟨alloc st.heap c ss, st.heap.next :: without st.roots (targets ss), st.dests⟩ := by
    intro c ss hk hf
    obtain ⟨nj, fits, cnt⟩ := fields_ok hf
    have v' := v.congr fun q => (cnt q).symm
    exact ⟨alloc_ok v' hk fits, alloc_written w nj, alloc_acyclic v.toExact a fits⟩
  have mem : ∀ {p}, st.roots.contains p = true → p ∈ st.roots := by simp
  cases op with
  | alloc ss => exact ⟨_, rfl, build (.inl rfl) hl, alloc_keeps rfl⟩
  | static ss => exact ⟨_, rfl, build (.inr (by simp [Count.kind])) hl, alloc_keeps rfl⟩
  | frame ss => exact ⟨_, rfl, build (.inr (by simp [Count.kind])) hl, alloc_keeps rfl⟩
  | result d ss =>
    simp only [legal, Bool.and_eq_true] at hl
    exact ⟨_, rfl, build (.inr (by simp [Count.kind])) hl.2, alloc_keeps rfl⟩
  | dup p =>
    obtain ⟨h1, hd, v1, s1⟩ := dup_ok v (v.live p (mem hl))
    exact ⟨⟨h1, _, _⟩, by simp only [step, hd]; rfl, ⟨v1, w.shape s1, s1.shrinks.thins.acyclic a⟩,
      s1.shrinks.thins.keeps⟩
  | read p i =>
    simp only [legal, Bool.and_eq_true] at hl
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hl.2
    obtain ⟨k, hp⟩ := live_slots v (mem hl.1)
    obtain ⟨s, hs, ht⟩ := Option.bind_eq_some_iff.mp hq
    obtain ⟨d, hd, _⟩ := v.points p _ hp q (List.mem_filterMap.mpr ⟨s, List.mem_of_getElem? hs, ht⟩)
    obtain ⟨h1, hd, v1, s1⟩ := dup_ok v ⟨d, hd⟩
    exact ⟨⟨h1, _, _⟩, by simp only [step, hq, Option.bind_eq_bind, Option.bind_some, hd]; rfl,
      ⟨v1, w.shape s1, s1.shrinks.thins.acyclic a⟩, s1.shrinks.thins.keeps⟩
  | drop p =>
    obtain ⟨h1, hd, v1, j1, s1⟩ := drop_ok (erase_valid v (mem hl)) w (by simp)
    exact ⟨⟨h1, _, _⟩, by simp only [step, hd]; rfl, ⟨v1, j1, s1.thins.acyclic a⟩, s1.thins.keeps⟩
  | dropMoved p mask =>
    simp only [legal, Bool.and_eq_true] at hl
    obtain ⟨k, hp⟩ := live_slots v (mem hl.1)
    obtain ⟨h1, hd, t1, v1⟩ := dropMoved_ok (erase_valid v (mem hl.1)) w (by simp) hp (movable_ok hl.2)
    exact ⟨⟨h1, _, _⟩, by simp only [step, hd]; rfl, ⟨v1, t1.written w, t1.acyclic a⟩, t1.keeps⟩
  | reuse p mask =>
    simp only [legal, Bool.and_eq_true] at hl
    obtain ⟨k, hp⟩ := live_slots v (mem hl.1)
    obtain ⟨h1, t, hr, j1, t1, post⟩ := reuse_ok (erase_valid v (mem hl.1)) w (by simp) hp (movable_ok hl.2)
    refine ⟨⟨h1, _, _⟩, by simp only [step, hr]; rfl, ⟨?_, j1, t1.acyclic a⟩, t1.keeps⟩
    match t, post with
    | none, post => exact post.2
    | some q, post => obtain ⟨rfl, _, _, v1⟩ := post; exact v1
  | reuseExcl p mask =>
    simp only [legal, Bool.and_eq_true] at hl
    obtain ⟨h1, hr, _, j1, t1, v1⟩ :=
      reuseExcl_ok (mask := mask) (erase_valid v (mem hl.1.1)) w (by simp) (unique_ok hl.2)
    exact ⟨⟨h1, _, _⟩, by simp only [step, hr]; rfl, ⟨v1, j1, t1.acyclic a⟩, t1.keeps⟩
  | allocAt p ss =>
    simp only [legal, Bool.and_eq_true, beq_iff_eq] at hl
    obtain ⟨⟨⟨⟨hf, hm⟩, hu⟩, he⟩, hn⟩ := hl
    obtain ⟨nj, fits, cnt⟩ := fields_ok hf
    have v0 : Valid st.heap (p :: (targets ss ++ without (st.roots.erase p) (targets ss))) :=
      (erase_valid v (mem hm)).congr fun q => by
        rw [List.count_cons, List.count_cons, cnt q]
    obtain ⟨h1, hr, v1⟩ := allocAt_ok v0 ⟨_, unique_ok hu, he, hn⟩ fits
    refine ⟨⟨h1, _, _⟩, by simp only [step, hr]; rfl, ⟨v1, ?_, allocAt_acyclic v0 a hr⟩, ?_⟩ <;>
      (simp only [allocAt, unique_ok hu] at hr; split at hr <;> cases hr)
    · exact put_written w nj
    · exact put_keeps (unique_ok hu)
  | fill head path i x =>
    simp only [legal, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hl
    obtain ⟨⟨⟨hh, hs⟩, hf⟩, hp⟩ := hl
    obtain ⟨_, fits, cnt⟩ := fields_ok hf
    have hx : x ∈ st.roots := List.count_pos_iff.mp (by
      have := cnt x; simp [targets, Slot.target] at this; omega)
    have v0 := erase_valid v hx
    obtain ⟨k, hc, hk, free⟩ : ∃ k, st.heap.cells (path.getLastD head) =
        some ⟨k, slotsOf st.heap (path.getLastD head)⟩ ∧ k ≠ .static ∧
          ¬ Held st.heap [x] (path.getLastD head) := by
      rcases hp with hp | ⟨hp, hr⟩
      · have hu : unique st.heap head = true := by
          cases path <;> simp only [hangs, Bool.and_eq_true] at hp
          · exact hp
          · exact hp.1.1
        have chain := hangs_ok path (.head (by simpa using hh) (unique_ok hu)) hp
        exact ⟨_, unique_ok (hangs_last path hp), by simp, chain.unreached v0⟩
      · obtain ⟨s, hc⟩ := onFrame_ok (hangs_last path hp)
        exact ⟨_, hc, by simp, reaches_ok hr⟩
    have hkind : kindOf st.heap (path.getLastD head) = k.kind := by rw [kindOf, hc]; rfl
    obtain ⟨h1, hr, v1⟩ := fill_ok v0 hc hk (.inl hs)
      (hkind ▸ fits x (by simp [targets, Slot.target]))
    refine ⟨⟨h1, _, _⟩, by simp only [step, hr]; rfl, ⟨v1, ?_, fill_acyclic a hc free hr⟩, ?_⟩ <;>
      (simp only [fill, hc] at hr; split at hr <;> cases hr)
    · refine put_written w fun hm => ?_
      rcases List.mem_or_eq_of_mem_set hm with hm | hm
      · exact written_iff.mp w _ _ hc hm
      · cases hm
    · exact put_keeps hc
  | enter ds => exact ⟨_, rfl, ⟨v, w, a⟩, rfl, fun _ c hp => .inl ⟨c, hp, rfl⟩⟩
  | leave =>
    simp only [legal, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hl
    exact ⟨_, rfl, ⟨reset_ok v _ hl.2, reset_shrinks.thins.written w, reset_shrinks.thins.acyclic a⟩,
      reset_shrinks.thins.keeps⟩

/-- A program: `none` where a call is not legal, or the runtime would stop. -/
def exec (st : State) : List Op → Option State
  | [] => some st
  | op :: ops => if legal st op then (step st op).bind (exec · ops) else none

/-- **Runtime safety.** Whatever legal calls a program makes, every count is exact, no field is
    unwritten and no cycle exists; and by `step_ok` the next legal call will not fail either. -/
theorem exec_good : ∀ (ops : List Op) {st : State}, exec st ops = some st' → Good st → Good st'
  | [], _, r, g => by cases r; exact g
  | op :: ops, st, r, g => by
    simp only [exec] at r
    split at r
    · next hl =>
      obtain ⟨st1, hs, g1, _⟩ := step_ok g op hl
      rw [hs] at r; exact exec_good ops r g1
    · cases r

/-- **Garbage freedom.** A program that starts with an empty heap and ends owning nothing leaves no
    counted cell behind. -/
theorem exec_no_leak {ops : List Op} (r : exec .empty ops = some st) (done : st.roots = [])
    (p : Addr) (n : Nat) (ss : List Slot) : st.heap.cells p ≠ some ⟨.counted n, ss⟩ := by
  have g := exec_good ops r empty_good
  exact no_leak g.valid g.acyclic (by simp [done]) p n ss

/-! ## Parts of what is owned -/

/-- **A part lives as long as what holds it**: whatever the program's references reach is no freed cell. -/
theorem held_live (v : Valid h rs) (hq : Held h rs q) : ∃ c, h.cells q = some c := by
  induction hq with
  | root hp => exact v.live _ hp
  | field _ hc ht _ =>
    obtain ⟨d, hd, _⟩ := v.points _ _ hc _ ht
    exact ⟨d, hd⟩

/-- **A part needs no count of its own** while the program holds what it is part of: its `dup` and `drop` do not stop,
    and leave the heap as it was. So code may leave both out (Rule PR5.4.b). -/
theorem part_lend (v : Valid h rs) (hq : Held h rs q) : (dup h q).bind (drop · q) = some h := by
  obtain ⟨⟨k, ss⟩, hc⟩ := held_live v hq
  match k, hc with
  | .counted 0, hc => exact absurd hc (v.positive q ss)
  | .counted (n + 1), hc =>
    have back : (h.put q (some ⟨.counted (n + 2), ss⟩)).put q (some ⟨.counted (n + 1), ss⟩) = h := by
      cases h
      simp only [Heap.put, Heap.mk.injEq, true_and]
      funext p
      by_cases e : p = q
      · subst e; simpa using hc.symm
      · simp [e]
    simp [dup, hc, drop, release, put_same, back]
  | .static, hc => simp [dup, hc, drop, release]
  | .frame s, hc => simp [dup, hc, drop, release]

end Fixed.Memory.Runtime
