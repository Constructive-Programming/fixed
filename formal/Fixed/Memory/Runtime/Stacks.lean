import Fixed.Memory.Runtime.Machine

/- Where frame cells lie (Rules MM6.2, MM7.1). `reset` in `Model.lean` takes back the cells of a scope
   wherever they are; a runtime moves the top of one stack back to a mark. Here the cells lie on
   numbered stacks, and the two are proved to agree.

   A function builds each of its results in a destination: a scope of an activation further out. Its
   own cells, the results of its callees among them, go on a stack none of its destinations uses, so
   it can take them back while its results stay. With at most `k` destinations a function, `k + 1`
   stacks are enough at any depth of calls (`stacks_enough`). The design has `k = 1`: two stacks that
   swap roles (`own_of_none`, `own_of_one`).

   The compiler and the runtime do this with `k = 1` (`backend/Frames.scala`, `fx_frame_own`). -/
namespace Fixed.Memory.Runtime

/-- The cells on a stack, the top first, each with its scope. -/
abbrev Bumps := List (Addr × Nat)

/-- An open activation: where its results go, the stack of its own cells, and the stacks as they were
    when it was entered. The runtime keeps one number of these, the height of stack `own`. -/
structure Activation where
  dests : List Nat
  own : Nat
  entry : Nat → Bumps

structure Stacks where
  now : Nat → Bumps
  acts : List Activation

def Stacks.empty : Stacks := ⟨fun _ => [], []⟩

/-- The stack that holds the cells of a scope. Those of the program itself, scope 0, are on stack 0. -/
def stackOf : List Activation → Nat → Nat
  | [], _ => 0
  | a :: as, d => if d = as.length + 1 then a.own else stackOf as d

/-- The lowest number that is not in `used`, tried from `n`; the fuel is the length of `used`. -/
def lowest (used : List Nat) : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n => if n ∈ used then lowest used fuel (n + 1) else n

/-- The stack for the own cells of a function whose destinations are on the stacks `used`. -/
def free (used : List Nat) : Nat := lowest used used.length 0

def push (now : Nat → Bumps) (b : Nat) (x : Addr × Nat) : Nat → Bumps :=
  fun c => if c = b then x :: now c else now c

/-- How many cells lie above the mark of `a`. -/
def Activation.above (a : Activation) (now : Nat → Bumps) : Nat :=
  (now a.own).length - (a.entry a.own).length

/-- The cells a return takes back: those above the mark, on one stack. -/
def Stacks.popped (sk : Stacks) : List Addr :=
  match sk.acts with
  | [] => []
  | a :: _ => ((sk.now a.own).take (a.above sk.now)).map Prod.fst

/-- The stacks after a call of the runtime. `own` chooses a stack, given those of the destinations. -/
def Stacks.step (own : List Nat → Nat) (st : State) (sk : Stacks) : Op → Stacks
  | .enter ds => { sk with acts := ⟨ds, own (ds.map (stackOf sk.acts)), sk.now⟩ :: sk.acts }
  | .leave =>
    match sk.acts with
    | [] => sk
    | a :: as => ⟨fun b => if b = a.own then (sk.now b).drop (a.above sk.now) else sk.now b, as⟩
  | op =>
    match placed st op with
    | some (.frame d) => { sk with now := push sk.now (stackOf sk.acts d) (st.heap.next, d) }
    | _ => sk

def pop (h : Heap) (ps : List Addr) : Heap :=
  { h with cells := fun q => if q ∈ ps then none else h.cells q }

/-- `step`, but a return frees what it takes off its stack and nothing else. -/
def bumpStep (sk : Stacks) (st : State) : Op → Option State
  | .leave => some { st with heap := pop st.heap sk.popped, dests := st.dests.tail }
  | op => step st op

/-- `exec` on the stacks. -/
def run (own : List Nat → Nat) (st : State) (sk : Stacks) : List Op → Option (State × Stacks)
  | [] => some (st, sk)
  | op :: ops =>
    if legal st op then (bumpStep sk st op).bind (run own · (sk.step own st op) ops) else none

variable {own : List Nat → Nat} {st st' : State} {sk sk' : Stacks} {a : Activation}
  {as : List Activation} {now now' : Nat → Bumps} {d d' b : Nat} {ds used : List Nat}

/-! ## Enough stacks -/

theorem lowest_le : ∀ fuel n, lowest used fuel n ≤ n + fuel
  | 0, n => Nat.le_refl n
  | fuel + 1, n => by
    simp only [lowest]; split
    · have := lowest_le fuel (n + 1); omega
    · omega

theorem free_le : free used ≤ used.length := by
  have := lowest_le (used := used) used.length 0; simpa [free] using this

/-- Where it fails, `fuel + 1` numbers from `n` are all in `used`. -/
theorem lowest_mem : ∀ fuel n, lowest used fuel n ∈ used → ∀ m, n ≤ m → m ≤ n + fuel → m ∈ used
  | 0, n, h, m, h1, h2 => by have : m = n := by omega
                             subst this; exact h
  | fuel + 1, n, h, m, h1, h2 => by
    simp only [lowest] at h
    split at h
    · next hn =>
      by_cases e : m = n
      · subst e; exact hn
      · exact lowest_mem fuel (n + 1) h m (by omega) (by omega)
    · exact absurd h ‹_›

/-- A list holding every number up to `n` is longer than `n`. -/
theorem covers : ∀ n (l : List Nat), (∀ m, m ≤ n → m ∈ l) → n < l.length
  | 0, l, h => List.length_pos_of_mem (h 0 (Nat.le_refl 0))
  | n + 1, l, h => by
    have := covers n (l.erase (n + 1)) fun m hm =>
      (List.mem_erase_of_ne (by omega)).mpr (h m (by omega))
    rw [List.length_erase_of_mem (h _ (Nat.le_refl _))] at this; omega

theorem free_notin : free used ∉ used := fun h =>
  Nat.lt_irrefl _ (covers used.length used fun m hm => lowest_mem _ 0 h m (by omega) (by omega))

theorem stackOf_le {k : Nat} : ∀ (as : List Activation), (∀ a ∈ as, a.own ≤ k) → stackOf as d ≤ k
  | [], _ => Nat.zero_le _
  | a :: as, h => by
    simp only [stackOf]; split
    · exact h a (by simp)
    · exact stackOf_le as fun a ha => h a (by simp [ha])

/-- **Enough stacks.** Where no function has more than `k` destinations, stacks 0 to `k` hold every
    frame cell, however deep the calls. -/
theorem stacks_enough {k : Nat} : ∀ (ops : List Op) {st : State} {sk : Stacks},
    run free st sk ops = some (st', sk') → (∀ ds, .enter ds ∈ ops → ds.length ≤ k) →
    (∀ a ∈ sk.acts, a.own ≤ k) → (∀ b, k < b → sk.now b = []) →
    (∀ a ∈ sk'.acts, a.own ≤ k) ∧ ∀ b, k < b → sk'.now b = []
  | [], _, _, r, _, ho, hb => by cases r; exact ⟨ho, hb⟩
  | op :: ops, st, sk, r, hd, ho, hb => by
    simp only [run] at r
    split at r
    · obtain ⟨st1, _, r⟩ := Option.bind_eq_some_iff.mp r
      have rest := fun ho hb => stacks_enough ops r (fun ds h => hd ds (by simp [h])) ho hb
      have put : ∀ {d x}, (∀ b, k < b → push sk.now (stackOf sk.acts d) x b = []) := fun {d x} b h => by
        have := stackOf_le (d := d) sk.acts ho
        simp only [push]; rw [ite_eq_right (by omega)]; exact hb b h
      cases op with
      | enter ds =>
        refine rest (fun a ha => ?_) hb
        rcases List.mem_cons.mp ha with rfl | ha
        · have := free_le (used := ds.map (stackOf sk.acts))
          have := hd ds (by simp)
          simp only [List.length_map] at *; omega
        · exact ho a ha
      | leave =>
        obtain ⟨now, acts⟩ := sk
        cases acts with
        | nil => exact rest ho hb
        | cons a as =>
          refine rest (fun a ha => ho a (by simp [Stacks.step] at ha; simp [ha])) fun b h => ?_
          have := hb b h
          simp only [Stacks.step] at *; split <;> simp [this]
      | frame ss => exact rest ho put
      | result d ss => exact rest ho put
      | _ => exact rest ho hb
    · cases r

/-! ## What lies where -/

/-- The scopes a function called now may build a result in: the caller's own, and the caller's
    destinations. -/
def Dest (as : List Activation) (d : Nat) : Prop := d = as.length ∨ ∃ a ∈ as.head?, d ∈ a.dests

/-- Above what an activation found, its own stack has its own cells, and any other stack cells of the
    destination that is there. -/
def Within : List Activation → (Nat → Bumps) → Prop
  | [], now => ∀ b, ∀ x ∈ now b, x.2 = 0
  | a :: as, now => (∀ d ∈ a.dests, Dest as d) ∧ a.own ∉ a.dests.map (stackOf as) ∧
      (∀ b, ∃ up, now b = up ++ a.entry b ∧ ∀ x ∈ up,
        if b = a.own then x.2 = as.length + 1 else x.2 ∈ a.dests ∧ stackOf as x.2 = b) ∧
      Within as a.entry

theorem dest_le : ∀ (as : List Activation) {now}, Within as now → Dest as d → d ≤ as.length
  | _, _, _, .inl e => by omega
  | a :: as, _, w, .inr ⟨a', ha, hd⟩ => by
    cases ha
    have := dest_le as w.2.2.2 (w.1 d hd); simp only [List.length_cons]; omega

theorem within_le : ∀ (as : List Activation) {now}, Within as now → ∀ b, ∀ x ∈ now b, x.2 ≤ as.length
  | [], _, w, b, x, hx => by simp [w b x hx]
  | a :: as, _, w, b, x, hx => by
    obtain ⟨up, he, hu⟩ := w.2.2.1 b
    rw [he] at hx
    simp only [List.length_cons]
    rcases List.mem_append.mp hx with hx | hx
    · have := hu x hx
      split at this
      · omega
      · have := dest_le as w.2.2.2 (w.1 _ this.1); omega
    · have := within_le as w.2.2.2 b x hx; omega

/-- The destinations of a call are on different stacks. -/
theorem stackOf_inj : ∀ (as : List Activation) {now}, Within as now → Dest as d → Dest as d' →
    stackOf as d = stackOf as d' → d = d'
  | [], _, _, hd, hd', _ => by simp [Dest] at hd hd'; omega
  | a :: as, _, w, hd, hd', e => by
    have old : ∀ {d}, d ∈ a.dests → d ≠ as.length + 1 ∧ stackOf as d ≠ a.own := fun {d} h =>
      ⟨by have := dest_le as w.2.2.2 (w.1 d h); omega, fun e =>
        w.2.1 (List.mem_map.mpr ⟨d, h, e⟩)⟩
    simp only [Dest, List.length_cons, List.head?_cons, Option.mem_some_iff, exists_eq_left'] at hd hd'
    rcases hd with rfl | hd <;> rcases hd' with rfl | hd'
    · rfl
    · obtain ⟨n, h⟩ := old hd'; simp only [stackOf, ite_true, ite_eq_right n] at e; exact absurd e.symm h
    · obtain ⟨n, h⟩ := old hd; simp only [stackOf, ite_true, ite_eq_right n] at e; exact absurd e h
    · simp only [stackOf, ite_eq_right (old hd).1, ite_eq_right (old hd').1] at e
      exact stackOf_inj as w.2.2.2 (w.1 _ hd) (w.1 _ hd') e

/-- Cells of a caller's destinations may be added, each on the stack of its scope. -/
theorem Within.grow (w : Within as now)
    (h : ∀ b, ∃ up, now' b = up ++ now b ∧ ∀ x ∈ up, Dest as x.2 ∧ stackOf as x.2 = b) :
    Within as now' := by
  cases as with
  | nil =>
    intro b x hx
    obtain ⟨up, he, hu⟩ := h b
    rw [he] at hx
    rcases List.mem_append.mp hx with hx | hx
    · simpa [Dest] using (hu x hx).1
    · exact w b x hx
  | cons a as =>
    refine ⟨w.1, w.2.1, fun b => ?_, w.2.2.2⟩
    obtain ⟨up, he, hu⟩ := h b
    obtain ⟨up', he', hu'⟩ := w.2.2.1 b
    refine ⟨up ++ up', by rw [he, he', List.append_assoc], fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨hd, hs⟩ := hu x hx
      simp only [Dest, List.length_cons, List.head?_cons, Option.mem_some_iff, exists_eq_left'] at hd
      rcases hd with hd | hd
      · simp only [stackOf, hd, ite_true] at hs; simp [hs, hd]
      · have n : x.2 ≠ as.length + 1 := by have := dest_le as w.2.2.2 (w.1 _ hd); omega
        simp only [stackOf, ite_eq_right n] at hs
        rw [ite_eq_right]
        · exact ⟨hd, hs⟩
        · rintro rfl; exact w.2.1 (List.mem_map.mpr ⟨_, hd, hs⟩)
    · exact hu' x hx

/-- The stacks and the heap agree: every frame cell is on a stack, under its scope. -/
structure On (st : State) (sk : Stacks) : Prop where
  dests : st.dests = sk.acts.map Activation.dests
  within : Within sk.acts sk.now
  held : ∀ p k ss, st.heap.cells p = some ⟨.frame k, ss⟩ → ∃ b, (p, k) ∈ sk.now b
  tags : ∀ b p k, (p, k) ∈ sk.now b → p < st.heap.next ∧
    ∀ c, st.heap.cells p = some c → c.count.kind = .frame k

theorem empty_on : On .empty .empty :=
  ⟨rfl, by simp [Stacks.empty, Within], by simp [State.empty, Heap.empty], by simp [Stacks.empty]⟩

theorem On.scope (o : On st sk) : st.scope = sk.acts.length := by simp [State.scope, o.dests]

theorem On.dest (o : On st sk) (h : d = st.scope ∨ d ∈ st.dests.headD []) : Dest sk.acts d := by
  rcases h with h | h
  · exact .inl (h.trans o.scope)
  · rw [o.dests] at h
    match hs : sk.acts, h with
    | a :: _, h => exact .inr ⟨a, by simp, by simpa [hs] using h⟩

theorem kind_frame {c : Cell} (h : c.count.kind = .frame d) : c = ⟨.frame d, c.slots⟩ := by
  obtain ⟨k, ss⟩ := c; cases k <;> simp [Count.kind] at h ⊢; exact h

/-- The cells above the mark are those the innermost activation made for itself. -/
theorem popped_own (hs : sk.acts = a :: as) (w : Within sk.acts sk.now) :
    ∃ up, sk.now a.own = up ++ a.entry a.own ∧ (∀ x ∈ up, x.2 = as.length + 1) ∧
      up.length = a.above sk.now ∧ sk.popped = up.map Prod.fst := by
  rw [hs] at w
  obtain ⟨up, he, hu⟩ := w.2.2.1 a.own
  have hn : a.above sk.now = up.length := by simp [Activation.above, he]
  refine ⟨up, he, by simpa using hu, hn.symm, ?_⟩
  simp only [Stacks.popped, hs, hn]; rw [he]; simp

/-- **One stack is enough to reset.** Moving the top of the innermost activation's own stack back to
    its mark frees the cells of its scope, all of them and no other: no cell of a caller, so none of
    the results built for one. -/
theorem pop_is_reset (o : On st sk) (h : 0 < st.scope) :
    pop st.heap sk.popped = reset st.heap st.scope := by
  match hs : sk.acts with
  | [] => rw [o.scope, hs] at h; cases h
  | a :: as =>
    have w := o.within
    obtain ⟨up, he, hu, _, hp⟩ := popped_own hs w
    rw [hs] at w
    have len : st.scope = as.length + 1 := by rw [o.scope, hs]; rfl
    have key : ∀ p c, st.heap.cells p = some c → (p ∈ sk.popped ↔ inScope st.scope (some c) = true) := by
      intro p c hc
      constructor
      · intro hm
        rw [hp] at hm
        obtain ⟨⟨q, k⟩, hx, rfl⟩ := List.mem_map.mp hm
        have hk := (o.tags a.own q k (by rw [he]; exact List.mem_append_left _ hx)).2 c hc
        have := hu _ hx
        rw [kind_frame hk]; simp only [inScope, decide_eq_true_eq] at *; omega
      · intro hi
        obtain ⟨k, ss⟩ := c
        cases k with
        | frame k =>
          simp only [inScope, decide_eq_true_eq] at hi
          obtain ⟨b, hb⟩ := o.held p k ss hc
          obtain ⟨up', he', hu'⟩ := w.2.2.1 b
          rw [he'] at hb
          rcases List.mem_append.mp hb with hin | hb
          · have := hu' _ hin
            split at this
            · next e =>
              subst e
              have : up' = up := List.append_cancel_right (he'.symm.trans he)
              subst this; rw [hp]; exact List.mem_map.mpr ⟨(p, k), hin, rfl⟩
            · have := dest_le as w.2.2.2 (w.1 _ this.1); simp only at *; omega
          · have := within_le as w.2.2.2 b _ hb; simp only at *; omega
        | _ => simp [inScope] at hi
    simp only [pop, reset]
    congr 1; funext p
    cases hc : st.heap.cells p with
    | none => simp
    | some c => simp only [key p c hc]

theorem bump_eq (o : On st sk) {op : Op} (hl : legal st op = true) :
    bumpStep sk st op = step st op := by
  cases op with
  | leave =>
    simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at hl
    simp only [bumpStep, step, pop_is_reset o hl.1]
  | _ => rfl

/-- After a return the callee's own stack is as it found it, and the others keep what it built. -/
theorem left_within (hs : sk.acts = a :: as) (w : Within sk.acts sk.now) (b : Nat) :
    ∃ up, (sk.step own st .leave).now b = up ++ a.entry b ∧
      ∀ x ∈ up, b ≠ a.own ∧ x.2 ∈ a.dests ∧ stackOf as x.2 = b := by
  obtain ⟨up, he, _, hn, _⟩ := popped_own hs w
  rw [hs] at w
  simp only [Stacks.step, hs]
  by_cases e : b = a.own
  · subst e; exact ⟨[], by simp only [ite_true, ← hn]; rw [he]; simp, by simp⟩
  · obtain ⟨up', he', hu'⟩ := w.2.2.1 b
    simp only [ite_eq_right e] at hu' ⊢
    exact ⟨up', he', fun x hx => ⟨e, hu' x hx⟩⟩

theorem On.stays (o : On st sk) (k : Keeps none st.heap st'.heap) (hd : st'.dests = st.dests) :
    On st' sk where
  dests := hd.trans o.dests
  within := o.within
  held p d ss hc := by
    rcases k.cells p _ hc with ⟨c, hp, hk⟩ | ⟨_, h⟩
    · exact o.held p d _ (hp.trans (congrArg some (kind_frame hk.symm)))
    · cases h
  tags b p d hm := by
    refine ⟨by rw [k.next]; exact Nat.lt_add_right _ (o.tags b p d hm).1, fun c' hc => ?_⟩
    rcases k.cells p _ hc with ⟨c, hp, hk⟩ | ⟨_, h⟩
    · exact hk.trans ((o.tags b p d hm).2 c hp)
    · cases h

theorem step_on (own_ok : ∀ used, own used ∉ used) (g : Good st) (o : On st sk) {op : Op}
    (hl : legal st op = true) (hs : step st op = some st') : On st' (sk.step own st op) := by
  obtain ⟨st1, h1, _, k⟩ := step_ok g op hl
  rw [hs] at h1; cases h1
  -- a cell that is new and not on a frame
  have other : ∀ {kd}, placed st op = some kd → (∀ d, kd ≠ .frame d) → st'.dests = st.dests →
      On st' sk := by
    intro kd hp hn hd
    refine ⟨hd.trans o.dests, o.within, fun p d ss hc => ?_, fun b p d hm => ?_⟩
    · rcases k.cells p _ hc with ⟨c, hp, hk⟩ | ⟨_, h⟩
      · exact o.held p d _ (hp.trans (congrArg some (kind_frame hk.symm)))
      · rw [hp] at h; cases h; exact absurd rfl (hn d)
    · have old := o.tags b p d hm
      refine ⟨by rw [k.next]; exact Nat.lt_add_right _ old.1, fun c' hc => ?_⟩
      rcases k.cells p _ hc with ⟨c, hp, hk⟩ | ⟨e, _⟩
      · exact hk.trans (old.2 c hp)
      · exact absurd old.1 (e ▸ Nat.lt_irrefl _)
  -- a new frame cell
  have placed : ∀ {d}, placed st op = some (.frame d) → Dest sk.acts d → st'.dests = st.dests →
      On st' { sk with now := push sk.now (stackOf sk.acts d) (st.heap.next, d) } := by
    intro d hp hd hds
    refine ⟨hds.trans o.dests, o.within.grow fun b => ?_, fun p d' ss hc => ?_, fun b p d' hm => ?_⟩
    · by_cases e : b = stackOf sk.acts d
      · exact ⟨[(st.heap.next, d)], by simp [push, e], by simp [hd, e]⟩
      · exact ⟨[], by simp [push, e], by simp⟩
    · rcases k.cells p _ hc with ⟨c, hp, hk⟩ | ⟨e, h⟩
      · obtain ⟨b, hb⟩ := o.held p d' _ (hp.trans (congrArg some (kind_frame hk.symm)))
        exact ⟨b, by simp only [push]; split <;> simp [hb]⟩
      · rw [hp] at h; cases h; exact ⟨stackOf sk.acts d, by simp [push, e]⟩
    · have hm : (p, d') = (st.heap.next, d) ∨ (p, d') ∈ sk.now b := by
        simp only [push] at hm; split at hm
        · simpa using hm
        · exact .inr hm
      have nx := k.next
      simp only [hp, Option.isSome_some, ite_true] at nx
      rcases hm with hm | hm
      · cases hm
        refine ⟨nx ▸ Nat.lt_succ_self _, fun c' hc => ?_⟩
        rcases k.cells _ _ hc with ⟨c, hq, _⟩ | ⟨_, h⟩
        · exact absurd (g.valid.fresh _ _ hq) (Nat.lt_irrefl _)
        · exact (Option.some.inj (hp.symm.trans h)).symm
      · have old := o.tags b p d' hm
        refine ⟨nx ▸ Nat.lt_succ_of_lt old.1, fun c' hc => ?_⟩
        rcases k.cells p _ hc with ⟨c, hp, hk⟩ | ⟨e, _⟩
        · exact hk.trans (old.2 c hp)
        · exact absurd old.1 (e ▸ Nat.lt_irrefl _)
  cases op with
  | alloc ss => cases hs; exact other rfl (by simp) rfl
  | static ss => cases hs; exact other rfl (by simp) rfl
  | frame ss => cases hs; exact placed rfl (o.dest (.inl rfl)) rfl
  | result d ss =>
    simp only [legal, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hl
    cases hs; exact placed rfl (o.dest (.inr hl.1)) rfl
  | enter ds =>
    simp only [legal, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem,
      decide_eq_true_eq] at hl
    cases hs
    exact ⟨by simp [Stacks.step, o.dests], ⟨fun d hd => o.dest (hl d hd), own_ok _,
      fun b => ⟨[], rfl, by simp⟩, o.within⟩, o.held, o.tags⟩
  | leave =>
    simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at hl
    match ha : sk.acts with
    | [] => rw [o.scope, ha] at hl; exact absurd hl.1 (Nat.lt_irrefl _)
    | a :: as =>
      have w := o.within
      have left := left_within (own := own) (st := st) ha w
      rw [ha] at w
      have acts : (sk.step own st .leave).acts = as := by simp [Stacks.step, ha]
      have scope : st.scope = as.length + 1 := by rw [o.scope, ha]; rfl
      cases hs
      refine ⟨by simp [acts, o.dests, ha], ?_, fun p d ss hc => ?_, fun b p d hm => ?_⟩
      · rw [acts]
        refine w.2.2.2.grow fun b => ?_
        obtain ⟨up, he, hu⟩ := left b
        exact ⟨up, he, fun x hx => ⟨w.1 _ (hu x hx).2.1, (hu x hx).2.2⟩⟩
      · obtain ⟨hc, hi⟩ := reset_get hc
        obtain ⟨b, hb⟩ := o.held p d ss hc
        simp only [hc, inScope, decide_eq_false_iff_not] at hi
        refine ⟨b, ?_⟩
        obtain ⟨up, he, _, hn, _⟩ := popped_own ha o.within
        simp only [Stacks.step, ha]
        by_cases e : b = a.own
        · subst e
          simp only [ite_true, ← hn]
          rw [he] at hb ⊢
          rcases List.mem_append.mp hb with hb | hb
          · have := ‹∀ x ∈ up, _› _ hb; simp only at this; omega
          · simpa using hb
        · simpa only [ite_eq_right e] using hb
      · have hm : (p, d) ∈ sk.now b := by
          simp only [Stacks.step, ha] at hm; split at hm
          · exact List.mem_of_mem_drop hm
          · exact hm
        exact ⟨(o.tags b p d hm).1, fun c hc => (o.tags b p d hm).2 c (reset_get hc).1⟩
  | _ =>
    refine o.stays k ?_
    simp only [step, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    grind

/-- **The stacks do what the model says.** A program runs on the stacks exactly as it does in
    `Machine.lean`, whichever free stack `own` chooses. -/
theorem run_ok (own_ok : ∀ used, own used ∉ used) : ∀ (ops : List Op) {st : State} {sk : Stacks},
    Good st → On st sk → (run own st sk ops).map Prod.fst = exec st ops ∧
      ∀ st' sk', run own st sk ops = some (st', sk') → Good st' ∧ On st' sk'
  | [], _, _, g, o => ⟨rfl, fun _ _ r => by cases r; exact ⟨g, o⟩⟩
  | op :: ops, st, sk, g, o => by
    simp only [run, exec]
    split
    · next hl =>
      obtain ⟨st1, h1, g1, _⟩ := step_ok g op hl
      rw [bump_eq o hl, h1]
      exact run_ok own_ok ops g1 (step_on own_ok g o hl h1)
    · exact ⟨rfl, fun _ _ r => by cases r⟩

/-! ## A call -/

/-- Whether `ops` closes the activations it opens and `n` others, and no more. -/
def closes : Nat → List Op → Bool
  | n, [] => n == 0
  | n, .enter _ :: ops => closes (n + 1) ops
  | 0, .leave :: _ => false
  | n + 1, .leave :: ops => closes n ops
  | n, _ :: ops => closes n ops

theorem closes_acts : ∀ (ops : List Op) {n st sk} (pre : List Activation), pre.length = n →
    closes n ops = true → sk.acts = pre ++ as → run own st sk ops = some (st', sk') → sk'.acts = as
  | [], n, _, _, pre, hn, hc, ha, r => by
    simp only [closes, beq_iff_eq] at hc
    cases r; rw [ha, List.length_eq_zero_iff.mp (hn.trans hc)]; rfl
  | op :: ops, n, st, sk, pre, hn, hc, ha, r => by
    simp only [run] at r
    split at r
    · obtain ⟨st1, _, r⟩ := Option.bind_eq_some_iff.mp r
      cases op with
      | enter ds =>
        exact closes_acts ops (⟨ds, _, _⟩ :: pre) (by simp [hn]) hc (by simp [Stacks.step, ha]; exact ⟨rfl, rfl⟩) r
      | leave =>
        cases pre with
        | nil => subst hn; simp [closes] at hc
        | cons a pre =>
          subst hn
          exact closes_acts ops pre rfl hc (by simp [Stacks.step, ha]) r
      | _ => exact closes_acts ops pre hn hc (by first | exact ha | (simp only [Stacks.step, placed]; exact ha)) r
    · cases r

theorem run_append : ∀ (xs : List Op) {ys st sk},
    run own st sk (xs ++ ys) = (run own st sk xs).bind fun (st, sk) => run own st sk ys
  | [], _, _, _ => rfl
  | op :: xs, ys, st, sk => by
    simp only [run, List.cons_append]
    split
    · cases bumpStep sk st op with
      | none => rfl
      | some st1 => exact run_append xs
    · rfl

/-- What calls with destinations `ds` leave on the stacks: the stack of their own cells is as it was,
    and every other has gained only cells of the destination that is on it. -/
structure Leaves (own : List Nat → Nat) (ds : List Nat) (sk sk' : Stacks) : Prop where
  acts : sk'.acts = sk.acts
  same : sk'.now (own (ds.map (stackOf sk.acts))) = sk.now (own (ds.map (stackOf sk.acts)))
  gain : ∀ b, ∃ up, sk'.now b = up ++ sk.now b ∧ ∀ x ∈ up, x.2 ∈ ds ∧ stackOf sk.acts x.2 = b

/-- **Destinations are apart.** Two destinations of a call are never on one stack, so the cells of two
    results never interleave. -/
theorem dests_apart (o : On st sk) (hl : legal st (.enter ds) = true) (hd : d ∈ ds) (hd' : d' ∈ ds)
    (e : stackOf sk.acts d = stackOf sk.acts d') : d = d' := by
  simp only [legal, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem,
    decide_eq_true_eq] at hl
  exact stackOf_inj _ o.within (o.dest (hl d hd)) (o.dest (hl d' hd')) e

/-- **A call leaves its results and nothing else.** -/
theorem call_ok (own_ok : ∀ used, own used ∉ used) (g : Good st) (o : On st sk) {body : List Op}
    (hb : closes 0 body = true) (r : run own st sk (.enter ds :: body ++ [.leave]) = some (st', sk')) :
    Leaves own ds sk sk' := by
  rw [run_append] at r
  obtain ⟨⟨st2, sk2⟩, r2, r⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨_, o2⟩ := (run_ok own_ok _ g o).2 _ _ r2
  have ha : sk2.acts = ⟨ds, own (ds.map (stackOf sk.acts)), sk.now⟩ :: sk.acts := by
    simp only [run] at r2
    split at r2
    · obtain ⟨st1, _, r2⟩ := Option.bind_eq_some_iff.mp r2
      exact closes_acts body [] rfl hb rfl r2
    · cases r2
  have hs : sk' = sk2.step own st2 .leave := by
    simp only [run] at r
    split at r
    · simp only [bumpStep, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at r; exact r.2.symm
    · cases r
  have left := left_within (own := own) (st := st2) ha o2.within
  subst hs
  refine ⟨by simp [Stacks.step, ha], ?_, fun b => ?_⟩
  · obtain ⟨up, he, hu⟩ := left (own (ds.map (stackOf sk.acts)))
    match up, he, hu with
    | [], he, _ => exact he
    | x :: _, _, hu => exact absurd rfl (hu x (by simp)).1
  · obtain ⟨up, he, hu⟩ := left b
    exact ⟨up, he, fun x hx => (hu x hx).2⟩

/-- **A loop leaves its results and nothing else.** A jump to a function's own start is its return and
    the same call again; however many steps it takes, no step's own cells stay. -/
theorem loop_ok (own_ok : ∀ used, own used ∉ used) : ∀ (steps : List (List Op)) {st : State}
    {sk : Stacks}, Good st → On st sk → (∀ body ∈ steps, closes 0 body = true) →
    run own st sk (steps.flatMap fun body => .enter ds :: body ++ [.leave]) = some (st', sk') →
    Leaves own ds sk sk'
  | [], _, _, _, _, _, r => by cases r; exact ⟨rfl, rfl, fun b => ⟨[], rfl, by simp⟩⟩
  | body :: steps, st, sk, g, o, hb, r => by
    rw [List.flatMap_cons, run_append] at r
    obtain ⟨⟨st1, sk1⟩, r1, r⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨g1, o1⟩ := (run_ok own_ok _ g o).2 _ _ r1
    have a := call_ok own_ok g o (hb body (by simp)) r1
    have z := loop_ok own_ok steps g1 o1 (fun b h => hb b (by simp [h])) r
    refine ⟨z.acts.trans a.acts, a.acts ▸ z.same |>.trans a.same, fun b => ?_⟩
    obtain ⟨up, he, hu⟩ := a.gain b
    obtain ⟨up', he', hu'⟩ := z.gain b
    rw [a.acts] at hu'
    refine ⟨up' ++ up, by rw [he', he, List.append_assoc], fun x hx => ?_⟩
    exact (List.mem_append.mp hx).elim (hu' x) (hu x)

/-! ## One destination: two stacks

`loop_ok`, `run_ok` and `stacks_enough` hold for `free`. What a function is told at a call is where its
result goes: the heap, stack 0 or stack 1. The stack of its own cells follows. -/

/-- A function whose result goes to the heap, or that returns no cell, uses stack 0. -/
theorem own_of_none : free [] = 0 := rfl

/-- A function whose result goes to one of two stacks uses the other. -/
theorem own_of_one (h : b ≤ 1) : free [b] = 1 - b := by
  match b, h with
  | 0, _ => rfl
  | 1, _ => rfl

/-- With one destination a function, a program needs stacks 0 and 1 only. -/
theorem two_stacks {ops : List Op} (r : run free .empty .empty ops = some (st', sk'))
    (one : ∀ ds, .enter ds ∈ ops → ds.length ≤ 1) :
    (∀ a ∈ sk'.acts, a.own ≤ 1) ∧ ∀ b, 1 < b → sk'.now b = [] :=
  stacks_enough ops r one (by simp [Stacks.empty]) (by simp [Stacks.empty])

/-- **A loop, or one call, with one destination on two stacks.** The other stack is as it was, and the
    stack of the destination has gained cells of the result's scope only. -/
theorem loop_one {steps : List (List Op)} (g : Good st) (o : On st sk)
    (hb : ∀ body ∈ steps, closes 0 body = true) (two : stackOf sk.acts d ≤ 1)
    (r : run free st sk (steps.flatMap fun body => .enter [d] :: body ++ [.leave]) = some (st', sk')) :
    sk'.now (1 - stackOf sk.acts d) = sk.now (1 - stackOf sk.acts d) ∧
      ∃ up, sk'.now (stackOf sk.acts d) = up ++ sk.now (stackOf sk.acts d) ∧ ∀ x ∈ up, x.2 = d := by
  have l := loop_ok (fun _ => free_notin) steps g o hb r
  have same := l.same
  simp only [List.map_cons, List.map_nil, own_of_one two] at same
  obtain ⟨up, he, hu⟩ := l.gain (stackOf sk.acts d)
  exact ⟨same, up, he, fun x hx => List.mem_singleton.mp (hu x hx).1⟩

end Fixed.Memory.Runtime
