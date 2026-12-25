import Fixed.Memory.Runtime.Machine

/- What a call of the runtime touches. A program is given a part of the heap: cells `M` it may write
   and immortal cells `I` it may point to. From references into that part, every call stays inside
   it: it changes only cells of `M`, and it gives the same result in any heap with the same part,
   whatever the other cells hold.

   Such a heap may lack the other cells altogether, and a call stops when it touches a missing cell.
   So a call does not even read them, nor write one and put its old value back. -/
namespace Fixed.Memory.Runtime

variable {M I : Addr → Prop} {h g h' g' h1 g1 : Heap} {p q : Addr} {ss : List Slot} {k : Count}

def Immortal (h : Heap) (q : Addr) : Prop := ∃ c, h.cells q = some c ∧ c.count.kind ≠ .heap

/-- `M` and `I` are a part of `h`: apart from each other, and no reference leaves them. -/
structure Part (M I : Addr → Prop) (h : Heap) : Prop where
  lent : ∀ q, I q → ¬ M q ∧ Immortal h q
  deep : ∀ p c, I p → h.cells p = some c → ∀ q ∈ targets c.slots, I q
  closed : ∀ p c, M p → h.cells p = some c → ∀ q ∈ targets c.slots, M q ∨ I q

/-- `g` holds the same part as `h`. `next` is the allocator, which only names the cells. -/
structure Sees (M I : Addr → Prop) (h g : Heap) : Prop where
  next : g.next = h.next
  cells : ∀ q, M q ∨ I q → g.cells q = h.cells q

/-- `h` became `h'` inside the part, and `g` became `g'` in the same way. -/
structure Stays (M I : Addr → Prop) (h g h' g' : Heap) : Prop where
  part : Part M I h'
  sees : Sees M I h' g'
  next : h'.next = h.next
  writes : ∀ q, ¬ M q → h'.cells q = h.cells q

theorem Stays.refl (a : Part M I h) (s : Sees M I h g) : Stays M I h g h g := ⟨a, s, rfl, fun _ _ => rfl⟩

theorem Stays.trans (a : Stays M I h g h1 g1) (b : Stays M I h1 g1 h' g') : Stays M I h g h' g' :=
  ⟨b.part, b.sees, b.next.trans a.next, fun q hq => (b.writes q hq).trans (a.writes q hq)⟩

@[simp] theorem mem_targets : q ∈ targets (.ref p :: ss) ↔ q = p ∨ q ∈ targets ss := by
  simp [Runtime.targets, Slot.target]

/-- A write to a cell of the program's own. -/
theorem put_within {c : Option Cell} (a : Part M I h) (s : Sees M I h g) (hp : M p)
    (hc : ∀ d, c = some d → ∀ q ∈ targets d.slots, M q ∨ I q) :
    Stays M I h g (h.put p c) (g.put p c) := by
  have other : ∀ q, ¬ M q → (h.put p c).cells q = h.cells q := fun q hq =>
    put_other fun e => hq (e ▸ hp)
  refine ⟨⟨fun q hq => ?_, fun q d hq => ?_, fun q d hq hd => ?_⟩, ⟨s.next, fun q hq => ?_⟩, rfl, other⟩
  · have ⟨h1, h2⟩ := a.lent q hq
    exact ⟨h1, by simpa only [Immortal, other q h1] using h2⟩
  · rw [other q (a.lent q hq).1]; exact a.deep q d hq
  · by_cases e : q = p
    · subst e; rw [put_same] at hd; exact hc d hd
    · rw [put_other e] at hd; exact a.closed q d hq hd
  · by_cases e : q = p
    · subst e; rw [put_same, put_same]
    · rw [put_other e, put_other e]; exact s.cells q hq

theorem Part.mine (a : Part M I h) (hp : M p ∨ I p) (hc : h.cells p = some ⟨.counted n, ss⟩) : M p :=
  hp.resolve_right fun hi => by
    obtain ⟨_, d, hd, hk⟩ := a.lent p hi
    rw [hc] at hd; cases hd; exact hk rfl

theorem Part.targets (a : Part M I h) (hp : M p ∨ I p) {c : Cell} (hc : h.cells p = some c) :
    ∀ q ∈ targets c.slots, M q ∨ I q := fun q hq =>
  hp.elim (fun hm => a.closed p c hm hc q hq) fun hi => .inr (a.deep p c hi hc q hq)

theorem dup_within (a : Part M I h) (s : Sees M I h g) (hp : M p ∨ I p) (r : dup h p = some h') :
    ∃ g', dup g p = some g' ∧ Stays M I h g h' g' := by
  simp only [dup, s.cells p hp] at r ⊢
  split at r
  · cases r
  · cases r
  · next hc => cases r; exact ⟨_, rfl, put_within a s (a.mine hp hc) (by rintro d ⟨⟩; exact fun q hq => a.targets hp hc q hq)⟩
  · cases r; exact ⟨g, rfl, .refl a s⟩

theorem release_within {dead} (a : Part M I h) (s : Sees M I h g) (hp : M p ∨ I p)
    (r : release h p = some (h', dead)) :
    ∃ g', release g p = some (g', dead) ∧ Stays M I h g h' g' ∧ (dead = true → M p) := by
  simp only [release, s.cells p hp] at r ⊢
  split at r
  · cases r
  · cases r
  · next hc =>
    cases r
    exact ⟨_, rfl, put_within a s (a.mine hp hc) (by rintro d ⟨⟩; exact fun q hq => a.targets hp hc q hq),
      fun _ => a.mine hp hc⟩
  · cases r; exact ⟨g, rfl, .refl a s, by simp⟩

theorem releaseSlots_within : ∀ (ss : List Slot) {h g pending pending'}, Part M I h → Sees M I h g →
    (∀ q ∈ targets ss, M q ∨ I q) → (∀ q ∈ pending, M q) →
    releaseSlots h ss pending = some (h', pending') →
    ∃ g', releaseSlots g ss pending = some (g', pending') ∧ Stays M I h g h' g' ∧ ∀ q ∈ pending', M q
  | [], _, g, _, _, a, s, _, hw, r => by cases r; exact ⟨g, rfl, .refl a s, hw⟩
  | .ref p :: ss, h, g, pending, pending', a, s, ht, hw, r => by
    simp only [releaseSlots, Option.bind_eq_bind, Option.bind_eq_some_iff] at r
    obtain ⟨⟨h1, dead⟩, hr, r⟩ := r
    obtain ⟨g1, hg, w1, hd⟩ := release_within a s (ht p (by simp)) hr
    have hw1 : ∀ q ∈ (if dead then p :: pending else pending), M q := by
      cases dead with
      | false => exact hw
      | true => exact fun q hq => (List.mem_cons.mp hq).elim (· ▸ hd rfl) (hw q)
    obtain ⟨g', hg', w2, hw'⟩ := releaseSlots_within ss w1.part w1.sees
      (fun q hq => ht q (mem_targets.mpr (.inr hq))) hw1 r
    exact ⟨g', by simp [releaseSlots, hg, hg'], w1.trans w2, hw'⟩
  | .junk :: _, _, _, _, _, _, _, _, _, r => by simp [releaseSlots] at r
  | .word :: ss, _, _, _, _, a, s, ht, hw, r => by
    simp only [releaseSlots] at r ⊢; exact releaseSlots_within ss a s ht hw r
  | .hole :: ss, _, _, _, _, a, s, ht, hw, r => by
    simp only [releaseSlots] at r ⊢; exact releaseSlots_within ss a s ht hw r

theorem sweep_within : ∀ fuel {h g pending}, Part M I h → Sees M I h g → (∀ q ∈ pending, M q) →
    sweep fuel h pending = some h' → ∃ g', sweep fuel g pending = some g' ∧ Stays M I h g h' g'
  | fuel, h, g, [], a, s, _, r => by
    cases fuel <;> (simp only [sweep] at r ⊢; cases r; exact ⟨g, rfl, .refl a s⟩)
  | 0, _, _, _ :: _, _, _, _, r => by simp [sweep] at r
  | fuel + 1, h, g, p :: pending, a, s, hw, r => by
    have hp := hw p (by simp)
    simp only [sweep, s.cells p (.inl hp)] at r ⊢
    split at r
    · cases r
    · next c hc =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at r
      obtain ⟨⟨h1, pending'⟩, hr, r⟩ := r
      have w0 := put_within (c := none) a s hp (by simp)
      obtain ⟨g1, hg, w1, hw'⟩ := releaseSlots_within c.slots w0.part w0.sees (a.targets (.inl hp) hc)
        (fun q hq => hw q (by simp [hq])) hr
      obtain ⟨g', hg', w2⟩ := sweep_within fuel w1.part w1.sees hw' r
      exact ⟨g', by simp [hg, hg'], (w0.trans w1).trans w2⟩

theorem drop_within (a : Part M I h) (s : Sees M I h g) (hp : M p ∨ I p) (r : drop h p = some h') :
    ∃ g', drop g p = some g' ∧ Stays M I h g h' g' := by
  simp only [drop, Option.bind_eq_bind, Option.bind_eq_some_iff] at r
  obtain ⟨⟨h1, dead⟩, hr, r⟩ := r
  obtain ⟨g1, hg, w1, hd⟩ := release_within a s hp hr
  cases dead with
  | false => simp at r; subst r; exact ⟨g1, by simp [drop, hg], w1⟩
  | true =>
    simp only [ite_true] at r
    obtain ⟨g', hg', w2⟩ := sweep_within _ w1.part w1.sees (by simpa using hd) r
    exact ⟨g', by simp [drop, hg, s.next, hg'], w1.trans w2⟩

theorem dropSlots_within : ∀ (ss : List Slot) {h g}, Part M I h → Sees M I h g →
    (∀ q ∈ targets ss, M q ∨ I q) → dropSlots h ss = some h' →
    ∃ g', dropSlots g ss = some g' ∧ Stays M I h g h' g'
  | [], _, g, a, s, _, r => by cases r; exact ⟨g, rfl, .refl a s⟩
  | .ref p :: ss, h, g, a, s, ht, r => by
    simp only [dropSlots, Option.bind_eq_bind, Option.bind_eq_some_iff] at r
    obtain ⟨h1, hr, r⟩ := r
    obtain ⟨g1, hg, w1⟩ := drop_within a s (ht p (by simp)) hr
    obtain ⟨g', hg', w2⟩ := dropSlots_within ss w1.part w1.sees
      (fun q hq => ht q (mem_targets.mpr (.inr hq))) r
    exact ⟨g', by simp [dropSlots, hg, hg'], w1.trans w2⟩
  | .junk :: _, _, _, _, _, _, r => by simp [dropSlots] at r
  | .word :: ss, _, _, a, s, ht, r => by simp only [dropSlots] at r ⊢; exact dropSlots_within ss a s ht r
  | .hole :: ss, _, _, a, s, ht, r => by simp only [dropSlots] at r ⊢; exact dropSlots_within ss a s ht r

theorem dupSlots_within : ∀ (ss : List Slot) {h g}, Part M I h → Sees M I h g →
    (∀ q ∈ targets ss, M q ∨ I q) → dupSlots h ss = some h' →
    ∃ g', dupSlots g ss = some g' ∧ Stays M I h g h' g'
  | [], _, g, a, s, _, r => by cases r; exact ⟨g, rfl, .refl a s⟩
  | .ref p :: ss, h, g, a, s, ht, r => by
    simp only [dupSlots, Option.bind_eq_bind, Option.bind_eq_some_iff] at r
    obtain ⟨h1, hr, r⟩ := r
    obtain ⟨g1, hg, w1⟩ := dup_within a s (ht p (by simp)) hr
    obtain ⟨g', hg', w2⟩ := dupSlots_within ss w1.part w1.sees
      (fun q hq => ht q (mem_targets.mpr (.inr hq))) r
    exact ⟨g', by simp [dupSlots, hg, hg'], w1.trans w2⟩
  | .junk :: _, _, _, _, _, _, r => by simp [dupSlots] at r
  | .word :: _, _, _, _, _, _, r => by simp [dupSlots] at r
  | .hole :: _, _, _, _, _, _, r => by simp [dupSlots] at r

theorem split_targets {mask : Nat} (ht : ∀ q ∈ targets ss, M q ∨ I q) :
    (∀ q ∈ targets (split mask ss).1, M q ∨ I q) ∧ ∀ q ∈ targets (split mask ss).2, M q ∨ I q := by
  constructor <;> intro q hq <;> refine ht q (List.count_pos_iff.mp ?_) <;>
    (have := List.count_pos_iff.mpr hq; have := split_count (q := q) mask ss; omega)

theorem reclaim_within {mask : Nat} (a : Part M I h) (s : Sees M I h g) (hp : M p)
    (ht : ∀ q ∈ targets ss, M q ∨ I q) (r : reclaim h p ss mask = some h') :
    ∃ g', reclaim g p ss mask = some g' ∧ Stays M I h g h' g' := by
  have w0 := put_within (c := some ⟨.counted 1, emptied ss⟩) a s hp
    (by intro d hd; cases hd; simp [emptied_targets])
  obtain ⟨g', hg, w1⟩ := dropSlots_within _ w0.part w0.sees (split_targets ht).2 r
  exact ⟨g', hg, w0.trans w1⟩

theorem reuse_within {mask : Nat} {t} (a : Part M I h) (s : Sees M I h g) (hp : M p ∨ I p)
    (r : reuse h p mask = some (h', t)) :
    ∃ g', reuse g p mask = some (g', t) ∧ Stays M I h g h' g' ∧ ∀ q ∈ t, q = p ∧ M p := by
  simp only [reuse, s.cells p hp] at r ⊢
  split at r
  · cases r
  · next ss hc =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at r
    obtain ⟨h1, hr, rfl, rfl⟩ := r
    obtain ⟨g', hg, w⟩ := reclaim_within a s (a.mine hp hc) (a.targets hp hc) hr
    exact ⟨g', by simp [hg], w, by simpa using a.mine hp hc⟩
  · next k ss _ hc =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq, releaseShared] at r
    obtain ⟨h1, hd, h2, ⟨⟨h3, dead⟩, hr, r⟩, rfl, rfl⟩ := r
    obtain ⟨g1, hg, w1⟩ := dupSlots_within _ a s (split_targets (a.targets hp hc)).1 hd
    obtain ⟨g2, hg2, w2, _⟩ := release_within w1.part w1.sees hp hr
    cases dead <;> simp at r
    subst r
    exact ⟨g2, by simp [hg, releaseShared, hg2], w1.trans w2, by simp⟩

theorem reuseExcl_within {mask : Nat} (a : Part M I h) (s : Sees M I h g) (hp : M p ∨ I p)
    (r : reuseExcl h p mask = some h') :
    ∃ g', reuseExcl g p mask = some g' ∧ Stays M I h g h' g' ∧ M p := by
  simp only [reuseExcl, s.cells p hp] at r ⊢
  split at r
  · next ss hc =>
    obtain ⟨g', hg, w⟩ := reclaim_within a s (a.mine hp hc) (a.targets hp hc) r
    exact ⟨g', hg, w, a.mine hp hc⟩
  · cases r

theorem dropMoved_within {mask : Nat} (a : Part M I h) (s : Sees M I h g) (hp : M p ∨ I p)
    (r : dropMoved h p mask = some h') :
    ∃ g', dropMoved g p mask = some g' ∧ Stays M I h g h' g' := by
  simp only [dropMoved, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at r
  obtain ⟨⟨h1, t⟩, hr, rfl⟩ := r
  obtain ⟨g1, hg, w1, ht⟩ := reuse_within a s hp hr
  cases t with
  | none => exact ⟨g1, by simp [dropMoved, hg], by simpa using w1⟩
  | some q =>
    have w2 := put_within (c := none) w1.part w1.sees (ht q (by simp)).2 (by simp)
    exact ⟨_, by simp only [dropMoved, hg]; rfl, by simpa using w1.trans w2⟩

theorem allocAt_within (a : Part M I h) (s : Sees M I h g) (hp : M p ∨ I p)
    (ht : ∀ q ∈ targets ss, M q ∨ I q) (r : allocAt h p ss = some h') :
    ∃ g', allocAt g p ss = some g' ∧ Stays M I h g h' g' ∧ M p := by
  simp only [allocAt, s.cells p hp] at r ⊢
  split at r
  · next old hc =>
    split at r <;> cases r
    next he =>
    exact ⟨_, by rw [ite_eq_left he], put_within a s (a.mine hp hc) (by rintro d ⟨⟩; exact ht), a.mine hp hc⟩
  · cases r

theorem fill_within {i : Nat} {v : Addr} (a : Part M I h) (s : Sees M I h g) (hp : M p) (hv : M v ∨ I v)
    (r : fill h p i v = some h') : ∃ g', fill g p i v = some g' ∧ Stays M I h g h' g' := by
  simp only [fill, s.cells p (.inl hp)] at r ⊢
  split at r
  · next k ss hc =>
    split at r <;> cases r
    next he =>
    refine ⟨_, by rw [ite_eq_left he], put_within a s hp ?_⟩
    rintro d ⟨⟩ q hq
    obtain ⟨t, ht, hq⟩ := List.mem_filterMap.mp hq
    rcases List.mem_or_eq_of_mem_set ht with ht | rfl
    · exact a.closed p _ hp hc q (List.mem_filterMap.mpr ⟨t, ht, hq⟩)
    · cases hq; exact hv
  · cases r

/-- A new cell joins the part. -/
theorem alloc_within (a : Part M I h) (s : Sees M I h g) (new : ¬ I h.next)
    (ht : ∀ q ∈ targets ss, M q ∨ I q) :
    let M' := fun q => q = h.next ∨ M q
    Part M' I (alloc h k ss) ∧ Sees M' I (alloc h k ss) (alloc g k ss) ∧
      ∀ q, ¬ M' q → (alloc h k ss).cells q = h.cells q := by
  have other : ∀ q, q ≠ h.next → (alloc h k ss).cells q = h.cells q := fun q hq => by simp [alloc, hq]
  have lent : ∀ q, I q → q ≠ h.next := fun q hq e => new (e ▸ hq)
  refine ⟨⟨fun q hq => ?_, fun q d hq => ?_, fun q d hq hd => ?_⟩, ⟨by simp [alloc, s.next], fun q hq => ?_⟩,
    fun q hq => other q fun e => hq (.inl e)⟩
  · have ⟨h1, h2⟩ := a.lent q hq
    exact ⟨fun hm => hm.elim (lent q hq) h1, by simpa only [Immortal, other q (lent q hq)] using h2⟩
  · rw [other q (lent q hq)]; exact a.deep q d hq
  · rcases alloc_get hd with ⟨_, rfl⟩ | ⟨ne, hd⟩
    · exact fun q hq => (ht q hq).imp .inr id
    · exact fun r hr => (a.closed q d (hq.resolve_left ne) hd r hr).imp .inr id
  · by_cases e : q = h.next
    · simp [alloc, e, s.next]
    · have := s.cells q (hq.imp (·.resolve_left e) id)
      simp [alloc, e, s.next, this]

/-- **A call stays in its part.** A legal call that is no return, and fills no cell outside `M`,
    changes only cells of `M` and the one it makes, hands back references into the part, and does the
    same in every heap `g` with the same part. -/
theorem step_within {st st' : State} {op : Op} (nl : op ≠ .leave) (a : Part M I st.heap)
    (s : Sees M I st.heap g) (new : ¬ I st.heap.next) (hr : ∀ p ∈ st.roots, M p ∨ I p)
    (hf : ∀ head path i v, op = .fill head path i v → M (path.getLastD head))
    (hl : legal st op = true) (r : step st op = some st') :
    let M' := fun q => (q = st.heap.next ∧ (placed st op).isSome) ∨ M q
    Part M' I st'.heap ∧ (∀ p ∈ st'.roots, M' p ∨ I p) ∧
      (∀ q, ¬ M' q → st'.heap.cells q = st.heap.cells q) ∧
      ∃ g', step { st with heap := g } op = some { st' with heap := g' } ∧ Sees M' I st'.heap g' := by
  obtain ⟨h, rs, ds⟩ := st
  dsimp only at a s new hr
  have mem : ∀ {p}, rs.contains p = true → M p ∨ I p := fun hp => hr _ (by simpa using hp)
  have sub : ∀ {ts q}, q ∈ without rs ts → M q ∨ I q := fun {ts q} hq => hr q (by
    have := List.count_pos_iff.mpr hq; rw [count_without] at this
    exact List.count_pos_iff.mp (by omega))
  have less : ∀ {p q}, q ∈ rs.erase p → M q ∨ I q := fun hq => hr _ (List.mem_of_mem_erase hq)
  have build : ∀ {c : Count} {k ss}, fields ⟨h, rs, ds⟩ k ss = true →
      Part (fun q => q = h.next ∨ M q) I (alloc h c ss) ∧
      (∀ p ∈ h.next :: without rs (targets ss), (p = h.next ∨ M p) ∨ I p) ∧
      (∀ q, ¬ (q = h.next ∨ M q) → (alloc h c ss).cells q = h.cells q) ∧
      Sees (fun q => q = h.next ∨ M q) I (alloc h c ss) (alloc g c ss) := by
    intro c k ss hk
    have ht : ∀ q ∈ targets ss, M q ∨ I q := fun q hq => hr q (List.count_pos_iff.mp (by
      have := (fields_ok hk).2.2 q
      rw [List.count_append] at this
      have := List.count_pos_iff.mpr hq
      dsimp only at *; omega))
    obtain ⟨a1, s1, w1⟩ := alloc_within (k := c) a s new ht
    exact ⟨a1, fun p hp => (List.mem_cons.mp hp).elim (.inl ∘ .inl) fun hp => (sub hp).imp .inr id, w1, s1⟩
  /- A call that makes no cell. -/
  have keep : ∀ {h' g' rs' ds'}, placed ⟨h, rs, ds⟩ op = none → Stays M I h g h' g' →
      st' = ⟨h', rs', ds'⟩ → (∀ p ∈ rs', M p ∨ I p) →
      step ⟨g, rs, ds⟩ op = some ⟨g', rs', ds'⟩ →
      let M' := fun q => (q = h.next ∧ (placed ⟨h, rs, ds⟩ op).isSome) ∨ M q
      Part M' I st'.heap ∧ (∀ p ∈ st'.roots, M' p ∨ I p) ∧ (∀ q, ¬ M' q → st'.heap.cells q = h.cells q) ∧
        ∃ g', step ⟨g, rs, ds⟩ op = some { st' with heap := g' } ∧ Sees M' I st'.heap g' := by
    intro h' g' rs' ds' hn w e hr' hs
    subst e
    simp only [hn, Option.isSome_none, Bool.false_eq_true, and_false, false_or]
    exact ⟨w.part, hr', w.writes, g', hs, w.sees⟩
  have eqs : ∀ {p}, M p ∨ I p → slotsOf g p = slotsOf h p := fun hp => by simp only [slotsOf, s.cells _ hp]
  have ofSlots : ∀ {p q}, M p ∨ I p → q ∈ targets (slotsOf h p) → M q ∨ I q := by
    intro p q hp hq
    cases hc : h.cells p with
    | none => simp [slotsOf, hc, targets] at hq
    | some c => exact a.targets hp hc q (by simpa [slotsOf, hc] using hq)
  cases op with
  | alloc ss | static ss | frame ss =>
    cases r
    obtain ⟨a1, r1, w1, s1⟩ := build hl
    simp only [placed, Option.isSome_some, and_true]
    exact ⟨a1, r1, w1, _, by simp only [step, s.next, State.scope], s1⟩
  | result d ss =>
    cases r
    simp only [legal, Bool.and_eq_true] at hl
    obtain ⟨a1, r1, w1, s1⟩ := build hl.2
    simp only [placed, Option.isSome_some, and_true]
    exact ⟨a1, r1, w1, _, by simp only [step, s.next], s1⟩
  | dup p =>
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at r
    obtain ⟨h1, hd, rfl⟩ := r
    obtain ⟨g1, hg, w⟩ := dup_within a s (mem hl) hd
    exact keep rfl w rfl (fun q hq => (List.mem_cons.mp hq).elim (· ▸ mem hl) (hr q)) (by simp [step, hg])
  | read p i =>
    simp only [legal, Bool.and_eq_true] at hl
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at r
    obtain ⟨q, ⟨t, ht, hq⟩, h1, hd, rfl⟩ := r
    have hq' := ofSlots (mem hl.1) (List.mem_filterMap.mpr ⟨t, List.mem_of_getElem? ht, hq⟩)
    obtain ⟨g1, hg, w⟩ := dup_within a s hq' hd
    exact keep rfl w rfl (fun r hr' => (List.mem_cons.mp hr').elim (· ▸ hq') (hr r))
      (by simp [step, eqs (mem hl.1), ht, hq, hg])
  | drop p =>
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at r
    obtain ⟨h1, hd, rfl⟩ := r
    obtain ⟨g1, hg, w⟩ := drop_within a s (mem hl) hd
    exact keep rfl w rfl (fun q hq => less hq) (by simp [step, hg])
  | dropMoved p mask =>
    simp only [legal, Bool.and_eq_true] at hl
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at r
    obtain ⟨h1, hd, rfl⟩ := r
    obtain ⟨g1, hg, w⟩ := dropMoved_within a s (mem hl.1) hd
    exact keep rfl w rfl (fun q hq => (List.mem_append.mp hq).elim
      ((split_targets fun q hq => ofSlots (mem hl.1) hq).1 q) less) (by simp [step, hg, eqs (mem hl.1)])
  | reuse p mask =>
    simp only [legal, Bool.and_eq_true] at hl
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at r
    obtain ⟨⟨h1, t⟩, hd, rfl⟩ := r
    obtain ⟨g1, hg, w, ht⟩ := reuse_within a s (mem hl.1) hd
    refine keep rfl w rfl (fun q hq => ?_) (by simp [step, hg, eqs (mem hl.1)])
    rcases List.mem_append.mp hq with hq | hq
    · have := ht q (by simpa using hq); exact .inl (this.1 ▸ this.2)
    · exact (List.mem_append.mp hq).elim ((split_targets fun q hq => ofSlots (mem hl.1) hq).1 q) less
  | reuseExcl p mask =>
    simp only [legal, Bool.and_eq_true] at hl
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at r
    obtain ⟨h1, hd, rfl⟩ := r
    obtain ⟨g1, hg, w, hp⟩ := reuseExcl_within a s (mem hl.1.1) hd
    refine keep rfl w rfl (fun q hq => ?_) (by simp [step, hg, eqs (mem hl.1.1)])
    rcases List.mem_cons.mp hq with rfl | hq
    · exact .inl hp
    · exact (List.mem_append.mp hq).elim ((split_targets fun q hq => ofSlots (mem hl.1.1) hq).1 q) less
  | allocAt p ss =>
    simp only [legal, Bool.and_eq_true] at hl
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at r
    obtain ⟨h1, hd, rfl⟩ := r
    have ht : ∀ q ∈ targets ss, M q ∨ I q := fun q hq => less (p := p) (List.count_pos_iff.mp (by
      have := (fields_ok hl.1.1.1.1).2.2 q
      rw [List.count_append] at this
      have := List.count_pos_iff.mpr hq
      dsimp only at *; omega))
    obtain ⟨g1, hg, w, hp⟩ := allocAt_within a s (mem hl.1.1.1.2) ht hd
    refine keep rfl w rfl (fun q hq => ?_) (by simp [step, hg])
    rcases List.mem_cons.mp hq with rfl | hq
    · exact .inl hp
    · refine less (p := p) (List.count_pos_iff.mp ?_)
      have := List.count_pos_iff.mpr hq; rw [count_without] at this; omega
  | fill head path i v =>
    simp only [legal, Bool.and_eq_true] at hl
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at r
    obtain ⟨h1, hd, rfl⟩ := r
    have hv : M v ∨ I v := hr v (List.count_pos_iff.mp (by
      have := (fields_ok hl.1.2).2.2 v
      simp only [targets, List.filterMap_cons, Slot.target, List.filterMap_nil,
        List.cons_append, List.nil_append, List.count_cons_self] at this; omega))
    obtain ⟨g1, hg, w⟩ := fill_within a s (hf head path i v rfl) hv hd
    exact keep rfl w rfl (fun q hq => less hq) (by simp only [step, hg]; rfl)
  | enter ds' => cases r; exact keep rfl (.refl a s) rfl hr rfl
  | leave => exact absurd rfl nl

end Fixed.Memory.Runtime
