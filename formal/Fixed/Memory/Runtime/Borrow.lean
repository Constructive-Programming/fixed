import Fixed.Memory.Runtime.Lanes
import Fixed.Parallel
import Fixed.Divergence

/- A function that only reads a tree, with calls of itself one after another and operations between them that may
   abort (spec/memory_management.md Rules PR8.1 and PR8.2). Its counted code is written once and read twice, on the
   heap of `Model.lean`: `owned`, where the function owns the parameter and ends each cell as it reads it, and `lent`,
   where it borrows the parameter and its caller drops the value afterwards. `same_end`: both end alike. `same_heap`:
   they leave the same heap, cell for cell. `lent_safe`: the borrowed code reads no freed cell. None of these asks
   where the value lies; `frame_deep` and `frame_free` say what is special about a frame.

   `lent` makes no call of the runtime. The second part (`Does`) is about code that borrows and also builds, drops and
   rebuilds cells of its own, and that shares parts of what it borrows.

   This is about the model. Which functions `Consume.scala` finds to be readers, and where `Rc.scala` places a count,
   are not in it. -/
namespace Fixed.Memory.Runtime.Borrow

/-! ## One code, two readings -/

/-- A function's body from some point on. A variable is a number: 0 is the parameter, and each `load` binds the
    references of the cell it reads to the next ones. `A`: the other arguments of a call, the function called among
    them, so several functions may call each other. `D`: what a cell holds besides references, its variant and its
    scalars. `V`, `E`: values, and the payloads of aborts. A step after a `load` or a `call` may depend on all of these,
    so a checked operation is a choice between `fail` and what follows. `ends`, `dup` and `drop` are the counts that
    owning code makes. -/
inductive Walk (A D V E : Type) where
  | ret (v : V)
  | fail (e : E)
  | load (x : Nat) (k : D → Walk A D V E)
  | call (x : Nat) (a : A) (k : V → Walk A D V E)
  /-- `fx_drop_moved`: the end of the cell `x`, the fields that the mask names taken over. -/
  | ends (x mask : Nat) (k : Walk A D V E)
  | dup (x : Nat) (k : Walk A D V E)
  | drop (x : Nat) (k : Walk A D V E)

inductive End (V E : Type) where
  | value (v : V)
  | abort (e : E)
  /-- The fuel is used up. A run that ends so for every fuel diverges. -/
  | timeout
  /-- A freed cell was touched. -/
  | freed
  /-- A reference was given up that the function does not own, or a field was moved that is none. -/
  | unowned
  /-- A variable that no `load` bound: no question of memory. -/
  | unbound
  deriving DecidableEq, Repr

/-- The run was not refused. -/
def End.ran : End V E → Bool
  | .value _ | .abort _ | .timeout => true
  | _ => false

/-- The run is over, and memory with it: it returned or aborted. -/
def End.over : End V E → Bool
  | .value _ | .abort _ => true
  | _ => false

variable {A D V E : Type}

/-- Borrowed code: every count is left out. The heap is only read. -/
def lentIn (data : Addr → D) (h : Heap) (call : A → Addr → End V E) : Walk A D V E → List Addr → End V E
  | .ret v, _ => .value v
  | .fail e, _ => .abort e
  | .load x k, env => match env[x]? with
    | none => .unbound
    | some p => match h.cells p with
      | none => .freed
      | some c => lentIn data h call (k (data p)) (env ++ targets c.slots)
  | .call x a k, env => match env[x]? with
    | none => .unbound
    | some p => match call a p with
      | .value v => lentIn data h call (k v) env
      | e => e
  | .ends _ _ k, env | .dup _ k, env | .drop _ k, env => lentIn data h call k env

/-- `lent n a p`: the borrowed code of the function `fn a`, given `p`, in at most `n` nested calls. -/
def lent (fn : A → Walk A D V E) (data : Addr → D) (h : Heap) : Nat → A → Addr → End V E
  | 0, _, _ => .timeout
  | n + 1, a, p => lentIn data h (lent fn data h n) (fn a) [p]

def dropAll : Heap → List Addr → Option Heap
  | h, [] => some h
  | h, p :: ps => (drop h p).bind (dropAll · ps)

/-- The way out, by a return or by an abort: what is still owned is dropped. -/
def finish (r : End V E) (h : Heap) (own : List Addr) : End V E × Heap :=
  match dropAll h own with
  | some h' => (r, h')
  | none => (.freed, h)

/-- Owning code: it owns the references `own` and gives one up at each call and at each end of a cell. -/
def ownedIn (data : Addr → D) (call : A → Addr → Heap → End V E × Heap) :
    Walk A D V E → List Addr → Heap → List Addr → End V E × Heap
  | .ret v, _, h, own => finish (.value v) h own
  | .fail e, _, h, own => finish (.abort e) h own
  | .load x k, env, h, own => match env[x]? with
    | none => (.unbound, h)
    | some p => match h.cells p with
      | none => (.freed, h)
      | some c => ownedIn data call (k (data p)) (env ++ targets c.slots) h own
  | .call x a k, env, h, own => match env[x]? with
    | none => (.unbound, h)
    | some p =>
      if p ∈ own then match call a p h with
        | (.value v, h') => ownedIn data call (k v) env h' (own.erase p)
        | (.abort e, h') => finish (.abort e) h' (own.erase p)
        | r => r
      else (.unowned, h)
  | .ends x mask k, env, h, own => match env[x]? with
    | none => (.unbound, h)
    | some p =>
      if p ∈ own ∧ movable h p mask = true then match dropMoved h p mask with
        | some h' => ownedIn data call k env h' (targets (split mask (slotsOf h p)).1 ++ own.erase p)
        | none => (.freed, h)
      else (.unowned, h)
  | .dup x k, env, h, own => match env[x]? with
    | none => (.unbound, h)
    | some p => match dup h p with
      | some h' => ownedIn data call k env h' (p :: own)
      | none => (.freed, h)
  | .drop x k, env, h, own => match env[x]? with
    | none => (.unbound, h)
    | some p =>
      if p ∈ own then match drop h p with
        | some h' => ownedIn data call k env h' (own.erase p)
        | none => (.freed, h)
      else (.unowned, h)

/-- `owned n a p h`: how the owning code of `fn a` ends, given the reference `p`, and the heap it leaves. -/
def owned (fn : A → Walk A D V E) (data : Addr → D) : Nat → A → Addr → Heap → End V E × Heap
  | 0, _, _, h => (.timeout, h)
  | n + 1, a, p, h => ownedIn data (owned fn data n) (fn a) [p] h [p]

/-! ## What the counts leave of the heap

   No rule of ownership is needed here: whatever the counts are, a cell that is still there holds what it held, and
   a static or a frame cell stays as it is. -/

variable {h h' g h0 h1 h2 : Heap} {p q r head : Addr} {rs rest own env : List Addr} {ss : List Slot} {mask n : Nat}

/-- Fewer cells and other counts, and no immortal cell touched. -/
structure Less (h h' : Heap) : Prop extends Shrinks h h' where
  immortal : ∀ q c, h.cells q = some c → c.count.kind ≠ .heap → h'.cells q = some c

theorem Less.refl (h : Heap) : Less h h := ⟨.refl h, fun _ _ hc _ => hc⟩

theorem Less.trans (a : Less h g) (b : Less g h') : Less h h' :=
  ⟨a.toShrinks.trans b.toShrinks, fun q c hc hk => b.immortal q c (a.immortal q c hc hk) hk⟩

/-- The cells that wait for their end were counted. -/
def Waits (h : Heap) (pending : List Addr) : Prop :=
  ∀ p ∈ pending, ∀ c, h.cells p = some c → c.count.kind = .heap

theorem Waits.less (w : Waits h rs) (l : Less h h') : Waits h' rs := fun p hp c hc =>
  have ⟨d, hd, _, hk⟩ := l.cells p c hc
  hk.trans (w p hp d hd)

theorem put_count_less (hp : h.cells p = some ⟨.counted n, ss⟩) : Less h (h.put p (some ⟨.counted m, ss⟩)) :=
  ⟨(put_count_shape hp).shrinks, fun q c hc hk => by
    rw [put_other]; exact hc
    rintro rfl; rw [hp] at hc; cases hc; exact hk rfl⟩

theorem put_none_less {c : Cell} (hp : h.cells p = some c) (hk : c.count.kind = .heap) : Less h (h.put p none) :=
  ⟨put_none_shrinks, fun q d hd hn => by
    rw [put_other]; exact hd
    rintro rfl; rw [hp] at hd; cases hd; exact hn hk⟩

theorem dup_less (r : dup h p = some h') : Less h h' := by
  unfold dup at r
  split at r <;> cases r
  · next hp => exact put_count_less hp
  · exact .refl h

theorem release_less {dead : Bool} (r : release h p = some (h', dead)) :
    Less h h' ∧ (dead = true → Waits h' [p]) := by
  unfold release at r
  split at r <;> cases r
  · next hp =>
    refine ⟨put_count_less hp, fun _ q hq c hc => ?_⟩
    simp at hq; subst hq; rw [put_same] at hc; cases hc; rfl
  · exact ⟨.refl h, by simp⟩

theorem releaseSlots_less : ∀ (ss : List Slot) {h pending pending'}, releaseSlots h ss pending = some (h', pending') →
    Waits h pending → Less h h' ∧ Waits h' pending'
  | [], _, _, _, r, w => by cases r; exact ⟨.refl _, w⟩
  | .ref p :: ss, h, pending, _, r, w => by
    simp only [releaseSlots, Option.bind_eq_bind, Option.bind_eq_some_iff] at r
    obtain ⟨⟨h1, dead⟩, r1, r2⟩ := r
    obtain ⟨l1, w1⟩ := release_less r1
    obtain ⟨l2, w2⟩ := releaseSlots_less ss r2 (by
      cases dead with
      | false => exact w.less l1
      | true => exact fun q hq => (List.mem_cons.mp hq).elim (fun e => w1 rfl q (by simp [e])) (w.less l1 q))
    exact ⟨l1.trans l2, w2⟩
  | .junk :: _, _, _, _, r, _ => by cases r
  | .word :: ss, _, _, _, r, w => releaseSlots_less ss (by simpa [releaseSlots] using r) w
  | .hole :: ss, _, _, _, r, w => releaseSlots_less ss (by simpa [releaseSlots] using r) w

theorem sweep_less : ∀ (fuel : Nat) {h pending}, sweep fuel h pending = some h' → Waits h pending → Less h h'
  | fuel, _, [], r, _ => by cases fuel <;> (cases r; exact .refl _)
  | 0, _, _ :: _, r, _ => by cases r
  | fuel + 1, h, p :: pending, r, w => by
    simp only [sweep] at r
    split at r
    · cases r
    · next c hc =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at r
      obtain ⟨⟨h1, w1⟩, r1, r2⟩ := r
      have l0 := put_none_less hc (w p (by simp) c hc)
      obtain ⟨l1, w2⟩ := releaseSlots_less _ r1 (Waits.less (fun q hq => w q (by simp [hq])) l0)
      exact (l0.trans l1).trans (sweep_less fuel r2 w2)

theorem drop_less (r : drop h p = some h') : Less h h' := by
  simp only [drop, Option.bind_eq_bind, Option.bind_eq_some_iff] at r
  obtain ⟨⟨h1, dead⟩, r1, r2⟩ := r
  obtain ⟨l1, w1⟩ := release_less r1
  cases dead with
  | false => cases r2; exact l1
  | true => exact l1.trans (sweep_less _ r2 (w1 rfl))

theorem dropSlots_less : ∀ (ss : List Slot) {h}, dropSlots h ss = some h' → Less h h'
  | [], _, r => by cases r; exact .refl _
  | .ref p :: ss, h, r => by
    simp only [dropSlots, Option.bind_eq_bind, Option.bind_eq_some_iff] at r
    obtain ⟨h1, r1, r2⟩ := r
    exact (drop_less r1).trans (dropSlots_less ss r2)
  | .junk :: _, _, r => by cases r
  | .word :: ss, _, r => dropSlots_less ss (by simpa [dropSlots] using r)
  | .hole :: ss, _, r => dropSlots_less ss (by simpa [dropSlots] using r)

theorem dupSlots_less : ∀ (ss : List Slot) {h}, dupSlots h ss = some h' → Less h h'
  | [], _, r => by cases r; exact .refl _
  | .ref p :: ss, h, r => by
    simp only [dupSlots, Option.bind_eq_bind, Option.bind_eq_some_iff] at r
    obtain ⟨h1, r1, r2⟩ := r
    exact (dup_less r1).trans (dupSlots_less ss r2)
  | .junk :: _, _, r => by cases r
  | .word :: _, _, r => by cases r
  | .hole :: _, _, r => by cases r

/-- All cells but `p`, a counted one, as in `Less`. -/
structure But (p : Addr) (h h' : Heap) : Prop where
  next : h'.next = h.next
  cells : ∀ q c', q ≠ p → h'.cells q = some c' → ∃ c, h.cells q = some c ∧ c'.slots = c.slots ∧
    c'.count.kind = c.count.kind
  immortal : ∀ q c, h.cells q = some c → c.count.kind ≠ .heap → h'.cells q = some c

theorem reclaim_except (hp : h.cells p = some ⟨.counted 1, ss⟩) (r : reclaim h p ss mask = some h') :
    But p h h' := by
  have l := dropSlots_less _ r
  refine ⟨l.next, fun q c' ne hq => ?_, fun q c hc hk => l.immortal q c ?_ hk⟩
  · obtain ⟨c, hc, hs⟩ := l.cells q c' hq
    exact ⟨c, by rwa [put_other ne] at hc, hs⟩
  · rw [put_other]; exact hc
    rintro rfl; rw [hp] at hc; cases hc; exact hk rfl

/-- `fx_reuse_moved`: no token, and all cells as they were; or `p` is the token, and all others are. -/
theorem reuse_less {t : Option Addr} (r : reuse h p mask = some (h', t)) :
    (t = none ∧ Less h h') ∨ (t = some p ∧ (∃ ss, h.cells p = some ⟨.counted 1, ss⟩) ∧ But p h h') := by
  unfold reuse at r
  split at r
  · cases r
  · next ss hp =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at r
    obtain ⟨h1, r1, rfl, rfl⟩ := r
    exact .inr ⟨rfl, ⟨ss, hp⟩, reclaim_except hp r1⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at r
    obtain ⟨h1, r1, h2, r2, rfl, rfl⟩ := r
    refine .inl ⟨rfl, (dupSlots_less _ r1).trans ?_⟩
    simp only [releaseShared, Option.bind_eq_bind, Option.bind_eq_some_iff] at r2
    obtain ⟨⟨h3, dead⟩, r3, r4⟩ := r2
    split at r4 <;> cases r4
    exact (release_less r3).1

theorem dropMoved_less (r : dropMoved h p mask = some h') : Less h h' := by
  simp only [dropMoved, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at r
  obtain ⟨⟨h1, t⟩, r1, rfl⟩ := r
  rcases reuse_less r1 with ⟨rfl, l⟩ | ⟨rfl, ⟨ss, hp⟩, l⟩
  · simpa using l
  · refine ⟨⟨l.next, fun q c' hq => ?_⟩, fun q c hc hk => ?_⟩
    · by_cases e : q = p
      · subst e; simp [put_same] at hq
      · exact l.cells q c' e (by simpa [put_other e] using hq)
    · have e : q ≠ p := by rintro rfl; rw [hp] at hc; cases hc; exact hk rfl
      simpa [put_other e] using l.immortal q c hc hk

theorem dropAll_less : ∀ (ps : List Addr) {h}, dropAll h ps = some h' → Less h h'
  | [], _, r => by cases r; exact .refl _
  | p :: ps, h, r => by
    obtain ⟨h1, r1, r2⟩ := Option.bind_eq_some_iff.mp r
    exact (drop_less r1).trans (dropAll_less ps r2)

/-! ## The same outcome -/

variable {fn : A → Walk A D V E} {data : Addr → D} {a : A}

/-- What relates the end of owning code to that of the borrowed code, which reads the heap `h0`. -/
def Alike (h0 : Heap) (r : End V E × Heap) (l : End V E) : Prop :=
  r.1.ran = true → l = r.1 ∧ (r.1.over = true → Less h0 r.2)

theorem finish_alike {e : End V E} (l : Less h0 h) : Alike h0 (finish e h own) e := by
  unfold finish Alike
  split
  · next h' r => exact fun _ => ⟨rfl, fun _ => l.trans (dropAll_less _ r)⟩
  · simp [End.ran]

theorem ownedIn_alike {co : A → Addr → Heap → End V E × Heap} {cl : A → Addr → End V E}
    (hc : ∀ a p h, Less h0 h → Alike h0 (co a p h) (cl a p)) :
    ∀ (w : Walk A D V E) (env : List Addr) (h : Heap) (own : List Addr), Less h0 h →
      Alike h0 (ownedIn data co w env h own) (lentIn data h0 cl w env) := by
  intro w
  induction w with
  | ret v => exact fun _ _ _ l => finish_alike l
  | fail e => exact fun _ _ _ l => finish_alike l
  | load x k ih =>
    intro env h own l
    simp only [ownedIn, lentIn]
    cases env[x]? with
    | none => simp [Alike, End.ran]
    | some p =>
      cases hp : h.cells p with
      | none => simp [Alike, hp, End.ran]
      | some c =>
        obtain ⟨d, hd, hs, _⟩ := l.cells p c hp
        simp only [hp, hd, hs]
        exact ih _ _ _ _ l
  | call x a k ih =>
    intro env h own l
    simp only [ownedIn, lentIn]
    cases env[x]? with
    | none => simp [Alike, End.ran]
    | some p =>
      dsimp only
      split
      · have := hc a p h l
        generalize co a p h = r at this
        obtain ⟨e, h'⟩ := r
        cases e with
        | value v => obtain ⟨e, l'⟩ := this rfl; rw [e]; exact ih v _ _ _ (l' rfl)
        | abort e => obtain ⟨e, l'⟩ := this rfl; rw [e]; exact finish_alike (l' rfl)
        | timeout => obtain ⟨e, _⟩ := this rfl; rw [e]; exact fun _ => ⟨rfl, by simp [End.over]⟩
        | _ => simp [Alike, End.ran]
      · simp [Alike, End.ran]
  | ends x mask k ih =>
    intro env h own l
    simp only [ownedIn, lentIn]
    cases env[x]? with
    | none => simp [Alike, End.ran]
    | some p =>
      dsimp only
      split
      · cases r : dropMoved h p mask with
        | none => simp [Alike, End.ran]
        | some h' => exact ih _ _ _ (l.trans (dropMoved_less r))
      · simp [Alike, End.ran]
  | dup x k ih =>
    intro env h own l
    simp only [ownedIn, lentIn]
    cases env[x]? with
    | none => simp [Alike, End.ran]
    | some p =>
      cases r : dup h p with
      | none => simp [Alike, r, End.ran]
      | some h' => simpa only [r] using ih _ _ _ (l.trans (dup_less r))
  | drop x k ih =>
    intro env h own l
    simp only [ownedIn, lentIn]
    cases env[x]? with
    | none => simp [Alike, End.ran]
    | some p =>
      dsimp only
      split
      · cases r : drop h p with
        | none => simp [Alike, End.ran]
        | some h' => exact ih _ _ _ (l.trans (drop_less r))
      · simp [Alike, End.ran]

theorem owned_alike : ∀ (n : Nat) (a : A) (p : Addr) (h : Heap), Less h0 h →
    Alike h0 (owned fn data n a p h) (lent fn data h0 n a p)
  | 0, _, _, _, _ => fun _ => ⟨rfl, by simp [owned, End.over]⟩
  | n + 1, _, _, _, l => ownedIn_alike (owned_alike n) _ _ _ _ l

/-- **The same end.** Wherever the counts of the owning code are placed, if its run is not refused, the borrowed code
    ends as it does with the same fuel: with the same value, the same abort, which is the first one, or not yet.
    Nothing is asked of the heap, nor of where the value lies. -/
theorem same_end (ran : (owned fn data n a p h).1.ran = true) :
    lent fn data h n a p = (owned fn data n a p h).1 := (owned_alike n a p h (.refl h) ran).1

/-- **Both diverge or neither does.** -/
theorem same_divergence (ran : ∀ n, (owned fn data n a p h).1.ran = true) :
    (∀ n, (owned fn data n a p h).1 = .timeout) ↔ ∀ n, lent fn data h n a p = .timeout :=
  forall_congr' fun n => by rw [same_end (ran n)]

/-! ## Memory: borrowed code -/

theorem lentIn_live {call : A → Addr → End V E} (all : ∀ q, Held h rs q → ∃ c, h.cells q = some c)
    (hc : ∀ a q, Held h rs q → call a q ≠ .freed ∧ call a q ≠ .unowned) :
    ∀ (w : Walk A D V E) (env : List Addr), (∀ q ∈ env, Held h rs q) →
      lentIn data h call w env ≠ .freed ∧ lentIn data h call w env ≠ .unowned := by
  intro w
  induction w with
  | ret v => simp [lentIn]
  | fail e => simp [lentIn]
  | load x k ih =>
    intro env he
    simp only [lentIn]
    cases hx : env[x]? with
    | none => simp
    | some p =>
      have hp := he p (List.mem_of_getElem? hx)
      obtain ⟨c, hc⟩ := all p hp
      simp only [hc]
      exact ih _ _ fun q hq => (List.mem_append.mp hq).elim (he q) (.field hp hc)
  | call x a k ih =>
    intro env he
    simp only [lentIn]
    cases hx : env[x]? with
    | none => simp
    | some p =>
      have := hc a p (he p (List.mem_of_getElem? hx))
      dsimp only
      split
      · exact ih _ _ he
      · exact this
  | ends x m k ih => exact ih
  | dup x k ih => exact ih
  | drop x k ih => exact ih

/-- **Borrowed code reads no freed cell**, at any point, whatever follows, if what the value reaches is there while it
    runs. No class of cell is named: this covers the frame cells that borrow heap fields (Rule MM4.2, case 1) too. -/
theorem lent_live (all : ∀ q, Held h rs q → ∃ c, h.cells q = some c) (hp : Held h rs p) :
    lent fn data h n a p ≠ .freed ∧ lent fn data h n a p ≠ .unowned := by
  induction n generalizing a p with
  | zero => simp [lent]
  | succ n ih => exact lentIn_live all (fun a q hq => ih hq) _ _ (by simpa using hp)

theorem dropAll_ok : ∀ (ps : List Addr) {h}, Good ⟨h, ps ++ rest, ds⟩ →
    ∃ h', dropAll h ps = some h' ∧ Good ⟨h', rest, ds⟩
  | [], h, g => ⟨h, rfl, g⟩
  | p :: ps, h, g => by
    obtain ⟨h1, r1, v1, j1, s1⟩ := drop_ok (rs := ps ++ rest) g.valid g.written (by simp)
    obtain ⟨h2, r2, g2⟩ := dropAll_ok ps (h := h1) ⟨v1, j1, s1.thins.acyclic g.acyclic⟩
    exact ⟨h2, by simp [dropAll, r1, r2], g2⟩

/-- **The borrowed call is safe.** Its caller owns `p` and drops it afterwards. The callee touches no freed cell, and
    changes nothing, so also after an abort, at any point, that drop finds the heap as it was: every count is exact
    then. The caller may as well keep `p`, and `p` may be shared, or share parts with itself. -/
theorem lent_safe (g : Good ⟨h, p :: rest, ds⟩) :
    (lent fn data h n a p ≠ .freed ∧ lent fn data h n a p ≠ .unowned) ∧
      ∃ h', drop h p = some h' ∧ Good ⟨h', rest, ds⟩ := by
  refine ⟨lent_live (fun q => held_live g.valid) (.root (by simp)), ?_⟩
  obtain ⟨h', r, g'⟩ := dropAll_ok (rest := rest) [p] g
  exact ⟨h', by simpa [dropAll] using r, g'⟩

/-! ## Memory: owning code, and that both leave the same -/

/-- The run was refused, is not over, or left what `rest` owns. -/
def Clean (rest : List Addr) (r : End V E × Heap) : Prop := r.1.over = true → Good ⟨r.2, rest, []⟩

theorem finish_clean {e : End V E} (g : Good ⟨h, own ++ rest, []⟩) : Clean rest (finish e h own) := by
  obtain ⟨h', r, g'⟩ := dropAll_ok own g
  simp only [finish, r]; exact fun _ => g'

theorem erase_good (hp : p ∈ own) (g : Good ⟨h, own ++ rest, ds⟩) : Good ⟨h, p :: (own.erase p ++ rest), ds⟩ :=
  g.congr fun q => by
    have := (List.perm_cons_erase hp).count_eq q
    simp only [List.count_append, List.count_cons] at *; omega

theorem ownedIn_clean {co : A → Addr → Heap → End V E × Heap}
    (hc : ∀ a p h rest, Good ⟨h, p :: rest, []⟩ → Clean rest (co a p h)) :
    ∀ (w : Walk A D V E) (env : List Addr) (h : Heap) (own : List Addr), Good ⟨h, own ++ rest, []⟩ →
      Clean rest (ownedIn data co w env h own) := by
  intro w
  induction w with
  | ret v => exact fun _ _ _ g => finish_clean g
  | fail e => exact fun _ _ _ g => finish_clean g
  | load x k ih =>
    intro env h own g
    simp only [ownedIn]
    split
    · simp [Clean, End.over]
    · split
      · simp [Clean, End.over]
      · exact ih _ _ _ _ g
  | call x a k ih =>
    intro env h own g
    simp only [ownedIn]
    split
    · simp [Clean, End.over]
    · next p _ =>
      split
      · next hp =>
        have := hc a p h _ (erase_good hp g)
        generalize co a p h = r at this
        obtain ⟨e, h'⟩ := r
        cases e with
        | value v => exact ih v _ _ _ (this rfl)
        | abort e => exact finish_clean (this rfl)
        | _ => simp [Clean, End.over]
      · simp [Clean, End.over]
  | ends x mask k ih =>
    intro env h own g
    simp only [ownedIn]
    split
    · simp [Clean, End.over]
    · next p _ =>
      split
      · next hp =>
        have g1 := erase_good hp.1 g
        obtain ⟨c, hc⟩ := live_slots g1.valid (p := p) (by simp)
        obtain ⟨h1, r1, t1, v1⟩ := dropMoved_ok g1.valid g1.written (by simp) hc (movable_ok hp.2)
        rw [r1]
        refine ih _ _ _ ?_
        rw [List.append_assoc]
        exact ⟨v1, t1.written g1.written, t1.acyclic g1.acyclic⟩
      · simp [Clean, End.over]
  | dup x k ih =>
    intro env h own g
    simp only [ownedIn]
    split
    · simp [Clean, End.over]
    · next p _ =>
      split
      · next h' r =>
        have hp : ∃ c, h.cells p = some c := by
          cases hc : h.cells p with
          | none => simp [Runtime.dup, hc] at r
          | some c => exact ⟨c, rfl⟩
        obtain ⟨h1, r1, v1, s1⟩ := dup_ok g.valid hp
        rw [r] at r1; cases r1
        exact ih _ _ _ ⟨v1, g.written.shape s1, s1.shrinks.thins.acyclic g.acyclic⟩
      · simp [Clean, End.over]
  | drop x k ih =>
    intro env h own g
    simp only [ownedIn]
    split
    · simp [Clean, End.over]
    · next p _ =>
      split
      · next hp =>
        have g1 := erase_good hp g
        obtain ⟨h1, r1, v1, j1, s1⟩ := drop_ok g1.valid g1.written (by simp)
        rw [r1]
        exact ih _ _ _ ⟨v1, j1, s1.thins.acyclic g1.acyclic⟩
      · simp [Clean, End.over]

theorem owned_clean : ∀ (n : Nat) (a : A) (p : Addr) (h : Heap) (rest : List Addr), Good ⟨h, p :: rest, []⟩ →
    Clean rest (owned fn data n a p h)
  | 0, _, _, _, _, _ => by simp [owned, Clean, End.over]
  | n + 1, _, _, _, _, g => ownedIn_clean (owned_clean n) _ _ _ _ g

/-- Every counted cell is reached by an owned reference: `no_leak`, for a program that still owns something. -/
theorem counted_held (v : Valid h rs) (a : Acyclic h) (hp : h.cells p = some ⟨.counted n, ss⟩) : Held h rs p := by
  classical
  obtain ⟨rank, hr⟩ := a
  have up : ∀ p n ss, h.cells p = some ⟨.counted n, ss⟩ → ¬ Held h rs p →
      ∃ q m ss', h.cells q = some ⟨.counted m, ss'⟩ ∧ ¬ Held h rs q ∧ rank p < rank q := by
    intro p n ss hp no
    have cnt := v.counts p n ss hp
    have pos : n ≠ 0 := by rintro rfl; exact v.positive p ss hp
    have noRoot : rs.count p = 0 := List.count_eq_zero.mpr fun hm => no (.root hm)
    obtain ⟨q, _, hq⟩ := sumTo_pos (n := h.next) (f := fun q => out (h.cells q) p)
      (by simp only [references, edges] at cnt; omega)
    cases hc : h.cells q with
    | none => simp [out, hc] at hq
    | some c =>
      simp only [out, hc, Option.elim_some] at hq
      have hm := List.count_pos_iff.mp hq
      obtain ⟨d, hd, hk⟩ := v.points q c hc p hm
      rw [hp] at hd; cases hd
      obtain ⟨k, ss'⟩ := c
      cases k with
      | counted m => exact ⟨q, m, ss', hc, fun hq => no (.field hq hc hm), hr q _ hc p hm⟩
      | static => simp [Count.kind, Kind.mayPoint] at hk
      | frame s => simp [Count.kind, Kind.mayPoint] at hk
  refine Classical.byContradiction fun no => ?_
  have climb : ∀ b, ∃ q m ss', h.cells q = some ⟨.counted m, ss'⟩ ∧ ¬ Held h rs q ∧ b ≤ rank q := by
    intro b
    induction b with
    | zero => exact ⟨p, n, ss, hp, no, Nat.zero_le _⟩
    | succ b ih =>
      obtain ⟨q, m, s, hq, no, hb⟩ := ih
      obtain ⟨r, m', s', hr', no', hlt⟩ := up q m s hq no
      exact ⟨r, m', s', hr', no', by omega⟩
  obtain ⟨q, m, s, hq, _, hb⟩ := climb (sumTo h.next rank + 1)
  have := le_sumTo (f := rank) (v.fresh q _ hq)
  omega

/-- What is left of a heap, once some references are given up, does not depend on how: the owners that remain say it. -/
theorem less_unique (l1 : Less h h1) (l2 : Less h h2) (g1 : Good ⟨h1, rs, ds⟩) (g2 : Good ⟨h2, rs, ds⟩) :
    h1 = h2 := by
  have half : ∀ {x y : Heap}, Less h x → Less h y → Good ⟨x, rs, ds⟩ → Good ⟨y, rs, ds⟩ → ∀ q c,
      x.cells q = some c → ∃ d, y.cells q = some d ∧ d.slots = c.slots ∧ d.count.kind = c.count.kind := by
    intro x y lx ly gx gy q c hq
    obtain ⟨d, hd, hs, hk⟩ := lx.cells q c hq
    by_cases im : d.count.kind = .heap
    · obtain ⟨k, ss⟩ := c
      cases k with
      | counted m =>
        have held : Held h rs q := by
          have := counted_held gx.valid gx.acyclic hq
          clear hq hd hs hk im
          induction this with
          | root hr => exact .root hr
          | field _ hc hm ih => obtain ⟨d, hd, hs, _⟩ := lx.cells _ _ hc; exact .field ih hd (hs ▸ hm)
        obtain ⟨_, c1, c2, hc1, hc2, s, k⟩ := ly.toShrinks.held gy.valid.toExact held
        rw [hd] at hc1; cases hc1
        exact ⟨c2, hc2, s.trans hs.symm, k.trans hk.symm⟩
      | _ => rw [im] at hk; simp [Count.kind] at hk
    · exact ⟨d, ly.immortal q d hd im, hs.symm, hk.symm⟩
  have shape : SameShape h1 h2 := by
    refine ⟨l2.next.trans l1.next.symm, fun q => ?_⟩
    cases e1 : h1.cells q with
    | some c => obtain ⟨d, hd, hs, hk⟩ := half l1 l2 g1 g2 q c e1; simp [hd, hs, hk]
    | none =>
      cases e2 : h2.cells q with
      | none => rfl
      | some d => obtain ⟨c, hc, _⟩ := half l2 l1 g2 g1 q d e2; rw [e1] at hc; cases hc
  have cells : h1.cells = h2.cells := by
    funext q
    cases e1 : h1.cells q with
    | none => have := shape.cells q; rw [e1] at this; cases e2 : h2.cells q <;> simp [e2] at this ⊢
    | some c =>
      obtain ⟨⟨k2, s2⟩, e2, hs, hk⟩ := shape.get e1
      obtain ⟨k1, s1⟩ := c
      simp only at hs hk; subst hs
      rw [e2]
      cases k1 <;> cases k2 <;> simp [Count.kind] at hk ⊢
      · have c1 := g1.valid.counts q _ _ e1
        have c2 := g2.valid.counts q _ _ e2
        have := shape.edges (q := q)
        simp only [references] at c1 c2; omega
      · exact hk.symm
  cases h1; cases h2
  have := l2.next.trans l1.next.symm
  simp only at cells this; subst cells this; rfl

/-- **The same heap.** A run of the owning code that returned or aborted leaves what the borrowed code and then the
    caller's drop leave: the same cells with the same counts. So neither leaks more than the other, and what is left
    is what `rest` owns. -/
theorem same_heap (g : Good ⟨h, p :: rest, []⟩) (over : (owned fn data n a p h).1.over = true) :
    lent fn data h n a p = (owned fn data n a p h).1 ∧ drop h p = some (owned fn data n a p h).2 ∧
      Good ⟨(owned fn data n a p h).2, rest, []⟩ := by
  have ran : (owned fn data n a p h).1.ran = true := by
    revert over; cases (owned fn data n a p h).1 <;> simp [End.over, End.ran]
  obtain ⟨e, l⟩ := owned_alike n a p h (.refl h) ran
  have g1 := owned_clean n a p h rest g over
  obtain ⟨h', r, g'⟩ := (lent_safe (fn := fn) (data := data) (n := n) (a := a) g).2
  exact ⟨e, less_unique (drop_less r) (l over) g' g1 ▸ r, g1⟩

/-! ## Frames -/

/-- **What a value on a frame reaches lies on a frame too**, or is static: "on a frame" says of the root what it says
    of every part, so a call of the function on a part keeps the condition. A heap field that is owned cannot occur (Rule
    MM4.2; one that is lent is a word here, `Lent.lean`), nor a frame cell below a heap cell (Rule MM4.1), so no tree is on both. -/
theorem frame_deep (v : Valid h rs) (hp : Immortal h p) (hq : Held h [p] q) : Immortal h q := by
  induction hq with
  | root e => simp at e; exact e ▸ hp
  | field _ hc hm ih => exact ih.deep v.toExact hc hm

/-- What a counted cell reaches is no frame cell. -/
theorem heap_deep (v : Valid h rs) (hp : ∃ c, h.cells p = some c ∧ ∀ s, c.count.kind ≠ .frame s)
    (hq : Held h [p] q) : ∃ c, h.cells q = some c ∧ ∀ s, c.count.kind ≠ .frame s := by
  induction hq with
  | root e => simp at e; exact e ▸ hp
  | field _ hc hm ih =>
    obtain ⟨c, hc', hk⟩ := ih
    rw [hc] at hc'; cases hc'
    obtain ⟨d, hd, hm⟩ := v.points _ _ hc _ hm
    refine ⟨d, hd, fun s e => ?_⟩
    rw [e] at hm
    revert hk hm
    generalize Count.kind _ = k
    cases k <;> simp [Kind.mayPoint]

/-- **On a frame the owning code frees nothing**: it leaves the heap as it was, like the borrowed code, whose caller
    has nothing to drop. So there borrowing keeps no cell longer. Only the tests of the counts are saved. -/
theorem frame_free (g : Good ⟨h, p :: rest, []⟩) (hp : Immortal h p)
    (over : (owned fn data n a p h).1.over = true) : (owned fn data n a p h).2 = h := by
  obtain ⟨⟨k, ss⟩, hc, hk⟩ := hp
  have := (same_heap g over).2.1
  cases k with
  | counted n => exact absurd rfl hk
  | _ => simpa [Runtime.drop, release, hc] using this.symm

/-! ## Borrowed code that builds

   A function that only reads its parameter may still make cells, on the heap, on its own frame or for its result, and
   it may keep a part of what it borrows, such as a text in a leaf, by a `dup`. Here `own` is what all its open calls
   own together and `rest` what its callers own, the borrowed value among it. -/

/-- One step of code that borrows. `depth`: how many activations were open before the call. -/
inductive Act (rest : List Addr) (depth : Nat) (st : State) : State → Prop where
  /-- A legal call of the runtime, judged by what the function owns itself: `rest` counts for nothing. -/
  | op {o : Op} {st' : State} : o ≠ .leave → legal st o = true → step st o = some st' → Act rest depth st st'
  /-- The end of an activation of its own. -/
  | leave {st' : State} : depth < st.dests.length → legal st .leave = true → step st .leave = some st' → Act rest depth st st'
  /-- A `dup` of a part of what it borrows. -/
  | take {r : Addr} {h1 : Heap} : Held st.heap rest r → dup st.heap r = some h1 →
      Act rest depth st { st with heap := h1, roots := r :: st.roots }

/-- Any number of steps: the function's run up to some point, the calls it makes of itself included. -/
inductive Does (rest : List Addr) (depth : Nat) : State → State → Prop where
  | none {st : State} : Does rest depth st st
  | more {a b c : State} : Does rest depth a b → Act rest depth b c → Does rest depth a c

/-- What `rest` reaches in `h` is as it was in `h0`, but for the numbers in the counts. -/
def Kept (rest : List Addr) (h0 h : Heap) : Prop := ∀ q, Held h0 rest q →
  ∃ c c', h0.cells q = some c ∧ h.cells q = some c' ∧ c'.slots = c.slots ∧ c'.count.kind = c.count.kind

theorem Kept.held (k : Kept rest h0 h) (hq : Held h0 rest q) : Held h rest q := by
  induction hq with
  | root hr => exact .root hr
  | field hq hc hm ih =>
    obtain ⟨c, c', h1, h2, hs, _⟩ := k _ hq
    rw [hc] at h1; cases h1
    exact .field ih h2 (hs ▸ hm)

theorem Kept.trans (a : Kept rest h0 h) (b : Kept rest h h') : Kept rest h0 h' := fun q hq => by
  obtain ⟨c, d, h1, h2, s1, k1⟩ := a q hq
  obtain ⟨d', e, h3, h4, s2, k2⟩ := b q (a.held hq)
  rw [h2] at h3; cases h3
  exact ⟨c, e, h1, h4, s2.trans s1, k2.trans k1⟩

/-- The cells there are enough: that those which `rest` reaches are not freed follows from the counts. -/
theorem kept_of (v' : Valid h' (own ++ rest)) (same : ∀ q c', Held h rest q → h'.cells q = some c' →
    ∃ c, h.cells q = some c ∧ c'.slots = c.slots ∧ c'.count.kind = c.count.kind) : Kept rest h h' := by
  have main : ∀ q, Held h rest q → Held h' rest q := by
    intro q hq
    induction hq with
    | root hr => exact .root hr
    | field hq hc hm ih =>
      obtain ⟨c', hc'⟩ := held_live v' (ih.mono fun _ => List.mem_append_right own)
      obtain ⟨c, h1, hs, _⟩ := same _ _ hq hc'
      rw [hc] at h1; cases h1
      exact .field ih hc' (hs ▸ hm)
  intro q hq
  obtain ⟨c', hc'⟩ := held_live v' ((main q hq).mono fun _ => List.mem_append_right own)
  obtain ⟨c, h1, hs⟩ := same q c' hq hc'
  exact ⟨c, c', h1, hc', hs⟩

theorem Held.one (hq : Held h rs q) : ∃ r ∈ rs, Held h [r] q := by
  induction hq with
  | root hr => exact ⟨_, hr, .root (by simp)⟩
  | field _ hc hm ih => obtain ⟨r, hr, hq⟩ := ih; exact ⟨r, hr, .field hq hc hm⟩

theorem chain_mono (sub : ∀ q ∈ rs, q ∈ own) (c : Chain h rs head p) : Chain h own head p := by
  induction c with
  | head hm hp => exact .head (sub _ hm) hp
  | next _ hp hq hc ih => exact .next ih hp hq hc

/-- A cell that the function builds or holds alone is none that it borrows. -/
theorem chain_unlent (v : Valid h (own ++ rest)) (c : Chain h own head p) : ¬ Held h rest p := fun hp => by
  obtain ⟨r, hr, hq⟩ := Held.one hp
  have v' : Valid h (r :: (own ++ rest.erase r)) := v.congr fun q => by
    have := (List.perm_cons_erase hr).count_eq q
    simp only [List.count_append, List.count_cons] at *; omega
  exact (chain_mono (own := own ++ rest.erase r) (fun q hq => List.mem_append_left _ hq) c).unreached v' hq

theorem alone_unlent (v : Valid h (own ++ rest)) (hp : p ∈ own) (one : h.cells p = some ⟨.counted 1, ss⟩) :
    ¬ Held h rest p := chain_unlent v (.head hp one)

theorem But.same (e : But p h h') (no : ¬ Held h rest p) : ∀ q c', Held h rest q → h'.cells q = some c' →
    ∃ c, h.cells q = some c ∧ c'.slots = c.slots ∧ c'.count.kind = c.count.kind :=
  fun q c' hq hc => e.cells q c' (by rintro rfl; exact no hq) hc

theorem put_except {c : Option Cell} (hp : h.cells p = some ⟨.counted 1, ss⟩) : But p h (h.put p c) :=
  ⟨rfl, fun q c' ne hq => ⟨c', by rwa [put_other ne] at hq, rfl, rfl⟩, fun q c hc hk => by
    rw [put_other]; exact hc
    rintro rfl; rw [hp] at hc; cases hc; exact hk rfl⟩

/-- No step fills a hole in what is borrowed. -/
def Spares (rest : List Addr) (h h' : Heap) : Prop := ∀ q c c', Held h rest q → h.cells q = some c →
  h'.cells q = some c' → .hole ∈ c.slots → c'.slots = c.slots

/-- No open hole in a frame cell of what is borrowed. One in a heap cell, as in a list that a caller is still building,
    needs no condition: nobody else holds such a cell, so no legal call fills it (`chain_unlent`). -/
def Whole (h : Heap) (rest : List Addr) : Prop :=
  ∀ q c, Held h rest q → h.cells q = some c → .hole ∈ c.slots → ∃ n, c.count = .counted n

/-- The step is no fill of a cell of what is borrowed. -/
def Apart (rest : List Addr) (st : State) (o : Op) : Prop :=
  ∀ head path i x, o = .fill head path i x → ¬ Held st.heap rest (path.getLastD head)

theorem spares_apart {st st' : State} {o : Op} (g : Good ⟨st.heap, st.roots ++ rest, st.dests⟩)
    (w : Spares rest st.heap st'.heap) (hl : legal st o = true) (r : step st o = some st') : Apart rest st o := by
  rintro head path i x rfl hq
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at r
  obtain ⟨h1, r1, rfl⟩ := r
  simp only [legal, Bool.and_eq_true, beq_iff_eq] at hl
  obtain ⟨⟨⟨_, hs⟩, _⟩, _⟩ := hl
  obtain ⟨c, hc⟩ := held_live g.valid (hq.mono fun _ => List.mem_append_right _)
  have hc : st.heap.cells (path.getLastD head) = some c := hc
  rw [show slotsOf st.heap (path.getLastD head) = c.slots by rw [slotsOf, hc]; rfl] at hs
  simp only [fill, hc] at r1
  split at r1 <;> cases r1
  have same := w _ c _ hq hc put_same (List.mem_of_getElem? hs)
  have at' := congrArg (·[i]?) same
  simp only [hs] at at'
  rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hs).1] at at'
  cases at'

/-- Where only heap cells of what is borrowed have open holes, no legal call fills one. -/
theorem whole_apart {st : State} {o : Op} (g : Good ⟨st.heap, st.roots ++ rest, st.dests⟩)
    (w : Whole st.heap rest) (hl : legal st o = true) : Apart rest st o := by
  rintro head path i x rfl hq
  simp only [legal, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨hh, hs⟩, _⟩, hp⟩ := hl
  rcases hp with hp | ⟨hp, _⟩
  · have hu : unique st.heap head = true := by
      cases path <;> simp only [hangs, Bool.and_eq_true] at hp
      · exact hp
      · exact hp.1.1
    exact chain_unlent g.valid (hangs_ok path (.head (List.mem_of_mem_erase hh) (unique_ok hu)) hp) hq
  · obtain ⟨s, hf⟩ := onFrame_ok (hangs_last path hp)
    obtain ⟨n, hn⟩ := w _ _ hq hf (List.mem_of_getElem? hs)
    cases hn

/-- One legal call leaves what `rest` reaches as it was. -/
theorem step_kept {st st' : State} {o : Op} (g : Good ⟨st.heap, st.roots ++ rest, st.dests⟩)
    (w : Apart rest st o) (nl : o ≠ .leave) (hl : legal st o = true) (r : step st o = some st') :
    Good ⟨st'.heap, st'.roots ++ rest, st'.dests⟩ ∧ Kept rest st.heap st'.heap := by
  obtain ⟨h, own, ds⟩ := st
  obtain ⟨hl', hs⟩ := step_rest (rest := rest) nl hl
  obtain ⟨st2, h2, g2, _⟩ := step_ok g o hl'
  rw [hs, r] at h2; cases h2
  refine ⟨g2, kept_of g2.valid ?_⟩
  have v := g.valid
  have old : ∀ {k ss q c'}, Held h rest q → (alloc h k ss).cells q = some c' →
      ∃ c, h.cells q = some c ∧ c'.slots = c.slots ∧ c'.count.kind = c.count.kind := fun {k ss q c'} hq hc => by
    obtain ⟨c, hc'⟩ := held_live v (hq.mono fun _ => List.mem_append_right own)
    rw [alloc_old v.toExact hc'] at hc; cases hc
    exact ⟨_, hc', rfl, rfl⟩
  have less : ∀ {h'}, Less h h' → ∀ q c', Held h rest q → h'.cells q = some c' →
      ∃ c, h.cells q = some c ∧ c'.slots = c.slots ∧ c'.count.kind = c.count.kind :=
    fun l q c' _ hc => l.cells q c' hc
  cases o with
  | alloc ss | static ss | frame ss | result d ss => cases r; exact fun q c' => old
  | dup p =>
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at r
    obtain ⟨h1, r1, rfl⟩ := r; exact less (dup_less r1)
  | read p i =>
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at r
    obtain ⟨_, _, h1, r1, rfl⟩ := r; exact less (dup_less r1)
  | drop p =>
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at r
    obtain ⟨h1, r1, rfl⟩ := r; exact less (drop_less r1)
  | dropMoved p mask =>
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at r
    obtain ⟨h1, r1, rfl⟩ := r; exact less (dropMoved_less r1)
  | reuse p mask =>
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at r
    obtain ⟨⟨h1, t⟩, r1, rfl⟩ := r
    simp only [legal, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hl
    rcases reuse_less r1 with ⟨_, l⟩ | ⟨_, ⟨ss, hp⟩, e⟩
    · exact less l
    · exact e.same (alone_unlent v hl.1 hp)
  | reuseExcl p mask =>
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at r
    obtain ⟨h1, r1, rfl⟩ := r
    simp only [legal, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hl
    have hp := unique_ok hl.2
    simp only [reuseExcl, hp] at r1
    exact (reclaim_except hp r1).same (alone_unlent v hl.1.1 hp)
  | allocAt p ss =>
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at r
    obtain ⟨h1, r1, rfl⟩ := r
    simp only [legal, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hl
    have hp := unique_ok hl.1.1.2
    simp only [allocAt, hp] at r1
    split at r1 <;> cases r1
    exact (put_except hp).same (alone_unlent v hl.1.1.1.2 hp)
  | fill head path i x =>
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at r
    obtain ⟨h1, r1, rfl⟩ := r
    have no : ¬ Held h rest (path.getLastD head) := w _ _ _ _ rfl
    simp only [fill] at r1
    split at r1
    · split at r1 <;> cases r1
      intro q c' hq hc
      exact ⟨c', by rwa [put_other (by rintro rfl; exact no hq)] at hc, rfl, rfl⟩
    · cases r1
  | enter ds' => cases r; exact fun q c' _ hc => ⟨c', hc, rfl, rfl⟩
  | leave => exact absurd rfl nl

/-- What holds at each point of a borrowed call: the counts are exact, for the function and its callers together, and
    what the callers own is as it was at the call. -/
structure Reads (rest : List Addr) (depth : Nat) (h0 : Heap) (st : State) : Prop where
  good : Good ⟨st.heap, st.roots ++ rest, st.dests⟩
  kept : Kept rest h0 st.heap
  depth : depth ≤ st.dests.length

/-- No caller owns a cell of a scope that the function opens. -/
def Outer (h : Heap) (rest : List Addr) (depth : Nat) : Prop := ∀ p ∈ rest, inScope (depth + 1) (h.cells p) = false

variable {depth : Nat} {st st' : State}

theorem Kept.back (k : Kept rest h0 h) (hq : Held h rest q) : Held h0 rest q := by
  induction hq with
  | root hr => exact .root hr
  | field _ hc hm ih =>
    obtain ⟨c, c', h1, h2, hs, _⟩ := k _ ih
    rw [hc] at h2; cases h2
    exact .field ih h1 (hs ▸ hm)

theorem Kept.whole (k : Kept rest h0 h) (w : Whole h0 rest) : Whole h rest := fun q c hq hc hm => by
  obtain ⟨⟨kd, _⟩, ⟨kc, _⟩, h1, h2, hs, hk⟩ := k q (k.back hq)
  rw [hc] at h2; cases h2
  obtain ⟨n, hn⟩ := w q _ (k.back hq) h1 (hs ▸ hm)
  cases hn
  cases kc <;> simp [Count.kind] at hk ⊢

theorem leave_kept (g : Good ⟨st.heap, st.roots ++ rest, st.dests⟩) (k : Kept rest h0 st.heap)
    (out : Outer h0 rest depth) (hd : depth < st.dests.length) (hl : legal st .leave = true)
    (r : step st .leave = some st') :
    Good ⟨st'.heap, st'.roots ++ rest, st'.dests⟩ ∧ Kept rest st.heap st'.heap := by
  simp only [legal, State.scope, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hl
  have hl' : legal ⟨st.heap, st.roots ++ rest, st.dests⟩ .leave = true := by
    simp only [legal, State.scope, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
    refine ⟨hl.1, fun p hp => (List.mem_append.mp hp).elim (hl.2 p) fun hp => ?_⟩
    obtain ⟨c, ⟨k', ss⟩, h1, h2, _, hk⟩ := k p (.root hp)
    have := out p hp
    obtain ⟨kc, sc⟩ := c
    rw [h1] at this; rw [h2]
    cases k' <;> cases kc <;> simp [Count.kind] at hk <;> simp [inScope] at this ⊢
    omega
  obtain ⟨st2, h2, g2, _⟩ := step_ok g .leave hl'
  cases r; cases h2
  exact ⟨g2, kept_of g2.valid fun q c' _ hc => ⟨c', (reset_get hc).1, rfl, rfl⟩⟩

theorem act_ok {st' : State} (out : Outer h0 rest depth) (s : Reads rest depth h0 st) (a : Act rest depth st st')
    (ap : ∀ o, legal st o = true → step st o = some st' → Apart rest st o) : Reads rest depth h0 st' := by
  obtain ⟨g, k, le⟩ := s
  cases a with
  | @op o _ nl hl r =>
    obtain ⟨g', k'⟩ := step_kept g (ap o hl r) nl hl r
    refine ⟨g', k.trans k', ?_⟩
    revert r
    cases o <;> simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    case leave => exact absurd rfl nl
    case enter => rintro rfl; exact Nat.le_succ_of_le le
    case read => rintro ⟨_, _, _, _, rfl⟩; exact le
    case alloc | static | frame | result => rintro rfl; exact le
    all_goals rintro ⟨_, _, rfl⟩; exact le
  | leave hd hl r =>
    obtain ⟨g', k'⟩ := leave_kept g k out hd hl r
    cases r
    exact ⟨g', k.trans k', by simp only [List.length_tail]; omega⟩
  | take hq r =>
    obtain ⟨h1, r1, v1, s1⟩ := dup_ok g.valid (held_live g.valid (hq.mono fun _ => List.mem_append_right _))
    rw [r] at r1; cases r1
    refine ⟨⟨v1, g.written.shape s1, s1.shrinks.thins.acyclic g.acyclic⟩, k.trans (kept_of (own := _ :: _) v1 ?_), le⟩
    exact fun q c' _ hc => (dup_less r).cells q c' hc

/-- **Borrowed code that builds is safe.** At every point of the call, whatever the function made, kept, rebuilt or
    dropped of its own, every count is exact and each cell of the borrowed value is there with the same fields. The
    value may be on the heap or on a frame of a caller, and shared in any way; the callers may be in the middle of
    building lists on the heap. -/
theorem builds_ok (w : Whole h0 rest) (out : Outer h0 rest depth) (s : Reads rest depth h0 st)
    (d : Does rest depth st st') : Reads rest depth h0 st' := by
  induction d with
  | none => exact s
  | more _ a ih => exact act_ok out ih a fun _ hl _ => whole_apart ih.good (ih.kept.whole w) hl

/-- Steps none of which fills a hole in what is borrowed. -/
inductive Spared (rest : List Addr) (depth : Nat) : State → State → Prop where
  | none {st : State} : Spared rest depth st st
  | more {a b c : State} : Spared rest depth a b → Act rest depth b c → Spares rest b.heap c.heap → Spared rest depth a c

/-- The same where a caller may also be building a list on a frame, so that a frame cell of what is borrowed has an open
    hole: no count says that nobody else fills it, so the steps are asked not to. -/
theorem spared_ok (out : Outer h0 rest depth) (s : Reads rest depth h0 st) (d : Spared rest depth st st') :
    Reads rest depth h0 st' := by
  induction d with
  | none => exact s
  | more _ a sp ih => exact act_ok out ih a fun _ hl r => spares_apart ih.good sp hl r

theorem Spared.does (d : Spared rest depth st st') : Does rest depth st st' := by
  induction d with
  | none => exact .none
  | more _ a _ ih => exact .more ih a

/-- The start of a borrowed call: the function owns nothing. -/
theorem builds_start {ds : List (List Nat)} (g : Good ⟨h, rest, ds⟩) : Reads rest ds.length h ⟨h, [], ds⟩ :=
  ⟨g, fun q hq => by obtain ⟨c, hc⟩ := held_live g.valid hq; exact ⟨c, c, hc, hc, rfl, rfl⟩, Nat.le_refl _⟩

theorem Does.trans {a b c : State} (d : Does rest depth a b) (e : Does rest depth b c) : Does rest depth a c := by
  induction e with
  | none => exact d
  | more _ s ih => exact .more ih s

/-- **An abort at any point leaves only what the callers own.** The function's calls drop what they own and return; none
    of these steps is refused, and then every count is exact for `rest` alone. So nothing leaks, the borrowed value is
    whole, and the caller may drop it, use it, or leave the frame it lies on. -/
theorem builds_stop (w : Whole h0 rest) (out : Outer h0 rest depth) (s : Reads rest depth h0 st) :
    ∃ st', Does rest depth st st' ∧ st'.roots = [] ∧ st'.dests.length = depth ∧ Reads rest depth h0 st' ∧
      Good ⟨st'.heap, rest, st'.dests⟩ := by
  suffices ∃ st', Does rest depth st st' ∧ st'.roots = [] ∧ st'.dests.length = depth by
    obtain ⟨st', d, e, l⟩ := this
    have r := builds_ok w out s d
    exact ⟨st', d, e, l, r, by simpa [e] using r.good⟩
  obtain ⟨h, own, ds⟩ := st
  induction own generalizing h with
  | cons p own ih =>
    have hl : legal ⟨h, p :: own, ds⟩ (.drop p) = true := by simp [legal]
    obtain ⟨h1, r1, _⟩ := drop_ok (rs := own ++ rest) s.good.valid s.good.written (by simp)
    have a : Act rest depth ⟨h, p :: own, ds⟩ ⟨h1, own, ds⟩ := .op (by simp) hl (by simp [step, r1])
    have d := Does.more .none a
    obtain ⟨st', d', e⟩ := ih h1 (builds_ok w out s d)
    exact ⟨st', d.trans d', e⟩
  | nil =>
    induction ds generalizing h with
    | nil => exact ⟨_, .none, rfl, by have := s.depth; simp at this ⊢; omega⟩
    | cons d ds ih =>
      by_cases e : (d :: ds).length = depth
      · exact ⟨_, .none, rfl, e⟩
      · have lt : depth < (d :: ds).length := by have := s.depth; dsimp only at this; omega
        have a : Act rest depth ⟨h, [], d :: ds⟩ ⟨reset h (d :: ds).length, [], ds⟩ :=
          .leave lt (by simp [legal, State.scope]) rfl
        have k := Does.more .none a
        obtain ⟨st', d', e⟩ := ih _ (builds_ok w out s k)
        exact ⟨st', k.trans d', e⟩

/-! ## The function of the question

   `check` counts the nodes of a tree with a checked addition after each call of itself. Its counts are placed as
   `Rc.scala` places them for an owned parameter: a node ends once it is read, its fields taken over, and each call
   takes one of them. -/

/-- `rec fn check(t) = match t: Leaf => 1; Node(l, r) => 1 + check(l) + check(r)`, where a sum above `max` aborts.
    `D` says whether a cell is a `Node`. -/
def check (max : Nat) (_ : Unit) : Walk Unit Bool Nat Unit :=
  .load 0 fun node =>
    if node then .ends 0 3 <| .call 1 () fun a =>
      if 1 + a ≤ max then .call 2 () fun b => if 1 + a + b ≤ max then .ret (1 + a + b) else .fail ()
      else .fail ()
    else .drop 0 (.ret 1)

theorem finish_ran {e : End V E} (g : Good ⟨h, own ++ rest, ds⟩) : (finish e h own).1 = e := by
  obtain ⟨h', r, _⟩ := dropAll_ok own g; simp [finish, r]

/-- The owning code of `check` is never refused, on any heap where a `Node` has two subtrees. -/
theorem check_ran {data : Addr → Bool} {max : Nat} : ∀ (n : Nat) (p : Addr) (h : Heap) (rest : List Addr),
    Good ⟨h, p :: rest, []⟩ →
    (∀ q c, h.cells q = some c → data q = true → ∃ l r, c.slots = [.ref l, .ref r]) →
    (owned (check max) data n () p h).1.ran = true
  | 0, _, _, _, _, _ => rfl
  | n + 1, p, h, rest, g, nodes => by
    obtain ⟨⟨k, ss⟩, hp⟩ : ∃ c, h.cells p = some c := g.valid.live p (by simp)
    cases hd : data p with
    | false =>
      obtain ⟨h1, r1, g1⟩ := dropAll_ok (rest := rest) [p] g
      have r1 : drop h p = some h1 := by simpa [dropAll] using r1
      simp [owned, check, ownedIn, hp, hd, r1, finish, dropAll, End.ran]
    | true =>
      obtain ⟨l, r, hs⟩ := nodes p _ hp hd
      simp only at hs; subst hs
      have hs : slotsOf h p = [.ref l, .ref r] := by simp [slotsOf, hp]
      have hm : movable h p 3 = true := by simp [movable, hs, split, Slot.target]
      obtain ⟨h1, r1, t1, v1⟩ := dropMoved_ok (mask := 3) g.valid g.written (by simp) hp
        (hs ▸ movable_ok hm)
      have g1 : Good ⟨h1, l :: r :: rest, []⟩ := ⟨v1, t1.written g.written, t1.acyclic g.acyclic⟩
      have n1 : ∀ q c, h1.cells q = some c → data q = true → ∃ l r, c.slots = [.ref l, .ref r] := fun q c hq hd => by
        obtain ⟨d, hd', e, _⟩ := (dropMoved_less r1).cells q c hq
        rw [e]; exact nodes q d hd' hd
      have ran := check_ran (max := max) n l h1 (r :: rest) g1 n1
      have clean := owned_clean (fn := check max) (data := data) n () l h1 (r :: rest) g1
      have less := owned_alike (fn := check max) (data := data) n () l h1 (.refl h1) ran
      simp only [owned, check, ownedIn, List.getElem?_cons_zero, hp, hd, ite_true, List.mem_cons, true_or, hm,
        and_self, r1, hs, targets, split, Slot.target, List.filterMap_cons, List.filterMap_nil,
        List.erase_cons_head, List.cons_append, List.nil_append, List.getElem?_cons_succ]
      generalize owned (check max) data n () l h1 = o at ran clean less
      obtain ⟨e, h2⟩ := o
      cases e with
      | timeout => rfl
      | abort e => simp only [finish_ran (own := [r]) (clean rfl)]; rfl
      | value a =>
        have g2 : Good ⟨h2, r :: rest, []⟩ := clean rfl
        dsimp only
        split
        · have n2 : ∀ q c, h2.cells q = some c → data q = true → ∃ l r, c.slots = [.ref l, .ref r] :=
            fun q c hq hd => by
              obtain ⟨d, hd', e, _⟩ := (less.2 rfl).cells q c hq
              rw [e]; exact n1 q d hd' hd
          have ran := check_ran (max := max) n r h2 rest g2 n2
          have clean := owned_clean (fn := check max) (data := data) n () r h2 rest g2
          simp only [ownedIn, List.getElem?_cons_succ, List.getElem?_cons_zero, List.mem_cons, true_or, ite_true,
            List.erase_cons_head]
          generalize owned (check max) data n () r h2 = o at ran clean
          obtain ⟨e, h3⟩ := o
          cases e with
          | timeout => rfl
          | abort e => simp only [finish_ran (own := []) (clean rfl)]; rfl
          | value b =>
            dsimp only
            split <;> simp only [ownedIn, finish_ran (own := []) (clean rfl)] <;> rfl
          | _ => simp [End.ran] at ran
        · simp only [ownedIn, finish_ran (own := [r]) g2]; rfl
      | _ => simp [End.ran] at ran

/-- **`check` may borrow.** For every tree, wherever it lies and whatever it shares, and for every fuel, both versions
    end alike; and once they end, the owned one has left the heap that the borrowed one and its caller's drop leave.
    No assumption on the placement of counts is left. -/
theorem check_borrows {data : Addr → Bool} {max : Nat} (g : Good ⟨h, p :: rest, []⟩)
    (nodes : ∀ q c, h.cells q = some c → data q = true → ∃ l r, c.slots = [.ref l, .ref r]) :
    lent (check max) data h n () p = (owned (check max) data n () p h).1 ∧
      ((owned (check max) data n () p h).1.over = true →
        drop h p = some (owned (check max) data n () p h).2 ∧ Good ⟨(owned (check max) data n () p h).2, rest, []⟩) :=
  ⟨same_end (check_ran n p h rest g nodes), fun over => (same_heap g over).2⟩

/-! ## Examples, and what breaks without each hypothesis -/

namespace Examples

def heapOf (ops : List Op) : Heap := ((exec .empty ops).map State.heap).getD .empty

/-- The cells that are left, and their counts. -/
def live (h : Heap) : List (Addr × Count) :=
  (List.range h.next).filterMap fun p => (h.cells p).map fun c => (p, c.count)

/-- `Node(Node(Leaf, Leaf), Leaf)` on the heap, its root cell 4. -/
def heapTree : List Op := [.alloc [], .alloc [], .alloc [.ref 0, .ref 1], .alloc [], .alloc [.ref 2, .ref 3]]
def nodes (p : Addr) : Bool := p == 2 || p == 4

/-- The same on a frame, one leaf used three times. -/
def frameTree : List Op := [.enter [], .frame [], .static [], .dup 0, .dup 0, .frame [.ref 0, .ref 0], .static [],
  .frame [.ref 2, .ref 0]]

example : lent (check 9) nodes (heapOf heapTree) 9 () 4 = .value 5 := by decide
example : (owned (check 9) nodes 9 () 4 (heapOf heapTree)).1 = .value 5 := by decide
example : lent (check 9) nodes (heapOf frameTree) 9 () 4 = .value 5 := by decide

/- The abort after the first call, with the second subtree not yet read, and the one after the second call. The owning
   code then drops what it has left. -/
example : [2, 4].map (fun max => lent (check max) nodes (heapOf heapTree) 9 () 4) = [.abort (), .abort ()] := by decide
example : [2, 4].map (fun max => live (owned (check max) nodes 9 () 4 (heapOf heapTree)).2) = [[], []] := by decide

/- After such an abort the caller leaves the frame: nothing is left. -/
example : lent (check 2) nodes (heapOf frameTree) 9 () 4 = .abort () := by decide
example : (exec .empty (frameTree ++ [.drop 4, .leave])).map (fun st => live st.heap) =
    some [(1, .static), (3, .static)] := by decide

/- *Cost, on the heap.* When the second call starts, the owning code has freed all but the subtree it is given, one cell;
   the borrowed code holds all five to its end. This is what `frame_free` excludes on a frame. -/
example : ((dropMoved (heapOf heapTree) 4 3).map fun h => live (owned (check 9) nodes 9 () 2 h).2) =
    some [(3, .counted 1)] := by decide
example : (live (heapOf heapTree)).length = 5 := by decide

/- *The caller keeps the value until the call is over.* If it drops it before, or leaves its frame, the call reads a freed
   cell. -/
example : ((drop (heapOf heapTree) 4).map fun h => lent (check 9) nodes h 9 () 4) = some .freed := by decide
example : lent (check 9) nodes (reset (heapOf frameTree) 1) 9 () 4 = .freed := by decide
/- So does the owning code: when the caller may leave the frame is no new question. -/
example : (owned (check 9) nodes 9 () 4 (reset (heapOf frameTree) 1)).1 = .freed := by decide

/- *The function does not give up what it borrows.* It is refused; done all the same, the caller's drop finds a freed cell. -/
example : legal ⟨heapOf heapTree, [], []⟩ (.drop 4) = false := by decide
example : ((drop (heapOf heapTree) 4).bind (drop · 4)).isNone := by decide

/- *It keeps no part without a `dup`.* The leaf 3 in a new cell 5: without one the caller's drop frees the leaf under it. -/
example : ((drop (alloc (heapOf heapTree) (.counted 1) [.ref 3]) 4).map live) = some [(5, .counted 1)] := by decide
example : (((dup (heapOf heapTree) 3).bind fun h => drop (alloc h (.counted 1) [.ref 3]) 4).map live) =
    some [(3, .counted 1), (5, .counted 1)] := by decide

/- *`Whole`: no open hole in a frame cell of what is borrowed.* The function also owns the frame cell 0, and fills its hole: a legal
   call, which changes the borrowed value. -/
def holed : Heap := heapOf [.enter [], .frame [.hole], .static []]
example : legal ⟨holed, [1, 0], [[]]⟩ (.fill 0 [] 0 1) = true := by decide
example : (step ⟨holed, [1, 0], [[]]⟩ (.fill 0 [] 0 1)).map (fun st => slotsOf st.heap 0) = some [.ref 1] ∧
    slotsOf holed 0 = [.hole] := by decide

/- In the heap it is refused, without the condition: the caller holds the cell 0 too, so its count is 2. And where the
   caller alone holds it, the function has no reference to start from. -/
def building (n : Nat) : Heap := heapOf [.static [], .alloc [.hole], .enter []] |> fun h => h.put 1 (some ⟨.counted n, [.hole]⟩)
example : legal ⟨building 2, [0, 1], [[]]⟩ (.fill 1 [] 0 0) = false := by decide
example : legal ⟨building 1, [0], [[]]⟩ (.fill 1 [] 0 0) = false := by decide

/- *`same_end` needs a run that is not refused.* Code that calls itself twice on the left subtree, and forgets the `dup`:
   the owning code gives it up twice, the borrowed code does not care. -/
def twice (missing : Bool) (_ : Unit) : Walk Unit Bool Nat Unit := .load 0 fun node =>
  if node then .ends 0 3 <| (if missing then id else .dup 1) <| .call 1 () fun a => .call 1 () fun b => .ret (a + b)
  else .ret 1
example : (owned (twice true) nodes 9 () 4 (heapOf heapTree)).1 = .unowned := by decide
example : (owned (twice false) nodes 9 () 4 (heapOf heapTree)).1 = .value 4 := by decide
example : lent (twice true) nodes (heapOf heapTree) 9 () 4 = .value 4 := by decide

/-! ### A frame cell with a heap field (Rule MM4.2, case 1)

   The text, cell 0, belongs to the caller, and a leaf on the caller's frame, cell 1, refers to it. `Valid` refuses such a
   heap, but `lent_live` needs no `Valid`, only that the text is there. Owning code is what breaks: `fx_drop_moved` counts
   nothing for the fields of a frame cell, where the model's `dropMoved` does, so the leaf's reader would own a text that
   nobody counted for it. `Lent.lean` has the cell that only lends. -/

def mixed : Heap := alloc (alloc .empty (.counted 1) [.word]) (.frame 1) [.ref 0]

/-- `fx_drop_moved` as the C code has it. -/
def dropMovedBuilt (h : Heap) (p : Addr) (mask : Nat) : Option Heap :=
  if onFrame h p || kindOf h p == .static then some h else dropMoved h p mask

/-- Reads a leaf's text. -/
def size (_ : Unit) : Walk Unit Nat Nat Unit := .load 0 fun _ => .ends 0 1 <| .load 1 fun n => .drop 1 (.ret n)

example : ¬ (Kind.frame 1).mayPoint .heap := by decide
example : lent size (fun p => if p = 0 then 5 else 0) mixed 1 () 1 = .value 5 := by decide

/- The text is gone, though the caller owns it. -/
example : ((dropMovedBuilt mixed 1 1).bind (drop · 0)).map live = some [(1, .frame 1)] := by decide
example : (((dropMovedBuilt mixed 1 1).bind (drop · 0)).bind (drop · 0)).isNone := by decide

/-! ### Why the calls stay in order -/

inductive Fault where
  | overflow | other
  deriving DecidableEq, Repr

/-- The parameter's variant: 0 a node, whose sum above 7 aborts between the calls; 1 a leaf that counts 7; 2 one at which
    the function calls itself for ever; else one at which it aborts otherwise. -/
def pick (_ : Unit) : Walk Unit Nat Nat Fault := .load 0 fun
  | 0 => .call 1 () fun a => if 1 + a ≤ 7 then .call 2 () fun b => .ret (1 + a + b) else .fail .overflow
  | 1 => .ret 7
  | 2 => .call 0 () .ret
  | _ => .fail .other

/-- The leaves 0 and 1, and their node 2. `second`: the variant of leaf 1. -/
def pair : Heap := heapOf [.alloc [], .alloc [], .alloc [.ref 0, .ref 1]]
def variant (second : Nat) (p : Addr) : Nat := if p = 0 then 1 else if p = 1 then second else 0

def run (second n : Nat) (p : Addr) : End Nat Fault := lent pick (variant second) pair n () p

/-- Side `i` of a fork of the two calls, after `n` rounds: `none` while it runs. -/
def side (second n i : Nat) : Option (_root_.Except Fault Nat) :=
  match run second n i with
  | .value v => some (.ok v)
  | .abort e => some (.error e)
  | _ => none

theorem second_diverges : ∀ n, run 2 n 1 = .timeout
  | 0 => rfl
  | n + 1 => by
    have h := second_diverges n
    have hc : pair.cells 1 = some ⟨.counted 1, []⟩ := by decide
    simp only [run] at h ⊢
    simp [lent, lentIn, pick, variant, h, hc]

/-- **Borrowing is no leave to fork, 1.** In order the function aborts at the checked addition, for any second subtree,
    and never starts the second call. As the side of a fork that call never ends, nor does the join. -/
theorem fork_hangs (n : Nat) : run 2 (n + 2) 2 = .abort .overflow ∧
    Divergence.inLanes (side 2 (n + 1)) 0 2 = none := by
  refine ⟨rfl, ?_⟩
  have : side 2 (n + 1) 1 = none := by simp only [side, second_diverges]
  simp [Divergence.inLanes, List.range'_succ, this]

/-- **2.** Where the second call aborts otherwise, every fork, in whatever order its lanes run, reports that abort: both
    sides are done before the addition is. In order the program stops with the overflow. -/
theorem fork_differs (n : Nat) {es : List Parallel.Event} {s : Parallel.Shared Nat}
    (f : Nat → _root_.Except Fault Nat) (sides : ∀ i, i < 2 → side 3 (n + 1) i = some (f i))
    (r : Parallel.run f .empty es = some s) (all : ∀ i, i ∈ es.map Parallel.Event.index ↔ i < 2) :
    run 3 (n + 2) 2 = .abort .overflow ∧ Parallel.join f 2 s = .error .other := by
  refine ⟨rfl, ?_⟩
  have h0 : f 0 = .ok 7 := (Option.some.inj (sides 0 (by decide))).symm
  have h1 : f 1 = .error .other := (Option.some.inj (sides 1 (by decide))).symm
  rw [Parallel.same_result r all]
  simp [Parallel.sequential, h0, h1, _root_.Except.map]

/- Such a fork exists: the second side runs first, then the first one. -/
def sideOf (i : Nat) : _root_.Except Fault Nat := if i = 0 then .ok 7 else .error .other
example : side 3 1 0 = some (sideOf 0) ∧ side 3 1 1 = some (sideOf 1) := ⟨rfl, rfl⟩
example : (Parallel.run sideOf .empty [.compute 1, .compute 0]).map (Parallel.join sideOf 2) =
    some (.error .other) := rfl

end Examples

end Fixed.Memory.Runtime.Borrow
