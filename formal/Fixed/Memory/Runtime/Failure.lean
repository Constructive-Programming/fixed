/- Failures during cleanup (docs/plans/resource-ownership.md, "First failure wins"; Rules E3.3.a and
   Q7.6.b): `fx_abort_suspend`, `fx_abort_resume`, and `Cleanups.cleanupGuarded`, which attempts each
   owned value's release once whatever the others do. -/
namespace Fixed.Memory.Runtime.Failure

/-- A pending failure with those attached to it, which `fx_abort_resume` keeps flat. -/
structure Failure (α : Type) where
  primary : α
  suppressed : List α
  deriving DecidableEq, Repr

/-- The failures of an outcome, first to last. -/
def Failure.all : Option (Failure α) → List α
  | none => []
  | some f => f.primary :: f.suppressed

/-- `fx_abort_resume`: `kept` was set aside, `later` escaped the cleanup. -/
def resume (kept later : Option (Failure α)) : Option (Failure α) :=
  match kept, later with
  | none, later => later
  | kept, none => kept
  | some k, some l => some ⟨k.primary, k.suppressed ++ l.primary :: l.suppressed⟩

/-- `cleanupGuarded`: release `owned`, given in acquisition order, last first. `release` says how
    each attempt ends; the second result is what was attempted, in order. -/
def cleanup (release : ρ → Option (Failure α)) (pending : Option (Failure α)) :
    List ρ → Option (Failure α) × List ρ
  | owned => owned.reverse.foldl (fun (p, done) r => (resume p (release r), done ++ [r])) (pending, [])

theorem resume_all (kept later : Option (Failure α)) :
    Failure.all (resume kept later) = Failure.all kept ++ Failure.all later := by
  cases kept <;> cases later <;> simp [resume, Failure.all]

theorem foldl_all (release : ρ → Option (Failure α)) : ∀ (rs : List ρ) p done,
    let out := rs.foldl (fun (p, done) r => (resume p (release r), done ++ [r])) (p, done)
    Failure.all out.1 = Failure.all p ++ rs.flatMap (fun r => Failure.all (release r)) ∧
      out.2 = done ++ rs
  | [], _, _ => by simp
  | r :: rs, p, done => by
    have ⟨h1, h2⟩ := foldl_all release rs (resume p (release r)) (done ++ [r])
    exact ⟨by simp only [List.foldl_cons, h1, resume_all]; simp, by simp only [List.foldl_cons, h2]; simp⟩

/-- Every owned value is attempted exactly once, in reverse acquisition order, whatever fails. -/
theorem cleanup_attempts (release : ρ → Option (Failure α)) (pending) (owned : List ρ) :
    (cleanup release pending owned).2 = owned.reverse := by
  simpa [cleanup] using (foldl_all release owned.reverse pending []).2

/-- No failure is lost, none is repeated, and they stay in the order they occurred. -/
theorem cleanup_all (release : ρ → Option (Failure α)) (pending) (owned : List ρ) :
    Failure.all (cleanup release pending owned).1 =
      Failure.all pending ++ owned.reverse.flatMap (fun r => Failure.all (release r)) := by
  simpa [cleanup] using (foldl_all release owned.reverse pending []).1

/-- The first failure wins: a pending one stays primary, with what was attached to it in front. -/
theorem cleanup_primary (release : ρ → Option (Failure α)) (f : Failure α) (owned : List ρ) :
    (cleanup release (some f) owned).1 =
      some ⟨f.primary, f.suppressed ++ owned.reverse.flatMap (fun r => Failure.all (release r))⟩ := by
  have := cleanup_all release (some f) owned
  cases h : (cleanup release (some f) owned).1 with
  | none => simp [h, Failure.all] at this
  | some g =>
    obtain ⟨p, s⟩ := g
    simp only [h, Failure.all, List.cons_append, List.cons.injEq] at this
    rw [this.1, this.2]; rfl

/-- The runtime's record: the pending failure, and those `fx_abort_suspend` set aside, last first. -/
structure Record (α : Type) where
  pending : Option (Failure α)
  kept : List (Option (Failure α))

inductive Op (α : Type) where
  /-- `fx_abort`, `fx_abort_suspend` and `fx_abort_resume`. -/
  | abort (e : α) | suspend | resume
  deriving Repr

/-- A failure is recorded only while none is pending: the code tests for one after each call. -/
def Record.step (r : Record α) : Op α → Option (Record α)
  | .abort e => if r.pending.isNone then some { r with pending := some ⟨e, []⟩ } else none
  | .suspend => some ⟨none, r.pending :: r.kept⟩
  | .resume => match r.kept with
    | k :: ks => some ⟨Failure.resume k r.pending, ks⟩
    | [] => none

/-- One step of `cleanupGuarded`: suspend, a release that ends with `later`, resume. -/
theorem guarded (r : Record α) (later : Option (Failure α)) :
    (r.step .suspend).bind (fun s => { s with pending := later }.step .resume) =
      some ⟨resume r.pending later, r.kept⟩ := rfl

/-! ### In memory

A failure is one cell: its payload, its effect, and a link (`next`). The primary's link leads to the failures attached
to it, **last first**, the order in which a clause releases them (Rule Q7.6.b). So attaching a later failure writes three
links and walks only what is attached to that one. `fx_abort_suspend` hands the pending cell to the function that runs
the cleanup, which gives it back with `fx_abort_resume`: the runtime keeps no stack of its own. -/

/-- The cells from `p` along the links are `cs`. -/
def Chain (next : Nat → Option Nat) : Option Nat → List Nat → Prop
  | p, [] => p = none
  | p, c :: cs => p = some c ∧ Chain next (next c) cs

/-- One link written. -/
def link (next : Nat → Option Nat) (a : Nat) (to : Option Nat) : Nat → Option Nat :=
  fun c => if c = a then to else next c

/-- What `fx_abort_resume` writes where a failure `later` escaped the cleanup and `kept` was pending. `atEnd` is the
    last cell attached to `later`, if it has any. -/
def attach (next : Nat → Option Nat) (kept later : Nat) (atEnd : Option Nat) : Nat → Option Nat :=
  let written := link next later (next kept)
  match atEnd with
  | none => link written kept (some later)
  | some e => link (link written e (some later)) kept (next later)

/-- The failure whose primary is cell `p`, with `cs` along its link. -/
def Holds (next : Nat → Option Nat) (p : Nat) (cs : List Nat) : Prop := Chain next (next p) cs

/-- The failure of the model that a primary and its cells stand for. -/
def shown (p : Nat) (cs : List Nat) : Failure Nat := ⟨p, cs.reverse⟩

theorem Chain.link_other {next : Nat → Option Nat} {a : Nat} {to : Option Nat} :
    ∀ {p cs}, a ∉ cs → Chain next p cs → Chain (link next a to) p cs
  | _, [], _, h => h
  | _, c :: cs, ha, ⟨hp, h⟩ => by
    have hc : c ≠ a := fun e => ha (e ▸ List.mem_cons_self ..)
    refine ⟨hp, ?_⟩
    have : link next a to c = next c := by simp [link, hc]
    rw [this]
    exact Chain.link_other (fun m => ha (List.mem_cons_of_mem _ m)) h

/-- The last link of a chain written: what it now leads to follows the chain. -/
theorem Chain.link_last {next : Nat → Option Nat} {e : Nat} {to : Option Nat} {ds : List Nat}
    (hd : Chain (link next e to) to ds) :
    ∀ {p cs}, e ∉ cs → Chain next p (cs ++ [e]) → Chain (link next e to) p (cs ++ e :: ds)
  | _, [], _, ⟨hp, _⟩ => ⟨hp, by simpa [link] using hd⟩
  | _, c :: cs, he, ⟨hp, h⟩ => by
    have hc : c ≠ e := fun x => he (x ▸ List.mem_cons_self ..)
    refine ⟨hp, ?_⟩
    have : link next e to c = next c := by simp [link, hc]
    rw [this]
    exact Chain.link_last hd (fun m => he (List.mem_cons_of_mem _ m)) h

/-- `attach` writes what `resume` says, whatever is attached to either failure. The premises are what one owner per
    cell gives: no cell is in two failures, or twice in one. -/
theorem attach_holds {next : Nat → Option Nat} {kept later : Nat} {ks ls : List Nat} {atEnd : Option Nat}
    (hk : Holds next kept ks) (hl : Holds next later ls) (last : atEnd = ls.getLast?)
    (apart : (kept :: ks ++ later :: ls).Nodup) :
    ∃ cs, Holds (attach next kept later atEnd) kept cs ∧
      resume (some (shown kept ks)) (some (shown later ls)) = some (shown kept cs) := by
  refine ⟨ls ++ later :: ks, ?_, by simp [resume, shown]⟩
  simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, not_or, List.nodup_append] at apart
  obtain ⟨⟨kks, kl, kls⟩, _, ⟨lls, nls⟩, dis⟩ := apart
  have lks : later ∉ ks := fun m => dis _ m _ (Or.inl rfl) rfl
  have base : Chain (link next later (next kept)) (next kept) ks := Chain.link_other lks hk
  rcases List.eq_nil_or_concat ls with rfl | ⟨front, e, rfl⟩
  · subst last
    simp only [Holds, attach, List.getLast?_nil, List.nil_append]
    refine ⟨by simp [link], ?_⟩
    have : link (link next later (next kept)) kept (some later) later = next kept := by simp [link, Ne.symm kl]
    rw [this]
    exact Chain.link_other kks base
  · have hlast : atEnd = some e := by simpa using last
    subst hlast
    have el : later ≠ e := fun x => lls (by simp [x])
    have eks : e ∉ ks := fun m => dis _ m _ (Or.inr (by simp)) rfl
    have ef : e ∉ front := by
      intro m
      have := List.nodup_append.mp (by simpa using nls : (front ++ [e]).Nodup)
      exact this.2.2 _ m _ (List.mem_singleton.mpr rfl) rfl
    have old : Chain (link next later (next kept)) (next later) (front ++ [e]) :=
      Chain.link_other (by simpa using lls) (by simpa [Holds] using hl)
    have rest : Chain (link (link next later (next kept)) e (some later)) (some later) (later :: ks) := by
      refine ⟨rfl, ?_⟩
      have : link (link next later (next kept)) e (some later) later = next kept := by simp [link, el]
      rw [this]
      exact Chain.link_other eks base
    have all := Chain.link_last rest ef old
    have kall : kept ∉ front ++ e :: later :: ks := by
      simp only [List.concat_eq_append, List.mem_append, List.mem_singleton, not_or] at kls
      simp [kls.1, kls.2, kl, kks]
    have := Chain.link_other (to := next later) kall all
    simpa [Holds, attach, link] using this

/- A query fails with 1, and both files it opened (2, then 3) fail to close. -/
example : (cleanup (fun r : Nat => some ⟨10 * r, []⟩) (some ⟨1, []⟩) [2, 3]) =
    (some ⟨1, [30, 20]⟩, [3, 2]) := by decide

/- The query succeeds: the first close that fails is the failure. -/
example : (cleanup (fun r : Nat => some ⟨10 * r, []⟩) none [2, 3]) = (some ⟨30, [20]⟩, [3, 2]) := by decide

end Fixed.Memory.Runtime.Failure
