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

/- A query fails with 1, and both files it opened (2, then 3) fail to close. -/
example : (cleanup (fun r : Nat => some ⟨10 * r, []⟩) (some ⟨1, []⟩) [2, 3]) =
    (some ⟨1, [30, 20]⟩, [3, 2]) := by decide

/- The query succeeds: the first close that fails is the failure. -/
example : (cleanup (fun r : Nat => some ⟨10 * r, []⟩) none [2, 3]) = (some ⟨30, [20]⟩, [3, 2]) := by decide

end Fixed.Memory.Runtime.Failure
