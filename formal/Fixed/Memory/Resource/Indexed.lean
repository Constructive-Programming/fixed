import Fixed.Indexed
import Fixed.Memory.Resource.Progress

/- Programs with indexed types on the reference-counted machine. The machine runs the term that
   `Indexed.Term.inst` gives, so it has no rule for an index name, a premise or a call's solution. -/
namespace Fixed.Indexed

theorem inst_closedAt (h : HasType fs Φ Γ e a) (hc : ∀ g ξ, ClosedAt 0 (code g ξ))
    (hΓ : ∀ m, n ≤ m → Γ m = none) : ClosedAt n (e.inst code ξ) := by
  induction h generalizing n with
  | var h => exact Nat.lt_of_not_le fun hm => nomatch (hΓ _ hm).symm.trans h
  | unit | bool | idx _ | vec => trivial
  | lam _ ih =>
    refine ih fun m hm => ?_
    cases m with
    | zero => omega
    | succ m => exact hΓ m (Nat.le_of_succ_le_succ hm)
  | app _ _ ihf ihx => exact ⟨ihf hΓ, ihx hΓ⟩
  | ite _ _ _ ihc iht ihf => exact ⟨ihc hΓ, iht hΓ, ihf hΓ⟩
  | read _ _ ihv ihi => exact ⟨ihv hΓ, ihi hΓ⟩
  | sameSize _ _ _ _ ihx ihy iht ihf => exact ⟨ihx hΓ, ihy hΓ, iht hΓ, ihf hΓ⟩
  | absurd _ ih => exact ih hΓ
  | call => exact (hc _ _).weaken (Nat.zero_le n)
  | conv _ _ ih => exact ih hΓ

theorem link_closedAt (h : Accepted fs) : ∀ g ξ, ClosedAt 0 (link fs g ξ) := by
  induction fs with
  | nil => intro g ξ; trivial
  | cons f fs ih =>
    intro g ξ
    cases g with
    | zero => exact inst_closedAt h.1 (ih h.2) fun _ _ => rfl
    | succ g => exact ih h.2 g ξ

end Fixed.Indexed

namespace Fixed.Memory.Resource
open Fixed.Indexed (Accepted link)

theorem indexed_config (hfs : Accepted fs) (h : Indexed.HasType fs [] Indexed.closed e a)
    (ξ : Indexed.Sizes) :
    TypedConfig initial (ofCore (e.inst (link fs) ξ)) (e.inst (link fs) ξ) (a.inst ξ) :=
  ⟨initial_config _,
    ofCore_erasureValid (Indexed.inst_closedAt h (Indexed.link_closedAt hfs) fun _ _ => rfl),
    Indexed.inst_typing h (Indexed.link_typing hfs) ξ (by intro p hp; cases hp)⟩

/-- An accepted program ends in a value or runs out of fuel. It is never stuck, as at a read past
    the end, and never refused by the rules of the counts. -/
theorem indexed_runChecked_good (hfs : Accepted fs)
    (h : Indexed.HasType fs [] Indexed.closed e a) (ξ : Indexed.Sizes) (fuel : Nat) :
    OutcomeGood (runChecked initial (ofCore (e.inst (link fs) ξ)) fuel) :=
  runChecked_good (indexed_config hfs h ξ) fuel

end Fixed.Memory.Resource
