/- What an interface has to carry (`docs/feature-matrix.md`, cut 7).

   A package is compiled once, and an importer sees its interface only. A generic function takes a witness for each
   bound of a type parameter (`spec/compilation_model.md` Rule CM4.1). Values of two types may be the same bits, so
   what the arguments are does not say which witness it is. -/
namespace Fixed.Packages

/-- `pub fn f(x: A is Show) -> String`: its code, given the witness. -/
def shared {Rep Str : Type} (witness : Rep → Str) (x : Rep) : Str := witness x

/-- **An export without the witness cannot be right**: two types with one representation that show a value in
    two ways leave no code that serves both. The interface has to name the witness, and the importer to pass it. -/
theorem export_needs_witness {Rep Str : Type} {w1 w2 : Rep → Str} {x : Rep} (differ : w1 x ≠ w2 x) :
    ¬∃ exported : Rep → Str, ∀ w ∈ [w1, w2], ∀ x, exported x = shared w x := by
  rintro ⟨f, h⟩
  exact differ ((h w1 (by simp) x).symm.trans (h w2 (by simp) x))

/-- What is proved of a generic function for every witness that keeps the laws holds of each use of it: facts of its
    body may be used at the type of the call (`spec/effects.md` Rule E3.6.e.13). -/
theorem at_instance {W Arg : Type} {laws : W → Prop} {goal : W → Arg → Prop} (h : ∀ w, laws w → ∀ x, goal w x)
    {w : W} (hw : laws w) (x : Arg) : goal w x := h w hw x

/-! ## Releases -/

/-- The end of a scope of an importer: it releases what it owns and *sees* to be a resource. -/
def released {T : Type} (sees : T → Bool) (owned : List T) : List T := owned.filter sees

/-- **An importer releases all resources exactly if it sees them all**: one satisfaction of `Resource`
    that the interface leaves out, on a type that it may own, is a release that is lost. -/
theorem all_released {T : Type} (resource sees : T → Bool) (honest : ∀ t, sees t = true → resource t = true) :
    (∀ owned, released sees owned = owned.filter resource) ↔ ∀ t, resource t = true → sees t = true := by
  constructor
  · intro h t ht
    have := h [t]
    simp only [released, List.filter_cons, List.filter_nil, ht, ite_true] at this
    split at this
    · assumption
    · cases this
  · intro h owned
    refine List.filter_congr fun t _ => ?_
    cases hr : resource t with
    | true => exact h t hr
    | false => cases hs : sees t with
      | false => rfl
      | true => rw [honest t hs] at hr; cases hr

end Fixed.Packages
