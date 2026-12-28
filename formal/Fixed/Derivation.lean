/- The laws of a derivation on two values, shown once for its step (`spec/stdlib.md` Rule S4.7.d;
   `docs/decisions/P11-metaprogramming.md`, §7). A default body
   `self.foldFieldsWith(other, field, () -> true, (_, _) -> false)` gives every data type a member of
   `bool`. Where `field` keeps three laws, which speak of one field and of an unknown value `r` for the
   fields left, that member is an equivalence on every type. -/
namespace Fixed.Derivation

/-- What `Eq` states of `==`. -/
structure Laws {A : Type} (eq : A → A → Bool) : Prop where
  reflexive : ∀ a, eq a a = true
  symmetric : ∀ a b, eq a b = eq b a
  transitive : ∀ a b c, eq a b = true → eq b c = true → eq a c = true

/-- A step `field(a: F is Eq, b: F, rest: () -> bool)`: `F` with its `==`, two values, and what `rest()` gives. -/
abbrev Step := (F : Type) → (F → F → Bool) → F → F → Bool → Bool

/-- The props of the prelude on `sameField`, for any step. -/
structure StepLaws (field : Step) : Prop where
  reflexive : ∀ F eq, Laws eq → ∀ a : F, field F eq a a true = true
  symmetric : ∀ F eq, Laws eq → ∀ (a b : F) r, field F eq a b r = field F eq b a r
  transitive : ∀ F eq, Laws eq → ∀ (a b c : F) r s t, (r = true → s = true → t = true) →
    field F eq a b r = true → field F eq b c s = true → field F eq a c t = true

/-- The fields of a variant, whose types are the list. -/
def Fields {K : Type} (T : K → Type) : List K → Type
  | [] => Unit
  | k :: ks => T k × Fields T ks

/-- The types of a program, by a name `k`. One is primitive, with an equality that keeps the laws, or is data: a value
    is taken apart into its variant and the fields of it, of any of these types, itself among them. -/
inductive Shape {K : Type} (T : K → Type) (A : Type) where
  | primitive (eq : A → A → Bool) (laws : Laws eq)
  | data (variant : Nat → List K) (apart : A → (i : Nat) × Fields T (variant i))

section
variable {K : Type} {T : K → Type}

/-- `field(a1, b1, () -> field(a2, b2, () -> true))`. -/
def chained (field : Step) (eq : (k : K) → T k → T k → Bool) : (ks : List K) → Fields T ks → Fields T ks → Bool
  | [], _, _ => true
  | k :: ks, (a, as), (b, bs) => field (T k) (eq k) a b (chained field eq ks as bs)

/-- `foldFieldsWith` on two values that are taken apart: `false` for two variants. -/
def together (field : Step) (eq : (k : K) → T k → T k → Bool) {variant : Nat → List K}
    (a b : (i : Nat) × Fields T (variant i)) : Bool :=
  if h : a.1 = b.1 then chained field eq _ (h ▸ a.2) b.2 else false

/-- The member of one type, from the members `eq` of the types of its fields. -/
def Shape.same (field : Step) (eq : (k : K) → T k → T k → Bool) {A : Type} : Shape T A → A → A → Bool
  | .primitive own _ => own
  | .data _ apart => fun a b => together field eq (apart a) (apart b)

/-- The derived member of each type, down to `n` values inside each other; below it says `true`. -/
def derived (field : Step) (shape : (k : K) → Shape T (T k)) : Nat → (k : K) → T k → T k → Bool
  | 0 => fun _ _ _ => true
  | n + 1 => fun k => (shape k).same field (derived field shape n)

variable {field : Step} (step : StepLaws field)
include step

/-- **The induction over the fields.** -/
theorem chained_laws {eq : (k : K) → T k → T k → Bool} (each : ∀ k, Laws (eq k)) :
    ∀ ks, Laws (chained field eq ks)
  | [] => ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | k :: ks =>
    have rest := chained_laws each ks
    { reflexive := fun (a, as) => by
        simp only [chained, rest.reflexive as]; exact step.reflexive _ _ (each k) a
      symmetric := fun (a, as) (b, bs) => by
        simp only [chained, rest.symmetric as bs]; exact step.symmetric _ _ (each k) a b _
      transitive := fun (a, as) (b, bs) (c, cs) =>
        step.transitive _ _ (each k) a b c _ _ _ (rest.transitive as bs cs) }

theorem together_laws {eq : (k : K) → T k → T k → Bool} (each : ∀ k, Laws (eq k)) {variant : Nat → List K} :
    Laws (together field eq (variant := variant)) where
  reflexive a := by simp [together, (chained_laws step each _).reflexive]
  symmetric := fun ⟨i, a⟩ ⟨j, b⟩ => by
    by_cases h : i = j
    · subst h; simpa [together] using (chained_laws step each _).symmetric a b
    · simp [together, h, Ne.symm h]
  transitive := fun ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩ => by
    by_cases h : i = j
    · subst h
      by_cases g : i = k
      · subst g; simpa [together] using (chained_laws step each _).transitive a b c
      · simp [together, g]
    · simp [together, h]

/-- The derived member keeps the laws at every depth: the induction over the values inside each other. -/
theorem derived_laws (shape : (k : K) → Shape T (T k)) : ∀ n k, Laws (derived field shape n k)
  | 0, _ => ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | n + 1, k => by
    show Laws ((shape k).same field (derived field shape n))
    cases shape k with
    | primitive _ laws => exact laws
    | data variant _ =>
      have inner := together_laws step (derived_laws shape n) (variant := variant)
      exact ⟨fun _ => inner.reflexive _, fun _ _ => inner.symmetric _ _, fun _ _ _ => inner.transitive _ _ _⟩

/-- **The laws of the step are those of the member, on every type.** `eq` is what the program computes: on two values,
    what `derived` says from some depth on, since the values end. -/
theorem laws (shape : (k : K) → Shape T (T k)) (eq : (k : K) → T k → T k → Bool)
    (ends : ∀ k a b, ∃ d, ∀ n, d ≤ n → derived field shape n k a b = eq k a b) (k : K) : Laws (eq k) where
  reflexive a := by
    obtain ⟨d, h⟩ := ends k a a
    rw [← h d (Nat.le_refl d)]; exact (derived_laws step shape d k).reflexive a
  symmetric a b := by
    obtain ⟨d, h⟩ := ends k a b
    obtain ⟨e, g⟩ := ends k b a
    rw [← h (max d e) (Nat.le_max_left ..), ← g (max d e) (Nat.le_max_right ..)]
    exact (derived_laws step shape _ k).symmetric a b
  transitive a b c := by
    obtain ⟨d, h⟩ := ends k a b
    obtain ⟨e, g⟩ := ends k b c
    obtain ⟨f, l⟩ := ends k a c
    have m := (derived_laws step shape (max d (max e f)) k).transitive a b c
    rwa [h _ (by omega), g _ (by omega), l _ (by omega)] at m

end

/-- `sameField` of the prelude. -/
def sameField : Step := fun _ eq a b rest => if eq a b then rest else false

theorem sameField_laws : StepLaws sameField where
  reflexive _ _ laws a := by simp [sameField, laws.reflexive a]
  symmetric _ _ laws a b r := by simp [sameField, laws.symmetric a b]
  transitive F eq laws a b c r s t rests := by
    simp only [sameField]
    intro h g
    split at h <;> split at g <;> simp_all
    exact laws.transitive a b c ‹_› ‹_›

/-- `sameEach` of the prelude. The laws alone do not say it: a step that forgets `rest` keeps them. -/
theorem sameField_each {F : Type} (eq : F → F → Bool) (a b : F) (r : Bool) :
    sameField F eq a b r = (eq a b && r) := by
  simp only [sameField]; cases eq a b <;> rfl

/-- Each field of the one is equal to the same field of the other. -/
def Each {K : Type} {T : K → Type} (eq : (k : K) → T k → T k → Bool) : (ks : List K) → Fields T ks → Fields T ks → Prop
  | [], _, _ => True
  | k :: ks, (a, as), (b, bs) => eq k a b = true ∧ Each eq ks as bs

/-- **Two values of one variant are equal exactly if each field is** (`spec/properties.md` Rule P3.2.b). -/
theorem same_fields {K : Type} {T : K → Type} (eq : (k : K) → T k → T k → Bool) :
    ∀ ks (a b : Fields T ks), chained sameField eq ks a b = true ↔ Each eq ks a b
  | [], _, _ => ⟨fun _ => trivial, fun _ => rfl⟩
  | k :: ks, (a, as), (b, bs) => by
    simp only [chained, Each, sameField_each, Bool.and_eq_true, same_fields eq ks as bs]

/-- **`differ` has no other choice than `false`**: an equivalence that says `true` of two variants says it of each two
    values of either, whatever their fields. -/
theorem differ_joins {A : Type} {eq : A → A → Bool} (laws : Laws eq) {a a' b : A}
    (h : eq a b = true) (h' : eq a' b = true) : eq a a' = true :=
  laws.transitive a b a' h (laws.symmetric a' b ▸ h')

end Fixed.Derivation
