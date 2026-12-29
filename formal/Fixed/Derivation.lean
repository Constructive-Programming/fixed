/- The laws of a derivation on two values, shown once for its step (`spec/stdlib.md` Rule S4.7.d;
   `docs/decisions/P11-metaprogramming.md`, §7). A default body
   `self.foldFieldsWith(other, field, () -> true, (_, _) -> false)` gives every data type a member of
   `bool`. Where `field` keeps three laws, which speak of one field and of an unknown value `r` for the
   fields left, that member is an equivalence on every type. The second part says the same of `compare` and
   `orderField`: a total order. -/
namespace Fixed.Derivation

/-- What `Eq` states of `==`. -/
structure Laws {A : Type} (eq : A → A → Bool) : Prop where
  reflexive : ∀ a, eq a a = true
  symmetric : ∀ a b, eq a b = eq b a
  transitive : ∀ a b c, eq a b = true → eq b c = true → eq a c = true

/-- A step `field(a: F is Eq, b: F, rest: () -> bool)`: `F` with its `==`, two values, and what `rest()` gives. `R` is
    `bool`, or `Order` for a `compare`. -/
abbrev Step (R : Type) := (F : Type) → (F → F → R) → F → F → R → R

/-- The props of the prelude on `sameField`, for any step. -/
structure StepLaws (field : Step Bool) : Prop where
  reflexive : ∀ F eq, Laws eq → ∀ a : F, field F eq a a true = true
  symmetric : ∀ F eq, Laws eq → ∀ (a b : F) r, field F eq a b r = field F eq b a r
  transitive : ∀ F eq, Laws eq → ∀ (a b c : F) r s t, (r = true → s = true → t = true) →
    field F eq a b r = true → field F eq b c s = true → field F eq a c t = true

/-- The fields of a variant, whose types are the list. -/
def Fields {K : Type} (T : K → Type) : List K → Type
  | [] => Unit
  | k :: ks => T k × Fields T ks

/-- The types of a program, by a name `k`. One is primitive, with a member that keeps the laws `L`, or is data: a value
    is taken apart into its variant and the fields of it, of any of these types, itself among them. -/
inductive Shape {K : Type} (T : K → Type) {R : Type} (L : {A : Type} → (A → A → R) → Prop) (A : Type) where
  | primitive (own : A → A → R) (laws : L own)
  | data (variant : Nat → List K) (apart : A → (i : Nat) × Fields T (variant i))

section
variable {K : Type} {T : K → Type} {R : Type} {L : {A : Type} → (A → A → R) → Prop}
  (field : Step R) (done : R) (differ : Nat → Nat → R)

/-- `field(a1, b1, () -> field(a2, b2, () -> done))`. -/
def chained (each : (k : K) → T k → T k → R) : (ks : List K) → Fields T ks → Fields T ks → R
  | [], _, _ => done
  | k :: ks, (a, as), (b, bs) => field (T k) (each k) a b (chained each ks as bs)

/-- `foldFieldsWith` on two values that are taken apart: `differ` for two variants. -/
def together (each : (k : K) → T k → T k → R) {variant : Nat → List K}
    (a b : (i : Nat) × Fields T (variant i)) : R :=
  if h : a.1 = b.1 then chained field done each _ (h ▸ a.2) b.2 else differ a.1 b.1

/-- The member of one type, from the members `each` of the types of its fields. -/
def Shape.member (each : (k : K) → T k → T k → R) {A : Type} : Shape T L A → A → A → R
  | .primitive own _ => own
  | .data _ apart => fun a b => together field done differ each (apart a) (apart b)

/-- The derived member of each type, down to `n` values inside each other; below it says `done`. -/
def derived (shape : (k : K) → Shape T L (T k)) : Nat → (k : K) → T k → T k → R
  | 0 => fun _ _ _ => done
  | n + 1 => fun k => (shape k).member field done differ (derived shape n)

/-- `member` is what the program computes: on two values, what `derived` says from some depth on, since values end. -/
def Ends (shape : (k : K) → Shape T L (T k)) (member : (k : K) → T k → T k → R) : Prop :=
  ∀ k a b, ∃ d, ∀ n, d ≤ n → derived field done differ shape n k a b = member k a b

end

/-! ### `==` -/

section
variable {K : Type} {T : K → Type} {field : Step Bool} (step : StepLaws field)
include step

/-- `foldFieldsWith(other, field, () -> true, (_, _) -> false)`. -/
local notation "same" => derived field true (fun _ _ => false)

/-- **The induction over the fields.** -/
theorem chained_laws {eq : (k : K) → T k → T k → Bool} (each : ∀ k, Laws (eq k)) :
    ∀ ks, Laws (chained field true eq ks)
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
    Laws (together field true (fun _ _ => false) eq (variant := variant)) where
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
theorem derived_laws (shape : (k : K) → Shape T Laws (T k)) : ∀ n k, Laws (same shape n k)
  | 0, _ => ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | n + 1, k => by
    show Laws ((shape k).member field true (fun _ _ => false) (same shape n))
    cases shape k with
    | primitive _ laws => exact laws
    | data variant _ =>
      have inner := together_laws step (derived_laws shape n) (variant := variant)
      exact ⟨fun _ => inner.reflexive _, fun _ _ => inner.symmetric _ _, fun _ _ _ => inner.transitive _ _ _⟩

/-- **The laws of the step are those of the member, on every type.** -/
theorem laws (shape : (k : K) → Shape T Laws (T k)) (eq : (k : K) → T k → T k → Bool)
    (ends : Ends field true (fun _ _ => false) shape eq) (k : K) : Laws (eq k) where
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
def sameField : Step Bool := fun _ eq a b rest => if eq a b then rest else false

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
    ∀ ks (a b : Fields T ks), chained sameField true eq ks a b = true ↔ Each eq ks a b
  | [], _, _ => ⟨fun _ => trivial, fun _ => rfl⟩
  | k :: ks, (a, as), (b, bs) => by
    simp only [chained, Each, sameField_each, Bool.and_eq_true, same_fields eq ks as bs]

/-- **`differ` has no other choice than `false`**: an equivalence that says `true` of two variants says it of each two
    values of either, whatever their fields. -/
theorem differ_joins {A : Type} {eq : A → A → Bool} (laws : Laws eq) {a a' b : A}
    (h : eq a b = true) (h' : eq a' b = true) : eq a a' = true :=
  laws.transitive a b a' h (laws.symmetric a' b ▸ h')

/-! ### `compare` -/

/-- The prelude's `Order`. -/
inductive Order where
  | less | equal | greater
  deriving DecidableEq

/-- `o.fold(() -> Order.Greater, () -> Order.Equal, () -> Order.Less)`. -/
def Order.reversed : Order → Order
  | .less => .greater | .equal => .equal | .greater => .less

/-- `o.fold(() -> Order.Less, () -> next, () -> Order.Greater)`. -/
def Order.andThen (o next : Order) : Order :=
  match o with
  | .less => .less | .equal => next | .greater => .greater

/-- A `compare` whose answers fit together: the other way round it says the reverse, and of three values in order it
    says of the first and the last what it says of the first two that differ. -/
structure Orders {A : Type} (cmp : A → A → Order) : Prop where
  reversed : ∀ a b, cmp b a = (cmp a b).reversed
  transitive : ∀ a b c, cmp a b ≠ .greater → cmp b c ≠ .greater → cmp a c = (cmp a b).andThen (cmp b c)

/-- The props of the prelude on `orderField`, for any step. -/
structure OrderStep (field : Step Order) : Prop where
  reversed : ∀ F cmp, Orders cmp → ∀ (a b : F) r, field F cmp b a r.reversed = (field F cmp a b r).reversed
  transitive : ∀ F cmp, Orders cmp → ∀ (a b c : F) r s t, (r ≠ .greater → s ≠ .greater → t = r.andThen s) →
    field F cmp a b r ≠ .greater → field F cmp b c s ≠ .greater →
    field F cmp a c t = (field F cmp a b r).andThen (field F cmp b c s)

/-- `(i, j) -> if i < j: Order.Less else: Order.Greater`. -/
def byVariant (i j : Nat) : Order := if i < j then .less else .greater

section
variable {K : Type} {T : K → Type} {field : Step Order} (step : OrderStep field)
include step

theorem chained_orders {cmp : (k : K) → T k → T k → Order} (each : ∀ k, Orders (cmp k)) :
    ∀ ks, Orders (chained field .equal cmp ks)
  | [] => ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | k :: ks =>
    have rest := chained_orders each ks
    { reversed := fun (a, as) (b, bs) => by
        simp only [chained, rest.reversed as bs]; exact step.reversed _ _ (each k) a b _
      transitive := fun (a, as) (b, bs) (c, cs) =>
        step.transitive _ _ (each k) a b c _ _ _ (rest.transitive as bs cs) }

theorem together_orders {cmp : (k : K) → T k → T k → Order} (each : ∀ k, Orders (cmp k)) {variant : Nat → List K} :
    Orders (together field .equal byVariant cmp (variant := variant)) where
  reversed := fun ⟨i, a⟩ ⟨j, b⟩ => by
    by_cases h : i = j
    · subst h; simpa [together] using (chained_orders step each _).reversed a b
    · simp only [together, h, Ne.symm h, dite_false, byVariant]
      by_cases g : i < j
      · simp [g, Nat.lt_asymm g, Order.reversed]
      · have : j < i := by omega
        simp [g, this, Order.reversed]
  transitive := fun ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩ => by
    by_cases h : i = j
    · subst h
      by_cases g : i = k
      · subst g; simpa [together] using (chained_orders step each _).transitive a b c
      · by_cases l : i < k
        · simp only [together, g, dite_false, dite_true, byVariant, l, ite_true]
          intro first _
          revert first
          cases chained field .equal cmp (variant i) a b <;> simp [Order.andThen]
        · simp [together, g, byVariant, l]
    · by_cases l : i < j
      · by_cases g : j = k
        · subst g; simp [together, h, byVariant, l, Order.andThen]
        · by_cases m : j < k
          · have n : i < k := Nat.lt_trans l m
            simp [together, h, g, Nat.ne_of_lt n, byVariant, l, m, n, Order.andThen]
          · simp [together, g, byVariant, m]
      · simp [together, h, byVariant, l]

theorem derived_orders (shape : (k : K) → Shape T Orders (T k)) : ∀ n k, Orders (derived field .equal byVariant shape n k)
  | 0, _ => ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | n + 1, k => by
    show Orders ((shape k).member field .equal byVariant (derived field .equal byVariant shape n))
    cases shape k with
    | primitive _ laws => exact laws
    | data variant _ =>
      have inner := together_orders step (derived_orders shape n) (variant := variant)
      exact ⟨fun _ _ => inner.reversed _ _, fun _ _ _ => inner.transitive _ _ _⟩

/-- **A step that keeps the two laws makes an order of every type.** -/
theorem orders (shape : (k : K) → Shape T Orders (T k)) (cmp : (k : K) → T k → T k → Order)
    (ends : Ends field .equal byVariant shape cmp) (k : K) : Orders (cmp k) where
  reversed a b := by
    obtain ⟨d, h⟩ := ends k b a
    obtain ⟨e, g⟩ := ends k a b
    rw [← h (max d e) (Nat.le_max_left ..), ← g (max d e) (Nat.le_max_right ..)]
    exact (derived_orders step shape _ k).reversed a b
  transitive a b c := by
    obtain ⟨d, h⟩ := ends k a b
    obtain ⟨e, g⟩ := ends k b c
    obtain ⟨f, l⟩ := ends k a c
    have m := (derived_orders step shape (max d (max e f)) k).transitive a b c
    rwa [h _ (by omega), g _ (by omega), l _ (by omega)] at m

end

/-- `orderField` of the prelude. -/
def orderField : Step Order := fun _ cmp a b rest => (cmp a b).andThen rest

theorem orderField_laws : OrderStep orderField where
  reversed _ _ laws a b r := by
    simp only [orderField, laws.reversed a b]; cases ‹_ → _ → Order› a b <;> rfl
  transitive F cmp laws a b c r s t rests := by
    simp only [orderField]
    have h := laws.transitive a b c
    revert h
    cases cmp a b <;> cases cmp b c <;> cases r <;> cases s <;> simp_all [Order.andThen]

/-- `orderEach` of the prelude: the field decides where it is not equal, and the others where it is. The laws alone do
    not say it, since a step that asks `rest` first keeps them. -/
theorem orderField_each {F : Type} (cmp : F → F → Order) (a b : F) (r : Order) :
    orderField F cmp a b r = if cmp a b = .less then .less else if cmp a b = .equal then r else .greater := by
  simp only [orderField]; cases cmp a b <;> rfl

/-- The shapes of the types of a program for `compare` and for `==`: a primitive `compare` says `Equal` where the
    primitive `==` holds, and data is taken apart in one way. -/
inductive Agree {K : Type} {T : K → Type} {A : Type} : Shape T Orders A → Shape T Laws A → Prop where
  | primitive {cmp eq} (o : Orders cmp) (l : Laws eq) (equal : ∀ a b, cmp a b = .equal ↔ eq a b = true) :
      Agree (.primitive cmp o) (.primitive eq l)
  | data (variant : Nat → List K) (apart : A → (i : Nat) × Fields T (variant i)) :
      Agree (.data variant apart) (.data variant apart)

section
variable {K : Type} {T : K → Type}

theorem chained_agree {cmp : (k : K) → T k → T k → Order} {eq : (k : K) → T k → T k → Bool}
    (each : ∀ k a b, cmp k a b = .equal ↔ eq k a b = true) :
    ∀ ks a b, chained orderField .equal cmp ks a b = .equal ↔ chained sameField true eq ks a b = true
  | [], _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | k :: ks, (a, as), (b, bs) => by
    simp only [chained, sameField_each, Bool.and_eq_true, ← chained_agree each ks as bs, ← each k a b, orderField]
    cases cmp k a b <;> simp [Order.andThen]

/-- **`compare` says `Equal` exactly where `==` holds, on every type** (`Ord.consistent`). -/
theorem agree {orders : (k : K) → Shape T Orders (T k)} {same : (k : K) → Shape T Laws (T k)}
    (each : ∀ k, Agree (orders k) (same k)) {cmp : (k : K) → T k → T k → Order} {eq : (k : K) → T k → T k → Bool}
    (ends : Ends orderField .equal byVariant orders cmp) (ends' : Ends sameField true (fun _ _ => false) same eq)
    (k : K) (a b : T k) : cmp k a b = .equal ↔ eq k a b = true := by
  have all : ∀ n k a b, derived orderField .equal byVariant orders n k a b = .equal ↔
      derived sameField true (fun _ _ => false) same n k a b = true := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
    | succ n ih =>
      intro k a b
      simp only [derived]
      generalize orders k = o, same k = s, each k = e
      cases e with
      | primitive _ _ equal => exact equal a b
      | data _ apart =>
        simp only [Shape.member, together]
        split
        · exact chained_agree ih _ _ _
        · simp only [byVariant]; split <;> simp
  obtain ⟨d, h⟩ := ends k a b
  obtain ⟨e, g⟩ := ends' k a b
  rw [← h (max d e) (Nat.le_max_left ..), ← g (max d e) (Nat.le_max_right ..)]
  exact all _ k a b

end

/-- The laws that the prelude states of `<`, `<=`, `compare` and `==` (`StrictPartialOrd`, `PartialOrd`, `Ord`), where `<` is
    `compare` being `Less` and `<=` its not being `Greater`. -/
structure OrdLaws {A : Type} (cmp : A → A → Order) (eq : A → A → Bool) : Prop where
  irreflexive : ∀ a, cmp a a ≠ .less
  transitive : ∀ a b c, cmp a b = .less → cmp b c = .less → cmp a c = .less
  nonStrict : ∀ a b, cmp a b ≠ .greater ↔ cmp a b = .less ∨ eq a b = true
  congruent : ∀ a b c, eq a b = true → cmp b c = .less → cmp a c = .less
  congruentRight : ∀ a b c, eq a b = true → cmp c a = .less → cmp c b = .less
  total : ∀ a b, cmp a b ≠ .greater ∨ cmp b a ≠ .greater
  greater : ∀ a b, cmp a b = .greater → cmp b a = .less

/-- **Every law of `Ord` follows** from the two laws of `compare` and its agreement with `==`. -/
theorem ord_laws {A : Type} {cmp : A → A → Order} {eq : A → A → Bool} (laws : Orders cmp)
    (equal : ∀ a b, cmp a b = .equal ↔ eq a b = true) : OrdLaws cmp eq where
  irreflexive a := by have h := laws.reversed a a; cases g : cmp a a <;> simp_all [Order.reversed]
  transitive a b c h g := by simpa [h, g, Order.andThen] using laws.transitive a b c (by simp [h]) (by simp [g])
  nonStrict a b := by rw [← equal]; cases cmp a b <;> simp
  congruent a b c h g := by
    rw [← equal] at h
    simpa [h, g, Order.andThen] using laws.transitive a b c (by simp [h]) (by simp [g])
  congruentRight a b c h g := by
    rw [← equal] at h
    simpa [h, g, Order.andThen] using laws.transitive c a b (by simp [g]) (by simp [h])
  total a b := by rw [laws.reversed a b]; cases cmp a b <;> simp [Order.reversed]
  greater a b h := by rw [laws.reversed a b, h]; rfl

/-! ### Arrays

The elements of an array are its fields (`spec/stdlib.md` Rule S4.7.f). The elements from a position on are data: none, or
an element and those after it. So the theorems above hold of arrays. The code reads by position and compares the sizes
at the end, or first for `==`: the last theorems say that it computes the same. -/

section
variable {A : Type}

/-- The types: that of an element, and that of the elements from a position on. -/
inductive Part where
  | element | rest

def Part.Of (A : Type) : Part → Type
  | .element => A
  | .rest => List A

def Part.variant : Nat → List Part
  | 0 => []
  | _ + 1 => [.element, .rest]

def apart : List A → (i : Nat) × Fields (Part.Of A) (Part.variant i)
  | [] => ⟨0, ()⟩
  | a :: as => ⟨1, a, as, ()⟩

/-- An array, where `own` is the member of its elements. -/
def arrayShape {R : Type} {L : {A : Type} → (A → A → R) → Prop} (own : A → A → R) (laws : L own) :
    (k : Part) → Shape (Part.Of A) L (Part.Of A k)
  | .element => .primitive own laws
  | .rest => .data Part.variant apart

/-- The derived `==`. -/
def sameFrom (eq : A → A → Bool) : List A → List A → Bool
  | [], [] => true
  | a :: as, b :: bs => if eq a b then sameFrom eq as bs else false
  | _, _ => false

/-- The derived `compare`: an array is before one that it begins. -/
def compareFrom (cmp : A → A → Order) : List A → List A → Order
  | [], [] => .equal
  | a :: as, b :: bs => (cmp a b).andThen (compareFrom cmp as bs)
  | [], _ :: _ => .less
  | _ :: _, [] => .greater

def members {R : Type} (own : A → A → R) (rest : List A → List A → R) : (k : Part) → Part.Of A k → Part.Of A k → R
  | .element => own
  | .rest => rest

theorem andThen_equal (o : Order) : o.andThen .equal = o := by cases o <;> rfl

theorem same_ends (eq : A → A → Bool) (laws : Laws eq) :
    Ends sameField true (fun _ _ => false) (arrayShape (L := Laws) eq laws) (members eq (sameFrom eq))
  | .element, _, _ => ⟨1, fun n h => by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h; rfl⟩
  | .rest, as, bs => by
    refine ⟨(as : List A).length + 2, ?_⟩
    induction (as : List A) generalizing bs with
    | nil =>
      intro n h; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      cases (bs : List A) <;> rfl
    | cons a as ih =>
      intro n h; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      cases (bs : List A) with
      | nil => rfl
      | cons b bs =>
        have rest := ih bs (m + as.length + 2) (by omega)
        show (if eq a b then (if _ then true else false) else false) = if eq a b then sameFrom eq as bs else false
        simp only [Bool.ite_false_right, Bool.and_true, Bool.decide_eq_true]
        exact congrArg _ rest

theorem compare_ends (cmp : A → A → Order) (laws : Orders cmp) :
    Ends orderField .equal byVariant (arrayShape (L := Orders) cmp laws) (members cmp (compareFrom cmp))
  | .element, _, _ => ⟨1, fun n h => by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h; rfl⟩
  | .rest, as, bs => by
    refine ⟨(as : List A).length + 2, ?_⟩
    induction (as : List A) generalizing bs with
    | nil =>
      intro n h; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      cases (bs : List A) <;> rfl
    | cons a as ih =>
      intro n h; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      cases (bs : List A) with
      | nil => rfl
      | cons b bs =>
        have rest := ih bs (m + as.length + 2) (by omega)
        show (cmp a b).andThen (Order.andThen _ .equal) = (cmp a b).andThen (compareFrom cmp as bs)
        rw [andThen_equal]
        exact congrArg _ rest

/-- **`==` on arrays keeps the laws**, where that of the elements does. -/
theorem array_laws {eq : A → A → Bool} (each : Laws eq) : Laws (sameFrom eq) :=
  laws sameField_laws _ _ (same_ends eq each) .rest

/-- **`compare` on arrays is an order**, where that of the elements is. -/
theorem array_orders {cmp : A → A → Order} (each : Orders cmp) : Orders (compareFrom cmp) :=
  orders orderField_laws _ _ (compare_ends cmp each) .rest

/-- What the code computes for `==`: the sizes, then the pairs of elements at one position. -/
theorem same_by_position (eq : A → A → Bool) : ∀ as bs : List A,
    sameFrom eq as bs =
      if as.length = bs.length then (as.zip bs).foldr (fun p rest => if eq p.1 p.2 then rest else false) true else false
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp only [sameFrom, same_by_position eq as bs, List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons,
      List.foldr_cons]
    split <;> split <;> rfl

/-- What the code computes for `compare`: the pairs of elements at the positions that both have, then the sizes. -/
theorem compare_by_position (cmp : A → A → Order) : ∀ as bs : List A,
    compareFrom cmp as bs = (as.zip bs).foldr (fun p rest => (cmp p.1 p.2).andThen rest)
      (if as.length = bs.length then .equal else byVariant as.length bs.length)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp only [compareFrom, compare_by_position cmp as bs, List.length_cons, Nat.add_right_cancel_iff,
      List.zip_cons_cons, List.foldr_cons, byVariant, Nat.add_lt_add_iff_right]

end

end Fixed.Derivation
