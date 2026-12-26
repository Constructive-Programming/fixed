/- The members a declaration gives, on data with an invariant (`docs/feature-matrix.md`, cut 10; `spec/properties.md`
   Rule P3.2.a). `P` is a prop of `data T: Leaf | Node(l: T, v: A, r: T)` that speaks of the field `v`. -/
namespace Fixed.Derived

inductive Tree (α : Type) where
  | leaf
  | node (l : Tree α) (v : α) (r : Tree α)

variable {α β R : Type}

/-- Each node was built where its prop was proved. -/
def Tree.Good (P : α → Prop) : Tree α → Prop
  | .leaf => True
  | .node l v r => l.Good P ∧ P v ∧ r.Good P

def Tree.fold (z : R) (f : R → α → R → R) : Tree α → R
  | .leaf => z
  | .node l v r => f (l.fold z f) v (r.fold z f)

def Tree.map (g : α → β) : Tree α → Tree β
  | .leaf => .leaf
  | .node l v r => .node (l.map g) (g v) (r.map g)

/-- **The function given to a derived `fold` may rely on the invariant**: one without its checks gives the same if it does
    so where the prop holds. The compiler does not use this yet (gap 29). -/
theorem fold_knows {P : α → Prop} {z : R} {checked unchecked : R → α → R → R}
    (same : ∀ v, P v → ∀ a b, unchecked a v b = checked a v b) :
    ∀ t : Tree α, t.Good P → t.fold z unchecked = t.fold z checked
  | .leaf, _ => rfl
  | .node l v r, ⟨hl, hv, hr⟩ => by
    simp only [Tree.fold, fold_knows same l hl, fold_knows same r hr, same v hv]

/-- **A derived `map` keeps the invariant exactly if its function does**, for the values there are. So a type with
    props has no derived `map` for any function: the function has to be proved, at the place that gives it. -/
theorem map_keeps {P : α → Prop} {Q : β → Prop} {g : α → β} :
    (∀ t : Tree α, t.Good P → (t.map g).Good Q) ↔ ∀ v, P v → Q (g v) := by
  constructor
  · intro h v hv
    exact (h (.node .leaf v .leaf) ⟨trivial, hv, trivial⟩).2.1
  · intro h t
    induction t with
    | leaf => exact id
    | node l v r il ir => exact fun ⟨a, b, c⟩ => ⟨il a, h v b, ir c⟩

end Fixed.Derived
