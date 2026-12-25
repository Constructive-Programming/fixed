/- `Concurrent`, the effect of a program whose result depends on timing. `both` waits for its two
   sides, so timing cannot show; `race` takes the side that ends first, so it can. The model says what
   a program may end with, as a relation: `race` has a rule for each side.

   Not modelled: when a side ends (any order is allowed), and the end of the losing side, whose cells
   and resources have to be released. -/
namespace Fixed.Concurrent

inductive Prog (ε α : Type) where
  | ret (v : α)
  | abort (e : ε)
  | bind (p : Prog ε α) (k : α → Prog ε α)
  | both (l r : Prog ε α) (k : α → α → Prog ε α)
  | race (l r : Prog ε α)

/-- What a program may end with. Where both sides of a `both` abort, the left one counts (Rule
    Q5.13.c). A `race` ends as the side that ends first does, with a value or an abort. -/
inductive Ends {ε α : Type} : Prog ε α → Except ε α → Prop where
  | ret : Ends (.ret v) (.ok v)
  | abort : Ends (.abort e) (.error e)
  | bind : Ends p (.ok v) → Ends (k v) a → Ends (.bind p k) a
  | bindAbort : Ends p (.error e) → Ends (.bind p k) (.error e)
  | both : Ends l (.ok v) → Ends r (.ok w) → Ends (k v w) a → Ends (.both l r k) a
  | left : Ends l (.error e) → Ends (.both l r k) (.error e)
  | right : Ends l (.ok v) → Ends r (.error e) → Ends (.both l r k) (.error e)
  | first : Ends l a → Ends (.race l r) a
  | second : Ends r a → Ends (.race l r) a

/-- The row has no `Concurrent`: no `race` anywhere, whatever values the program computes. -/
inductive Quiet {ε α : Type} : Prog ε α → Prop where
  | ret : Quiet (.ret v)
  | abort : Quiet (.abort e)
  | bind : Quiet p → (∀ v, Quiet (k v)) → Quiet (.bind p k)
  | both : Quiet l → Quiet r → (∀ v w, Quiet (k v w)) → Quiet (.both l r k)

variable {ε α : Type} {p : Prog ε α} {a b : Except ε α}

/-- **One result.** Without `Concurrent` in its row a program has one result, `both` included. This is
    why a lane may not perform it: the elements of `Parallel.lean` are functions of their index. -/
theorem quiet_unique (q : Quiet p) (ha : Ends p a) (hb : Ends p b) : a = b := by
  induction q generalizing a b with
  | ret => cases ha; cases hb; rfl
  | abort => cases ha; cases hb; rfl
  | bind _ _ ip ik =>
    cases ha with
    | bind h1 h2 => cases hb with
      | bind h3 h4 => cases ip h1 h3; exact ik _ h2 h4
      | bindAbort h3 => cases ip h1 h3
    | bindAbort h1 => cases hb with
      | bind h3 _ => cases ip h1 h3
      | bindAbort h3 => cases ip h1 h3; rfl
  | both _ _ _ il ir ik =>
    cases ha with
    | both h1 h2 h3 => cases hb with
      | both h4 h5 h6 => cases il h1 h4; cases ir h2 h5; exact ik _ _ h3 h6
      | left h4 => cases il h1 h4
      | right _ h5 => cases ir h2 h5
    | left h1 => cases hb with
      | both h4 _ _ => cases il h1 h4
      | left h4 => cases il h1 h4; rfl
      | right h4 _ => cases il h1 h4
    | right h1 h2 => cases hb with
      | both _ h5 _ => cases ir h2 h5
      | left h4 => cases il h1 h4
      | right _ h5 => cases ir h2 h5; rfl

/-- A `race` has more than one result, so no law can say what it is equal to. -/
theorem race_differs {v w : α} (ne : v ≠ w) :
    ∃ a b, Ends (.race (.ret v) (.ret w) : Prog ε α) a ∧ Ends (.race (.ret v) (.ret w) : Prog ε α) b ∧ a ≠ b :=
  ⟨.ok v, .ok w, .first .ret, .second .ret, by simpa using ne⟩

/-- A handler of `Concurrent` that runs the left side only: what a run on one thread, or a test that
    has to repeat, does. -/
def leftFirst : Prog ε α → Prog ε α
  | .ret v => .ret v
  | .abort e => .abort e
  | .bind p k => .bind (leftFirst p) fun v => leftFirst (k v)
  | .both l r k => .both (leftFirst l) (leftFirst r) fun v w => leftFirst (k v w)
  | .race l _ => leftFirst l

theorem leftFirst_quiet : ∀ p : Prog ε α, Quiet (leftFirst p)
  | .ret _ => .ret
  | .abort _ => .abort
  | .bind p k => .bind (leftFirst_quiet p) fun v => leftFirst_quiet (k v)
  | .both l r k => .both (leftFirst_quiet l) (leftFirst_quiet r) fun v w => leftFirst_quiet (k v w)
  | .race l _ => leftFirst_quiet l

/-- **Handled soundly.** That handler invents nothing: its one result is one the program may have. -/
theorem leftFirst_ends : ∀ (p : Prog ε α) {a}, Ends (leftFirst p) a → Ends p a
  | .ret _, _, h => h
  | .abort _, _, h => h
  | .bind p k, _, h => by
    cases h with
    | bind h1 h2 => exact .bind (leftFirst_ends p h1) (leftFirst_ends (k _) h2)
    | bindAbort h1 => exact .bindAbort (leftFirst_ends p h1)
  | .both l r k, _, h => by
    cases h with
    | both h1 h2 h3 => exact .both (leftFirst_ends l h1) (leftFirst_ends r h2) (leftFirst_ends (k _ _) h3)
    | left h1 => exact .left (leftFirst_ends l h1)
    | right h1 h2 => exact .right (leftFirst_ends l h1) (leftFirst_ends r h2)
  | .race l _, _, h => .first (leftFirst_ends l h)

end Fixed.Concurrent
