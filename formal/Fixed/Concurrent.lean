/- `Concurrent`, the effect of a program whose result depends on timing. `par` waits for all its
   sides, so timing cannot show; `race` takes the side that ends first, so it can. The model says what
   a program may end with, as a relation: `race` has a rule for each side.

   Not modelled: when a side ends (any order is allowed), and the end of the losing side, whose cells
   and resources have to be released. -/
namespace Fixed.Concurrent

inductive Prog (ε α : Type) where
  | ret (v : α)
  | abort (e : ε)
  | bind (p : Prog ε α) (k : α → Prog ε α)
  /-- `n` arguments in lanes, then the call `k` (`Parallel.lean`). -/
  | par (n : Nat) (p : Fin n → Prog ε α) (k : (Fin n → α) → Prog ε α)
  | race (l r : Prog ε α)

/-- What a program may end with. Where sides of a `par` abort, the first one counts (Rule
    Q5.13.c). A `race` ends as the side that ends first does, with a value or an abort. -/
inductive Ends {ε α : Type} : Prog ε α → Except ε α → Prop where
  | ret : Ends (.ret v) (.ok v)
  | abort : Ends (.abort e) (.error e)
  | bind : Ends p (.ok v) → Ends (k v) a → Ends (.bind p k) a
  | bindAbort : Ends p (.error e) → Ends (.bind p k) (.error e)
  | par {n : Nat} {p : Fin n → Prog ε α} {k : (Fin n → α) → Prog ε α} {v : Fin n → α} {a : Except ε α} :
      (∀ i, Ends (p i) (.ok (v i))) → Ends (k v) a → Ends (.par n p k) a
  | parAbort {n : Nat} {p : Fin n → Prog ε α} {k : (Fin n → α) → Prog ε α} {v : Fin n → α} {e : ε} (i : Fin n) :
      (∀ j, j < i → Ends (p j) (.ok (v j))) → Ends (p i) (.error e) → Ends (.par n p k) (.error e)
  | first : Ends l a → Ends (.race l r) a
  | second : Ends r a → Ends (.race l r) a

/-- The row has no `Concurrent`: no `race` anywhere, whatever values the program computes. -/
inductive Quiet {ε α : Type} : Prog ε α → Prop where
  | ret : Quiet (.ret v)
  | abort : Quiet (.abort e)
  | bind : Quiet p → (∀ v, Quiet (k v)) → Quiet (.bind p k)
  | par {n : Nat} {p : Fin n → Prog ε α} {k : (Fin n → α) → Prog ε α} :
      (∀ i, Quiet (p i)) → (∀ v, Quiet (k v)) → Quiet (.par n p k)

variable {ε α : Type} {p : Prog ε α} {a b : Except ε α}

/-- **One result.** Without `Concurrent` in its row a program has one result, `par` included. This is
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
  | par _ _ ip ik =>
    cases ha with
    | par h1 h2 => cases hb with
      | par h3 h4 =>
        have : _ = _ := funext fun i => Except.ok.inj (ip i (h1 i) (h3 i))
        subst this; exact ik _ h2 h4
      | parAbort i _ h4 => cases ip i (h1 i) h4
    | parAbort i h1 h2 => cases hb with
      | par h3 _ => cases ip i h2 (h3 i)
      | parAbort j h3 h4 =>
        rcases Nat.lt_trichotomy i.val j.val with lt | eq | lt
        · cases ip i h2 (h3 i lt)
        · cases Fin.ext eq; exact ip i h2 h4
        · cases ip j (h1 j lt) h4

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
  | .par n p k => .par n (fun i => leftFirst (p i)) fun v => leftFirst (k v)
  | .race l _ => leftFirst l

theorem leftFirst_quiet : ∀ p : Prog ε α, Quiet (leftFirst p)
  | .ret _ => .ret
  | .abort _ => .abort
  | .bind p k => .bind (leftFirst_quiet p) fun v => leftFirst_quiet (k v)
  | .par _ p k => .par (fun i => leftFirst_quiet (p i)) fun v => leftFirst_quiet (k v)
  | .race l _ => leftFirst_quiet l

/-- **Handled soundly.** That handler invents nothing: its one result is one the program may have. -/
theorem leftFirst_ends : ∀ (p : Prog ε α) {a}, Ends (leftFirst p) a → Ends p a
  | .ret _, _, h => h
  | .abort _, _, h => h
  | .bind p k, _, h => by
    cases h with
    | bind h1 h2 => exact .bind (leftFirst_ends p h1) (leftFirst_ends (k _) h2)
    | bindAbort h1 => exact .bindAbort (leftFirst_ends p h1)
  | .par _ p k, _, h => by
    cases h with
    | par h1 h2 => exact .par (fun i => leftFirst_ends (p i) (h1 i)) (leftFirst_ends (k _) h2)
    | parAbort i h1 h2 => exact .parAbort i (fun j lt => leftFirst_ends (p j) (h1 j lt)) (leftFirst_ends (p i) h2)
  | .race l _, _, h => .first (leftFirst_ends l h)

end Fixed.Concurrent
