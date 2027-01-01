/- Counted Core (`compiler/src/main/scala/fixed/backend/Core.scala`, after `Rc.scala`): what the code
   generator is given, without what reference counting does not look at. `CountedCore.scala` of the
   compiler's tests writes it, `Parse.lean` reads it. -/
namespace Fixed.Counting

abbrev Var := Nat

/-- `counted`: a reference or a slot (`CType.counted`). `hole`: a hole's address. `words`: several words
    that travel together (`CType.Words`), whose references no count names while they do. `other`: a scalar. -/
inductive Cls where
  | counted | hole | words | other
  deriving DecidableEq, Repr, Inhabited

/-- An operand. `none` holds no reference that is counted: a scalar, a unit, a string literal. -/
inductive Atom where
  | var (x : Var) (c : Cls)
  | bool (b : Bool)
  | none
  deriving DecidableEq, Repr, Inhabited

/-- Where a cell is made: on the heap, on the frame of the function that makes it, or in its destination. -/
inductive Place where
  | heap | own | dest
  deriving DecidableEq, Repr, Inhabited

mutual
inductive Rhs where
  | move (a : Atom)
  /-- A scalar operation; `aborts`: it may record an abort. -/
  | prim (aborts : Bool)
  /-- `to`: the area it is given for its result, null for `heap`. -/
  | call (f : String) (to : Place) (as : List Atom)
  /-- A call whose abort the code after it handles (`Rhs.Catch`). -/
  | catch (f : String) (as : List Atom)
  /-- A call of the runtime: whether it may record an abort; the arguments it only borrows, argument `i` as
      bit `i` of `lent`; and the fields it moves out of its first argument. -/
  | runtime (f : String) (aborts : Bool) (lent mask : Nat) (as : List Atom)
  | cond (c : Atom) (t e : Expr)
  /-- A new cell; without fields it is static, whatever its place. -/
  | con (place : Place) (as : List Atom)
  /-- A new cell on the function's own frame that borrows argument `i` where bit `i` of `lent` is set, and holds the
      others as `con own` does (Rule MM4.2, case 1). -/
  | lend (lent : Nat) (as : List Atom)
  /-- `codes`: its entries, the exclusive one after the shared one. -/
  | closure (codes : List String) (place : Place) (as : List Atom)
  | field (o : Atom) (slot : Nat)
  | switch (s : Atom) (cases : List Expr)
  /-- A call through a closure, its first argument, or through a table. -/
  | indirect (as : List Atom)
  /-- Whether the closure `o` holds `code`, its shared entry: a condition, true in the branch that knows its captures. -/
  | holds (o : Atom) (code : String)
  | reuse (token : Atom) (as : List Atom)
  | hole (cell : Atom) (slot : Nat)
  | fill (h v : Atom)
  | panic
inductive Expr where
  | bind (x : Var) (c : Cls) (r : Rhs) (body : Expr)
  | ret (a : Atom)
  | dup (x : Var) (body : Expr)
  | drop (x : Var) (body : Expr)
end

instance : Inhabited Expr := ⟨.ret .none⟩
instance : Inhabited Rhs := ⟨.panic⟩

/-- The arguments of a runtime call that it borrows, and those it takes over. -/
def lentOf (lent : Nat) (as : List α) : List α × List α :=
  let (yes, no) := as.zipIdx.partition fun (_, i) => lent.testBit i
  (yes.map (·.1), no.map (·.1))

structure Param where
  var : Var
  cls : Cls
  borrowed : Bool
  deriving Inhabited

structure Fn where
  name : String
  /-- It takes a destination, the area to build its result in or null for the heap. -/
  dest : Bool := false
  /-- It lends its result: a part of what it borrows, or a constant. -/
  lends : Bool := false
  params : List Param
  body : Expr
  names : Array String
  deriving Inhabited

structure Program where
  name : String
  /-- Code reached through closures and tables. -/
  indirect : List String
  fns : List Fn
  deriving Inhabited

end Fixed.Counting
