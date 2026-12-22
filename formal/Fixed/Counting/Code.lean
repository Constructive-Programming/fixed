/- Counted Core (`compiler/src/main/scala/fixed/backend/Core.scala`, after `Rc.scala`): what the code
   generator is given, without what reference counting does not look at. `CountedCore.scala` of the
   compiler's tests writes it, `Parse.lean` reads it. -/
namespace Fixed.Counting

abbrev Var := Nat

/-- `counted`: a reference or a slot (`CType.counted`). `hole`: a hole's address. -/
inductive Cls where
  | counted | hole | other
  deriving DecidableEq, Repr, Inhabited

/-- An operand. `none` holds no reference that is counted: a scalar, a unit, a string literal. -/
inductive Atom where
  | var (x : Var) (c : Cls)
  | bool (b : Bool)
  | none
  deriving DecidableEq, Repr, Inhabited

mutual
inductive Rhs where
  | move (a : Atom)
  /-- A scalar operation; `aborts`: it may record an abort. -/
  | prim (aborts : Bool)
  | call (f : String) (as : List Atom)
  /-- A call whose abort the code after it handles (`Rhs.Catch`). -/
  | catch (f : String) (as : List Atom)
  /-- A call of the runtime: whether it may record an abort, and whether it borrows its arguments. -/
  | runtime (f : String) (aborts borrows : Bool) (mask : Nat) (as : List Atom)
  | cond (c : Atom) (t e : Expr)
  /-- A new cell; `frame`: on the data stack. -/
  | con (frame : Bool) (as : List Atom)
  /-- `codes`: its entries, the exclusive one after the shared one. -/
  | closure (codes : List String) (frame : Bool) (as : List Atom)
  | field (o : Atom) (slot : Nat)
  | switch (s : Atom) (cases : List Expr)
  /-- A call through a closure, its first argument, or through a table. -/
  | indirect (as : List Atom)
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

structure Param where
  var : Var
  cls : Cls
  borrowed : Bool
  deriving Inhabited

structure Fn where
  name : String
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
