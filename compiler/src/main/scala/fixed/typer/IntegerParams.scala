package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{Argument, SymKind, SymbolId, Type}
import fixed.prover.{CmpOp, Formula, IntSort, Sort, Term, VarType}

/** A type parameter whose bound reaches `Integral`, in a range goal (`spec/effects.md` Rule E3.6.e.13): integers of an
  * unknown range, from `N.min` to `N.max`, that has 0 to 127 as the range of each integer type does. A goal proved of it
  * holds at every type; an entry of a table that names it is asked at the type that the call gives it.
  */
private[typer] object IntegerParams:

  /** Whether every type of integers has the value `v`. */
  def everywhere(v: BigInt): Boolean = 0 <= v && v <= VarType.I8.hi

  /** `t` as integers of the prover: an integer type, or such a type parameter. */
  def sort(s: TyperState, t: Type): Option[IntSort] = t match
    case Type.PrimType(p)   => VarType.integer(p)
    case Type.TypeRef(p, _) =>
      Option.when(s.symbols(p).kind == SymKind.TypeParam && Members.isIntegral(s, t))(
        Sort.Unbounded(Ranges.spelled(s, p))
      )
    case _ => None

  /** The integers that the size of a value of type `t` is one of, where a bound of `t` says that it has one. */
  def ofSize(s: TyperState, t: Type): Option[IntSort] = index(s, Ranges.boundsOf(s, t)).flatMap(sort(s, _))

  /** The type of the size that the first of `clauses` to have one gives. */
  private def index(s: TyperState, clauses: List[Type]): Option[Type] =
    s.symbols.prelude.get("Sized").flatMap(sized =>
      clauses.collect { case c: Type.CapRef => Members.argumentsAt(s, Some(c), sized, Nil)._1 }
        .collectFirst { case List(_, i) => i }
    )

  /** The variables that name the limits of `t`, the least first; an integer type's are numbers. */
  def limits(t: IntSort): List[(String, IntSort)] = List(t.least, t.greatest).collect { case Term.Var(n) => n -> t }

  /** `vars` with the limits of their type parameters, and what is known of these ranges and of the values in them. */
  def ranged(vars: List[(String, IntSort)]): (List[(String, IntSort)], List[Formula]) =
    val params = vars.collect { case (_, t: Sort.Unbounded) => t }.distinct
    val ends = params.flatMap(limits)
    val ranges = params.flatMap(t =>
      List(Formula.Cmp(CmpOp.Le, t.least, Term.Const(0)), Formula.Cmp(CmpOp.Ge, t.greatest, Term.Const(VarType.I8.hi)))
    )
    val values = vars.filterNot(ends.contains).collect { case (n, t: Sort.Unbounded) =>
      Formula.And(Formula.Cmp(CmpOp.Ge, Term.Var(n), t.least), Formula.Cmp(CmpOp.Le, Term.Var(n), t.greatest))
    }
    ((vars ++ ends).distinct, ranges ++ values)

  /** What each type of integers of a callee is at a call whose arguments are `args`: a type parameter is what the type
    * of an argument has in its place, as `sortOf` reads it, else unknown integers of this call, the `call`th.
    */
  def at(s: TyperState, args: List[Argument], call: Int)(sortOf: Type => Option[IntSort]): IntSort => IntSort =
    val found =
      for
        (q, a, scope) <- args
        actual <- typeIn(s, a, scope).toList
        (p, t) <- matched(s, s.symbols(q).info, actual)
        to <- sortOf(t)
      yield Ranges.spelled(s, p) -> to
    val known = found.toMap
    {
      case t: Sort.Unbounded => known.getOrElse(t.typeName, Sort.Unbounded(s"${t.typeName}~$call"))
      case t                 => t
    }

  /** The type of `t`, which may be a name with no type of its own. */
  def typeIn(s: TyperState, t: Tree, scope: Map[String, SymbolId]): Option[Type] = t match
    case Trees.Ident(n, _) => scope.get(n).map(s.symbols(_).info)
    case _                 => s.typeOf(t)

  /** The type parameters in the type `declared` with what `actual` has in their places. */
  private def matched(s: TyperState, declared: Type, actual: Type): List[(SymbolId, Type)] =
    (declared, s.unifier.resolve(actual)) match
      case (Type.TypeRef(p, Nil), t) if s.symbols(p).kind == SymKind.TypeParam => List(p -> t)
      case (Type.TypeRef(d, ps), Type.TypeRef(e, as)) if d == e                => ps.zip(as).flatMap(matched(s, _, _))
      case (_, t)                                                              =>

        /** A data type's own parameter in a clause of its is not one here. */
        def own = index(s, s.symbols.satisfactionsOf(t)).collect { case p: Type.PrimType => p }
        index(s, Ranges.boundsOf(s, declared)).zip(index(s, Ranges.boundsOf(s, t)).orElse(own)).toList
          .flatMap(matched(s, _, _))
