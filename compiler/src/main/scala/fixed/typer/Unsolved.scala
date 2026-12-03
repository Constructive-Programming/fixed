package fixed.typer

import fixed.ast.Trees
import fixed.core.{SymKind, SymbolId, Type}
import fixed.util.DiagCode

/** The type variables inference leaves unsolved as a data type's arguments in the types it records. One that carries
  * bound that builds a value is `()`: no value of it is built, as a phantom type parameter is erased (Rule 5.9.a). `P.P(3)` for
  * `data P of A: P(n: u8)` is a `P of ()`, and so is `Mb.Nothing` for `data Mb of A`. One whose bound has a static
  * member, which code may call without a value (`A.zero()`), is `T029` where it is first recorded: nothing says which
  * type meets it. An empty list's element type stays open for
  * its own `T029` (Rule 5.10).
  */
private[typer] object Unsolved:

  def erase(s: TyperState): TyperState =
    val typed = s.types.trees.flatMap(t => s.typeOf(t).map(t -> _)).sortBy((t, _) => -t.span.start)
    def vars(t: Type): List[(Int, SymbolId)] =
      t match
        case Type.TypeRef(d, args) if s.symbols(d).kind == SymKind.Data =>
          args.flatMap { case Type.TypeVar(id) => List(id -> d); case a => vars(a) }
        case _ => t.children.flatMap(vars)
    val listed = typed.collect { case (Trees.ListExpr(Nil, _), Type.TypeRef(_, List(Type.TypeVar(id)))) => id }.toSet
    val first = typed.flatMap((t, ty) => vars(ty).map((id, d) => id -> (t, d))).toMap

    /** The capabilities variable `id` must satisfy that build a value of it: its bound's with a static member, which
      * code may call without a value in hand, and `Numeric` for one that must be a number.
      */
    def caps(id: Int): List[String] =
      s.unifier.boundsOf(id).collect { case Type.CapRef(c, _) if builds(s, c) => s.symbols(c).name } ++
        Option.when(s.unifier.numericVars.contains(id))("Numeric")
    val (bounded, free) = first.filterNot((id, _) => listed(id)).partition((id, _) => caps(id).nonEmpty)
    val erased = free.keys.foldLeft(s.unifier)((u, id) => u.copy(bindings = u.bindings.updated(id, Type.UnitType)))
    bounded.toList.sortBy(_._2._1.span.start).foldLeft(s.copy(unifier = erased)) { case (si, (id, (tree, d))) =>
      val (data, needs) = (s.symbols(d).name, caps(id).distinct.mkString(" + "))
      si.error(
        DiagCode.T029,
        tree.span,
        s"cannot infer the type argument of `$data` here, which must satisfy $needs; ascribe a type",
        Some(s"for example `… is $data of T` with a `T` that satisfies $needs")
      )
    }

  /** Whether capability `c` has a static member, its own or inherited. */
  private def builds(s: TyperState, c: SymbolId): Boolean =
    MemberTables.table(s.symbols, c).get(SymKind.StaticMethod).exists(_.nonEmpty)
