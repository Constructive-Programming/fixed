package fixed.typer

import fixed.ast.Trees
import fixed.core.{SymKind, SymbolId, Type, render}
import fixed.diagnostics.DiagCode
import fixed.source.Span

/** The type variables inference leaves unsolved as a data type's arguments in the types it records (Rule 5.9.a). One
  * that carries no bound is `()`: no value of it is built, as a phantom type parameter is erased. `P.P(3)` for
  * `data P of A: P(n: u8)` is a `P of ()`, and so is `Mb.Nothing` for `data Mb of A`. One that carries a bound, of any
  * kind, is `T029` where it is first recorded, unless an error there already explains it: nothing says which type
  * meets it. An empty list's element type stays
  * open for its own `T029` (Rule 5.10).
  */
private[typer] object Unsolved:

  /** `s` with the variables that carry no bound erased, `discharge`d, then `T029` for those that carry one. */
  def erase(s: TyperState)(discharge: TyperState => TyperState): TyperState =
    val typed = s.types.trees.toList.flatMap(t => s.typeOf(t).map(t -> _))
    def vars(t: Type): List[(Int, SymbolId)] =
      t match
        case Type.TypeRef(d, args) if s.symbols(d).kind == SymKind.Data =>
          args.flatMap { case Type.TypeVar(id) => List(id -> d); case a => vars(a) }
        case _: (Type.ArrowType | Type.Generic) => Nil
        case _                                  => t.children.flatMap(vars)
    val listed = typed.collect { case (Trees.ListExpr(Nil, _), Type.TypeRef(_, List(Type.TypeVar(id)))) => id }.toSet

    /** Each variable with its data type and the smallest tree whose type holds it, a function's aside: where it is
      * first recorded (`Mb.Nothing`, not the callee it is passed to).
      */
    val first = typed
      .flatMap((t, ty) => vars(ty).map((id, d) => id -> (t, d)))
      .groupMapReduce(_._1)(_._2)((a, b) => if Ordering[(Int, Int)].lt(size(b._1.span), size(a._1.span)) then b else a)

    /** What variable `id` must satisfy: each of its bounds, and `Numeric` for one that must be a number. */
    def needs(id: Int): List[String] =
      s.unifier.boundsOf(id).map { case Type.CapRef(c, _, _) => s.symbols(c).name; case b => s.symbols.render(b) } ++
        Option.when(s.unifier.numericVars.contains(id))("Numeric")
    val (bounded, free) = first.filterNot((id, _) => listed(id)).partition((id, _) => needs(id).nonEmpty)
    val erased = free.keys.foldLeft(s.unifier)((u, id) => u.copy(bindings = u.bindings.updated(id, Type.UnitType)))

    /** A failed satisfaction (`T010`) over `at` already explains why the variable stays unsolved. */
    val checked = discharge(s.copy(unifier = erased))
    def explained(at: Span) =
      checked.diags.exists(e => e.code == DiagCode.T010 && e.span.start < at.end && at.start < e.span.end)
    val reported = bounded.toList.filterNot((_, v) => explained(v._1.span)).sortBy(_._2._1.span.start)
    reported.foldLeft(checked) { case (si, (id, (tree, d))) =>
      val (data, need) = (s.symbols(d).name, needs(id).distinct.mkString(" + "))
      si.error(
        DiagCode.T029,
        tree.span,
        s"cannot infer the type argument of `$data` here, which must satisfy $need; ascribe a type",
        Some(s"for example `${ascribed(tree)} is $data of T`, with a `T` that satisfies $need")
      )
    }

  /** `tree` as the left of an ascription where it is a name or a constructor without arguments, `e` otherwise. */
  private def ascribed(tree: fixed.ast.Tree): String = tree match
    case Trees.Ident(name, _)                  => name
    case Trees.StaticCall(q, variant, None, _) => s"$q.$variant"
    case _                                     => "e"

  private def size(at: Span): (Int, Int) = (at.end - at.start, at.start)
