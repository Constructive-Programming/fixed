package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{EffectBound, EffectRow, Proto, SymKind, SymbolId, SymbolTable, Type}
import fixed.util.{Span, mapAccum}

/** Generic functions as values (`spec/type_system.md` Rule 5.1.4): a function type owns the type parameters that only
  * its own parameters speak of, and each call of a value of that type chooses them.
  */
private[typer] object Generics:

  /** The types `parts` of a signature whose type parameters are `owner`'s, with each parameter that one function type
    * alone speaks of, in its parameters, moved to the innermost such type. A row's parameter stays.
    */
  def scoped(table: SymbolTable, owner: SymbolId, parts: List[Type]): (SymbolTable, List[Type]) =
    val own = table.typeParamsOf(owner)
    val places = Places(table, own)
    val at = own.flatMap(p => places.of(parts, p).map(p -> _)).groupMap(_._2)(_._1)
    if at.isEmpty then (table, parts) else rebuilt(table, owner, parts, Nil, at)

  private def rebuilt(
      table: SymbolTable,
      owner: SymbolId,
      parts: List[Type],
      path: List[Int],
      at: Map[List[Int], List[SymbolId]]
  ): (SymbolTable, List[Type]) =
    mapAccum(table, parts.zipWithIndex) { case (t, (part, i)) =>
      part match
        case a: Type.ArrowType =>
          val here = i :: path
          val (t1, inner) = rebuilt(t, owner, components(a), here, at)
          val fn = Type.ArrowType(Type.TupleType(inner.init), inner.last, a.fx)
          at.get(here.reverse).fold((t1, fn)) { ps =>
            val (t2, holder) = holding(t1, owner, t1(ps.head).span)
            (t2.moved(ps, owner, holder), generic(t1, ps, fn))
          }
        case other => (t, other)
    }

  /** The type of a function `fn` that owns the type parameters `ps`. It may be given a value of any type that has the
    * bounds, a resource among them, so its row has `Cleanup of T` for each `T` it owns, written or not.
    */
  def generic(table: SymbolTable, ps: List[SymbolId], fn: Type): Type.Generic =
    val bounds = ps.map(Members.boundsOf(table, _))
    (Type.Generic(ps, bounds, fn).writtenFunction, Resources.cleanupEffect(table)) match
      case (Type.ArrowType(l, r, fx), Some(c)) =>
        val cleaned = ps.map(p => EffectBound(c, List(Type.TypeRef(p, Nil))))
        Type.Generic(ps, bounds, Type.ArrowType(l, r, EffectRow(fx.effects ++ cleaned)))
      case (other, _) => Type.Generic(ps, bounds, other)

  private def components(a: Type.ArrowType): List[Type] = Members.params(a.lhs) :+ a.rhs

  /** A symbol to own the type parameters of one function type. */
  private def holding(table: SymbolTable, owner: SymbolId, at: Span): (SymbolTable, SymbolId) =
    table.enter("function type", owner, SymKind.Local, Type.UnitType, at)

  /** Where in a signature each of the type parameters `own` is spoken of. */
  final private class Places(table: SymbolTable, own: List[SymbolId]):
    /** The parameters whose bounds speak of each parameter, in any number of steps. */
    private val through: Map[SymbolId, Set[SymbolId]] =
      own.map(p => p -> grown(Set(p))).toMap

    @annotation.tailrec
    private def grown(ps: Set[SymbolId]): Set[SymbolId] =
      val more = ps ++ own.filter(q => Members.boundsOf(table, q).exists(b => ps.exists(b.refersTo)))
      if more == ps then ps else grown(more)

    private def speaks(t: Type, p: SymbolId): Boolean = through(p).exists(t.refersTo)

    private def rows(t: Type): List[EffectRow] =
      t match
        case Type.ArrowType(l, r, fx) => fx :: (rows(l) ++ rows(r))
        case other                    => other.children.flatMap(rows)

    private def inRow(t: Type, p: SymbolId): Boolean =
      rows(t).exists(_.effects.exists(e =>
        !Resources.isCleanup(table, e) && (through(p)(e.sym) || e.args.exists(speaks(_, p)))
      ))

    /** The way to the innermost function type that alone speaks of `p`, and does so in its parameters. */
    def of(parts: List[Type], p: SymbolId): Option[List[Int]] =
      if parts.exists(inRow(_, p)) then None else inner(parts, p)

    private def inner(parts: List[Type], p: SymbolId): Option[List[Int]] =
      parts.zipWithIndex.filter((t, _) => speaks(t, p)) match
        case List((a: Type.ArrowType, i)) =>
          inner(components(a), p).orElse(Option.when(Members.params(a.lhs).exists(speaks(_, p)))(Nil)).map(i :: _)
        case _ => None

  /** `g` with type parameters of its own, new ones: two values of one generic type are generic each on its own. */
  def renewed(s: TyperState, g: Type.Generic, at: Span, owner: SymbolId): (TyperState, Type.Generic) =
    val (t0, holder) = holding(s.symbols, owner, at)
    val (t1, ps) =
      mapAccum(t0, g.params)((t, p) => t.enter(t(p).name, holder, SymKind.TypeParam, Type.IsBound(Nil), at))
    val by = g.params.zip(ps).toMap
    val bounds = g.bounds.map(_.map(_.renamed(by)))
    val t2 = ps.zip(bounds).foldLeft(t1) { case (t, (p, bs)) => t.refine(p, Type.IsBound(bs)) }
    (s.copy(symbols = t2), Type.Generic(ps, bounds, g.fn.renamed(by)))

  /** `t`, the type of the function `callee` that is called, at types of this call's own if it is generic. */
  def called(s: TyperState, callee: Tree, t: Type)(using ctx: fixed.core.Context): (TyperState, Type) =
    s.unifier.resolve(t) match
      case g: Type.Generic =>
        val (s1, own) = renewed(s, g, callee.span, ctx.owner)
        val all = Type.TupleType(own.params.map(Type.TypeRef(_, Nil)) :+ own.fn)
        val holder = s1.symbols(own.params.head).owner
        val (s2, at) = Members.instantiate(s1, all, Members.Subst(scala.collection.immutable.IntMap.empty, Set(holder)))
        val parts = at.children
        (s2.copy(types = s2.types.opened(callee, own, parts.init)).record(callee, parts.last), parts.last)
      case other => (s, other)

  /** What `tree` of type `t` is written out as where `pt` needs a function that is generic otherwise: a lambda that
    * calls it. A generic function so becomes one at the types `pt` has, and the name of a function a generic one.
    */
  def adapted(s: TyperState, tree: Tree, t: Type, pt: Proto): Option[Tree] =
    val wanted = pt.expected.map(s.unifier.resolve)
    (tree, s.unifier.resolve(t), wanted) match
      case (_: (Trees.LambdaExpr | Trees.IfExpr | Trees.MatchExpr | Trees.Block | Trees.HandleExpr), _, _) => None
      case (_, g: Type.Generic, Some(e: Type.Generic))                                                     =>
        Option.when(s.unifying.unify(e, g, _ => false).isLeft)(calling(tree, g.fn))
      case (_, g: Type.Generic, Some(_))                              => Some(calling(tree, g.fn))
      case (_: Trees.Ident, a: Type.ArrowType, Some(_: Type.Generic)) => Some(calling(tree, a))
      case _                                                          => None

  /** `(x, …) -> f(x, …)`, with `f` evaluated once before. */
  private def calling(f: Tree, t: Type): Tree =
    val at = f.span
    val names = t match
      case Type.ArrowType(lhs, _, _) => Members.params(lhs).indices.toList.map(i => s"$$x$i")
      case _                         => Nil
    def lambda(callee: Tree) =
      val args = names.map(Trees.Ident(_, at))
      Trees.LambdaExpr(names.map(Trees.LambdaParam(_, None, None, at)), Trees.Apply(callee, args, at), at)
    f match
      case Trees.Ident(name, _) => lambda(Trees.Ident(name, at))
      case _                    =>
        val own = Trees.mapChildren(f)(identity)
        Trees.Block(List(Trees.LetExpr(Trees.BinderPat("$f", at), own, at), lambda(Trees.Ident("$f", at))), at)
