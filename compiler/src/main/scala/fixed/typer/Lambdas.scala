package fixed.typer

import cats.Traverse
import fixed.ast.Trees
import fixed.core.{SymKind, SymbolId, Type}
import fixed.diagnostics.DiagCode
import fixed.source.Span

/** The types of lambdas (`spec/type_system.md` Rules 5.1.1 and 5.1.4). */
private[typer] object Lambdas:

  /** A lambda. Against an expected function type of the same arity, parameters take its parameter
    * types and the body its result type; otherwise they are fresh variables. Against a generic one, the type
    * parameters are types that the lambda knows by their bounds only. With no expected type, the lambda is generic in
    * the bounds and new type variables that its parameters are written with, as a `fn` is; one that is called where it
    * is written has one call, so one type.
    */
  def typed(s: TyperState, t: Trees.LambdaExpr, pt: Proto)(using ctx: Context): (TyperState, Type) =
    pt.expected.map(s.unifier.resolve) match
      case Some(g: Type.Generic) =>
        val (s1, own) = Generics.renewed(s, g, t.span, ctx.owner)
        val (s2, _, fn) = at(s1, t, own.fn, None)
        generic(s, s2, own.params, fn, t.span)
      case Some(e) =>
        val (s1, _, fn) = at(s, t, e, None)
        (s1, fn)
      case None if ctx.callee.contains(t.span) =>
        val (s1, _, fn) = at(s, t, Type.NeverType, None)
        (s1, fn)
      case None =>
        val (table, holder) = s.symbols.enter("function type", ctx.owner, SymKind.Local, Type.UnitType, t.span)
        val (s1, ps, fn) = at(s.copy(symbols = table), t, Type.NeverType, Some(holder))
        if ps.isEmpty then (s1, fn) else generic(s, s1, ps, fn, t.span)

  /** The generic function type of `fn` with type parameters `ps`, for a lambda typed from `before`. */
  private def generic(before: TyperState, s: TyperState, ps: List[SymbolId], fn: Type, at: Span): (TyperState, Type) =
    val g = Generics.generic(s.symbols, ps, s.unifier.zonk(fn))
    (confined(before, s, ps, at), g)

  /** Lambda `t` against `expected`; `own`: the owner of the type parameters it declares, where it may be generic. */
  private def at(s: TyperState, t: Trees.LambdaExpr, expected: Type, own: Option[SymbolId])(using
      ctx: Context
  ): (TyperState, List[SymbolId], Type) =
    val (expectedParams, expectedResult) = expected match
      case Type.ArrowType(lhs, rhs, _) =>
        val ps = Members.params(lhs)
        (Option.when(ps.size == t.params.size)(ps), Some(rhs))
      case _ => (None, None)
    val (sa, named, written) = annotated(s, t, own)
    val wanted = expectedParams.fold(t.params.map(_ => Option.empty[Type]))(_.map(Some(_)))
    val (s1, inner, paramTypes) = t.params.lazyZip(wanted).lazyZip(written).toList
      .foldLeft((sa, named, List.empty[Type])) { case ((si, ci, acc), (p, expectedParam, ann)) =>
        val (si1, declared) = expectedParam.orElse(own.flatMap(_ => ann)).fold(si.fresh)(si -> _)
        val si2 = OpenTypes.known(ann.fold(si1)(Typer.unify(si1, p.span, _, declared)), p.span, declared)
        val (table, id) = si2.symbols.enter(p.name, ci.owner, SymKind.Local, declared, p.span)
        (
          si2.reservedName(p.name, p.span).copy(symbols = table).record(p, declared),
          ci.bind(p.name, id),
          acc :+ declared
        )
      }
    val bodyProto = expectedResult.fold(Proto.Wildcard)(Proto.ExpectedType(_))
    val known = Ranges.lambda(s1, t, inner)
    val (s2, bodyType, row) = Effects.isolated(s1)(Typer.typedExpr(_, t.body, bodyProto)(using known))
    val _ = s2.types.withElements(t, Elem(t.body, known))

    /** The body was already checked against an expected result; report its mismatch once. */
    val result = expectedResult.getOrElse(bodyType)
    val own0 = OwnerReads.outer(s2, row, s.symbols.nextId)
    val fn = Type.ArrowType(Type.TupleType(paramTypes), result, Effects.rowOf(own0))
    (s2, own.toList.flatMap(s2.symbols.typeParamsOf), fn)

  /** The types written on the parameters of `t`, with the type variables they introduce in scope: type parameters of
    * `own`, or without it each one type that the lambda's uses decide (Rule 5.1.1).
    */
  private def annotated(s: TyperState, t: Trees.LambdaExpr, own: Option[SymbolId])(using
      ctx: Context
  ): (TyperState, Context, List[Option[Type]]) =
    if t.params.forall(_.typeAnn.isEmpty) then (s, ctx, t.params.map(_ => None))
    else
      val (t0, holder) = own.fold(s.symbols.enter("function type", ctx.owner, SymKind.Local, Type.UnitType, t.span))(
        o =>
          (s.symbols, o)
      )
      val ((s1, c1), types) = Traverse[List].mapAccumulate((s.copy(symbols = t0), ctx), t.params) {
        case ((si, ci), p) =>
          p.typeAnn.fold(((si, ci), None)) { ann =>
            val (table, written, diags) = Namer.translate(si.symbols, ci.frames, holder, ann, open = true)
            val news = table.typeParamsOf(holder).map(table(_))
            val (sj, ty) = Rows.inferred(si.copy(symbols = table).report(diags), written)
            ((sj, news.foldLeft(ci)((c, d) => c.bind(d.name, d.id))), Some(ty))
          }
      }
      val (table, scoped) = Generics.scoped(s1.symbols, holder, types.flatten)
      val s2 = s1.copy(symbols = table)
      val (s3, by) =
        if own.nonEmpty then (s2, Map.empty[SymbolId, Type])
        else
          table.typeParamsOf(holder).foldLeft((s2, Map.empty[SymbolId, Type])) { case ((si, m), p) =>
            val bounds = Members.boundsOf(table, p).map(_.substituted(m))
            val (sj, v) = if bounds.isEmpty then si.fresh else Typer.choicePoint(si, Type.IsBound(bounds))
            (sj, m.updated(p, v))
          }
      val each = scoped.map(_.substituted(by)).iterator
      (s3, c1, types.map(_.map(_ => each.next())))

  /** `T002` where one of the type parameters `ps` of a generic function got into a type from outside of it: each call of the
    * function chooses another.
    */
  private def confined(before: TyperState, s: TyperState, ps: List[SymbolId], at: Span): TyperState =
    val own = ps.toSet
    val leaks = before.unifier.bindings.indices.exists(i =>
      (s.unifier.bindings(i) ne before.unifier.bindings(i)) &&
        s.unifier.zonk(Type.TypeVar(i)).any { case fixed.core.TypeF.TypeRefF(p, as) => own(p) || as.contains(true) }
    )
    if leaks then
      val names = ps.map(p => s"`${s.symbols(p).name}`").mkString(", ")
      s.error(DiagCode.T002, at, s"$names, which each call of this function chooses, is part of a type outside of it")
    else s
