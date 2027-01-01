package fixed.typer

import fixed.ast.*
import fixed.core.{SymbolId, Type}
import fixed.prover.{CmpOp, Formula, Term, VarType}
import fixed.source.Span

/** One side of a float `u` that a condition states (`spec/effects.md` Rule E3.6.e.7): `value`, a literal or the integer
  * whose conversion `u` was compared with, in the scope `at`; `upper` where `u` is below it, and `strict` for `ieeeLt`.
  */
final private[typer] case class FloatBound(
    value: Either[BigDecimal, (Tree, VarType)],
    at: Map[String, SymbolId],
    upper: Boolean,
    strict: Boolean
):
  /** Whether it shows that a float is not negative. */
  def positive: Boolean = !upper && value.fold(_ >= 0, _._2.lo >= 0)

  /** Whether truncating a float on this side of the bound stays on this side of `vt`'s range, whichever float type it
    * has. A conversion rounds to the nearest value and so keeps order: `u < toF64(e)` gives `u < e`, for a literal `e`
    * too. `<=` gives only `u <= toF64(e)`, which rounding may put above `e`: half the range is left for it.
    */
  def within(vt: VarType): Boolean =
    if upper then value.fold(identity, (_, t) => BigDecimal(t.hi)) <= BigDecimal(vt.hi + 1) / (if strict then 1 else 2)
    else value.fold(c => c >= BigDecimal(vt.lo) || (vt.lo == 0 && c.toFloat > -1f), (_, t) => t.lo >= vt.lo)

  /** The integer it compares the float with, if `u < e` or `e <= u` follows for that integer itself: any where it is
    * `strict`, else a literal that every float type has exactly.
    */
  def integer: Option[(Tree, Map[String, SymbolId])] = value match
    case Left(c) if c.abs <= (if strict then FloatBound.greatest else FloatBound.exact) && c.isWhole =>
      Some(Trees.IntLit(c.toBigInt, Span.NoSpan) -> at)
    case Right((e, _)) if strict => Some(e -> at)
    case _                       => None

private[typer] object FloatBound:
  /** Every integer up to `exact` is an `f32`; no integer type goes beyond `greatest`. */
  private val (exact, greatest) = (BigDecimal(1 << 24), BigDecimal(2).pow(64))

  /** The bounds that condition `c`, known to be true in scope `at`, states of the floats it compares, each with that
    * float: of `a.ieeeLt(b)` and `a.ieeeLe(b)` alone, which NaN makes false. The opposite of one that is false does not
    * follow.
    */
  def in(s: TyperState, c: Tree, at: Map[String, SymbolId]): List[(Tree, FloatBound)] = c match
    case m @ Trees.MethodCall(a, op @ ("ieeeLt" | "ieeeLe"), Some(List(b)), _)
        if s.memberOf(m).contains("Float" -> op) && isFloat(s, a) =>
      def side(u: Tree, other: Tree, upper: Boolean) =
        value(s, other, at).map((v, scope) => u -> FloatBound(v, scope, upper, op == "ieeeLt"))
      side(a, b, true).toList ++ side(b, a, false)
    case _ => Nil

  def isFloat(s: TyperState, t: Tree): Boolean = s.typeOf(t).map(s.unifier.resolve) match
    case Some(Type.PrimType("f32" | "f64")) => true
    case _                                  => false

  /** `t` as a literal or a converted integer, through the `let`s that bind it; and the scope it is in. */
  private def value(
      s: TyperState,
      t: Tree,
      at: Map[String, SymbolId]
  ): Option[(Either[BigDecimal, (Tree, VarType)], Map[String, SymbolId])] = t match
    case Trees.FloatLit(v, _)                                            => Some(Left(v) -> at)
    case Trees.UnaryOp(Trees.UnaryOperator.Neg, Trees.FloatLit(v, _), _) => Some(Left(-v) -> at)
    case Trees.Ident(n, _)                                               =>
      at.get(n).flatMap(s.lets.get).flatMap((init, scope) => value(s, init, scope))
    case m @ Trees.MethodCall(e, "toF64" | "toF32", None | Some(Nil), _)
        if s.memberOf(m).contains("ToFloat" -> m.method) =>
      s.typeOf(e).map(s.unifier.resolve).collect { case Type.PrimType(p) => p }.flatMap(VarType.integer)
        .map(vt => Right(e -> vt) -> at)
    case _ => None

/** What the conditions known at the site of `goal` say of floats and their truncations; `named`: that `goal` reads the
  * site's own code, not that of an element, whose bindings are renamed and have no bound.
  */
final private[typer] class FloatBounds(
    s: TyperState,
    ctx: Context,
    goal: RangeGoal,
    named: () => Boolean
):
  /** The bounds of the float `u` in `scope`, a binding or a field read ([[FloatBound]]), each with the code before the
    * site that it comes from.
    */
  private def of(u: Tree, scope: Map[String, SymbolId]): List[(FloatBound, List[Span])] =
    goal.path(u, scope).filter(_ => named()).toList.flatMap(p =>
      for
        (c, at) <- ctx.facts
        (x, b) <- Ranges.conjuncts(c).flatMap(FloatBound.in(s, _, at)) if goal.path(x, at).contains(p)
      yield b -> goal.ran(c, ctx)
    )

  /** Whether the float `u` truncated is in the range of `vt`, by the conditions known here (Rule E3.6.e.7). */
  def truncates(u: Tree, vt: VarType): Boolean =
    val known = of(u, ctx.local).filter(_._1.within(vt))
    goal.reliance.needed(known.flatMap(_._2))
    known.map(_._1.upper).distinct.sizeIs == 2

  /** The floats whose bounds are being read: an integer that one is compared with may be its own truncation. */
  private val reading = scala.collection.mutable.Set.empty[String]

  /** The float `u` truncated to a `vt`, one variable wherever it is written. It is at least each integer `u` is known to
    * be at least, and at most each that `u` is at most; where `u` is not negative, it is below each that `u` is below,
    * since it is not above `u`.
    */
  def truncated(u: Tree, scope: Map[String, SymbolId], vt: VarType): Term =
    goal.path(u, scope).filter(_ => FloatBound.isFloat(s, u)).fold(goal.fresh(vt)) { p =>
      val name = s"$p.truncated(${vt.spelling})"
      goal.vars(name) = vt
      if reading.add(name) then
        val known = of(u, scope)
        val above = known.collect { case (b, code) if b.positive => code }
        for
          (b, code) <- known
          e <- b.integer.flatMap(goal.term(_, _))
          below = b.upper && b.strict && above.nonEmpty
          op = if !b.upper then CmpOp.Ge else if below then CmpOp.Lt else CmpOp.Le
        do
          val bound = goal.reliance.on(code, List(Formula.Cmp(op, Term.Var(name), e)))
          goal.hyps ++= goal.reliance.on(if !below || above.contains(Nil) then Nil else above.flatten, bound)
        val _ = reading.remove(name)
      Term.Var(name)
    }
