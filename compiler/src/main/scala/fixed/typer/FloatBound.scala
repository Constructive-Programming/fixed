package fixed.typer

import fixed.ast.*
import fixed.core.{SymbolId, Type}
import fixed.prover.VarType
import fixed.util.Span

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
