package fixed.typer

import fixed.ast.Trees
import fixed.core.{Context, Proto, Type}

/** The type of `!a` (`spec/stdlib.md` §4.5): on `bool` the machine's negation; on another type, which must satisfy
  * `Boolean`, `a.not`, of `a`'s type. An operand whose type nothing fixes, or that is not `Boolean`, is `bool` (T002).
  */
private[typer] object Negation:

  /** What the operand is typed against: the expected type where it is a `Boolean` type other than `bool`. */
  def proto(s: TyperState, pt: Proto): Proto =
    if pt.expected.exists(e => boolean(s, s.unifier.zonk(e)).isDefined) then pt else Proto.Wildcard

  /** `!a`, its operand typed against `proto`; an expected type the operand missed is reported already, so it is kept. */
  def apply(typed: (TyperState, Type), t: Trees.UnaryOp, proto: Proto)(using ctx: Context): (TyperState, Type) =
    val (s, ty) = typed
    val operand = s.unifier.zonk(ty)
    val missed = proto.expected.map(s.unifier.zonk).filter(_ != operand)
    lazy val negated = boolean(s, operand) match
      case Some(c) => (Typer.requireBound(s, BoundCheck(operand, c, "!", t.span, ctx.owner)), operand)
      case None    => (Typer.unify(s, t.operand.span, Typer.bool, ty), Typer.bool)
    missed.fold(negated)(e => (s, e))

  private def boolean(s: TyperState, t: Type) =
    t match
      case Typer.bool | Type.TypeVar(_) | Type.AppliedVar(_, _) => None
      case _ => s.symbols.prelude.get("Boolean").filter(c => Satisfaction.holds(s, t, c, Nil).nonEmpty)
