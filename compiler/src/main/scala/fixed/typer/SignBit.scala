package fixed.typer

import fixed.ast.Trees
import fixed.core.{Context, Type}
import fixed.prover.{CmpOp, Formula, Obligation, Term, VarType}

/** The goal `n < 2^63` of a conversion between a float and the `u64` `n` (`spec/effects.md` Rule E3.6.e.10): where it is
  * proved, the conversion of a signed integer gives the same, in one instruction on every processor.
  */
private[typer] object SignBit:
  private val limit: Term = Term.Const(VarType.I64.hi)

  /** What the prover finds for `t`, the conversion of an integer to a float; none if it is no `u64`. */
  def ofConversion(s: TyperState, t: Trees.MethodCall)(using ctx: Context): Option[ReadGoal] =
    val g = goalAt(s, t)
    Option.when(s.typeOf(t.receiver).map(s.unifier.resolve).contains(Type.PrimType("u64")))(t.receiver).flatMap(g.here)
      .map(clear(g, _))

  /** What it finds for `t`, a truncation to `u64` that fits. */
  def ofTruncation(s: TyperState, t: Trees.MethodCall)(using ctx: Context): ReadGoal =
    val g = goalAt(s, t)
    clear(g, g.floats.truncated(t.receiver, ctx.local, VarType.U64))

  private def goalAt(s: TyperState, t: Trees.MethodCall)(using ctx: Context) =
    RangeGoal(s, ctx, None, t.span, arrays = true, branches = true)

  private def clear(g: RangeGoal, n: Term) = g.fits(Formula.Cmp(CmpOp.Le, n, limit), None)

  /** `entry`, the obligation of `goal`, if it is such a goal and nothing in the obligation can prove it, so that the
    * prover is not asked: it has no variable of a narrower type and no premise with a constant between 1 and 2^63. Most
    * goals of a function that its callers prove are so.
    */
  def unbounded(goal: Formula, entry: => Option[Obligation]): Option[Obligation] =
    if !asks(goal) then None
    else entry.filter(ob => ob.vars.forall(_._2 == VarType.U64) && !ob.hypotheses.exists(Obligation.constant(_, small)))

  def asks(goal: Formula): Boolean = goal match
    case Formula.Cmp(CmpOp.Le, _, `limit`) => true
    case _                                 => false

  private def small(v: BigInt): Boolean = v.abs > 1 && v <= VarType.I64.hi
