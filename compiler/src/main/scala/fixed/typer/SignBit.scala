package fixed.typer

import fixed.ast.Trees
import fixed.core.Type
import fixed.prover.{CmpOp, Formula, Obligation, Sort, Term, VarType}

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
    RangeGoal(s, ctx, t.span, arrays = true)

  private def clear(g: RangeGoal, n: Term) = g.fits(Formula.Cmp(CmpOp.Le, n, limit), None)

  /** `entry`, the obligation of `goal`, if `goal` says that a value is at most some number and nothing in the obligation
    * can prove it, so that the prover is not asked: it has no variable of a type within that number, and no constant
    * from 2 to one more than that number (`v < 2^63`) in a premise or in the value. Most goals of a function that its
    * callers prove are so, and most of an integer that becomes a float ([[Ranges.held]]).
    */
  def unbounded(goal: Formula, entry: => Option[Obligation]): Option[Obligation] =
    val most = goal match
      case Formula.Cmp(CmpOp.Le, v, `limit`) => Some(v -> VarType.I64.hi)
      case Formula.And(Formula.Cmp(CmpOp.Ge, v, Term.Const(l)), Formula.Cmp(CmpOp.Le, w, Term.Const(h)))
          if v == w && l == -h => Some(v -> h)
      case _ => None
    most.flatMap { (v, n) =>
      val small = (c: BigInt) => c.abs > 1 && c <= n + 1
      val wide = (sort: Sort) =>
        sort match
          case t: VarType => t.hi > n
          case _          => false
      entry.filter(ob => ob.vars.forall(x => wide(x._2)) && !(v :: ob.hypotheses).exists(Obligation.constant(_, small)))
    }

  def asks(goal: Formula): Boolean = goal match
    case Formula.Cmp(CmpOp.Le, _, `limit`) => true
    case _                                 => false
