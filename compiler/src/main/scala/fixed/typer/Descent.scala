package fixed.typer

import scala.collection.mutable

import fixed.ast.{Tree, Trees}
import fixed.prover.{CmpOp, Formula}
import fixed.util.Span

import Totality.{Code, Edge, Node}

/** Rule 7.4.h, point 1, for integers: a call is smaller where the static prover shows that its argument is at least 0 and
  * below the caller's parameter, since no sequence of integers falls for ever and stays at 0 or above. The premises are
  * those of a range goal at the argument (`spec/effects.md` Rule E3.6.d), and the goal is recorded as one.
  */
final private[typer] class Descent(s: TyperState):
  private val asked = mutable.Map.empty[(Node, Int, Span), Boolean]

  /** Whether call `e` of `from` passes in position `j` an integer from 0 up to `from`'s parameter `i`, which it excludes. */
  def smaller(from: Code, i: Int, e: Edge, j: Int): Boolean =
    e.args.lift(j).filter(integer).exists(x => asked.getOrElseUpdate((from.node, i, x.span), below(from, i, x)))

  /** Whether the typer gave `x` a bounded integer type. */
  def integer(x: Tree): Boolean = s.typeOf(x).map(s.unifier.zonk).exists {
    case fixed.core.Type.PrimType(p) => Ranges.bounded(p).isDefined
    case _                           => false
  }

  /** The parameter is read in the scope of the whole body: a `let` around the call may hide its name. */
  private def below(from: Code, i: Int, x: Tree): Boolean =
    val proof =
      for
        at <- s.contextOf(x)
        whole <- from.fn.body.flatMap(s.contextOf)
        goal = RangeGoal(s, at, None, x.span, branches = true)
        arg <- goal.term(x, at.local)
        parameter <- goal.term(Trees.Ident(from.params(i), Span.NoSpan), whole.local)
      yield
        goal.assumeFacts()
        goal.proves(
          Formula.And(Formula.Cmp(CmpOp.Ge, arg, RangeGoal.zeroC), Formula.Cmp(CmpOp.Lt, arg, parameter)),
          "T027"
        )
    proof.contains(true)
