package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.SymbolId
import fixed.prover.{CmpOp, Formula, Obligation, Props, Term}
import fixed.util.Span

import Totality.{Code, Edge, Node}

/** Rule 7.4.h, point 1, for integers: a call is smaller where the static prover shows that its argument is at least 0 and
  * below the caller's parameter, since no sequence of integers falls for ever and stays at 0 or above. The premises are
  * those of a range goal at the argument (`spec/effects.md` Rule E3.6.d), and the goal is recorded as one. A function
  * that calls itself also descends where the distance between two sides of a comparison does ([[nears]]).
  */
final private[typer] class Descent(s: TyperState):
  private val asked = scala.collection.mutable.Map.empty[(Node, Int, Span), Boolean]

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

  /** The two sides of a comparison known at a call, in either order, and the scope they are written in. */
  private type Distance = (Tree, Tree, Map[String, SymbolId])

  /** Whether one distance `b - a` is at least 0 at each of `calls`, all of one function to itself, and smaller in the
    * call: integers that fall for ever are not all at least 0. Any distance over the parameters would do, so where the
    * comparison is written matters to no proof; what must hold is that it is the same one at every call.
    */
  def nears(calls: List[(Code, Edge)]): Boolean =
    calls.headOption.toList.flatMap((_, e) => distances(e)).exists(d => calls.forall(nearer(d, _, _)))

  /** The two sides of the first comparison [[nears]] reads at call `e` of `from`, as text. */
  def tried(from: Code, e: Edge): Option[(String, String)] =
    distances(e).iterator.flatMap(measured(_, from, e)).map((_, now, _) =>
      (Obligation.show(now._1, Refinements.binding), Obligation.show(now._2, Refinements.binding))
    ).nextOption()

  private def distances(e: Edge): List[Distance] =
    for
      at <- e.args.flatMap(s.contextOf).take(1)
      (condition, scope) <- at.facts
      case Trees.BinOp(op, a, b, _) <- Trees.subtrees(condition) if Props.comparison.contains(op)
      (x, y) <- List(a -> b, b -> a)
    yield (x, y, scope)

  private def nearer(d: Distance, from: Code, e: Edge): Boolean =
    measured(d, from, e).exists { case (goal, (a, b), (a1, b1)) =>
      goal.assumeFacts()
      val (now, next) = (Term.Sub(b, a), Term.Sub(b1, a1))
      goal.proves(
        Formula.And(Formula.Cmp(CmpOp.Ge, now, RangeGoal.zeroC), Formula.Cmp(CmpOp.Lt, next, now)),
        "T027"
      )
    }

  /** The sides of `d` in `from` and in its call `e` of itself, and the goal that names them. None where a side is not
    * made of integer literals, `+`, `-`, `*`, and names (or their sizes and sides) that are parameters or are bound
    * outside the function, which are the same in every call of it; nor where `e` is no call with its arguments.
    */
  private def measured(d: Distance, from: Code, e: Edge): Option[(RangeGoal, (Term, Term), (Term, Term))] =
    for
      whole <- from.fn.body.flatMap(s.contextOf) if e.args.sizeIs == from.params.size
      first <- e.args.headOption
      at <- s.contextOf(first)
      goal = RangeGoal(s, at, None, first.span, branches = true)
      (x, y, scope) = d
      passed = from.params.zip(e.args).flatMap((p, arg) => whole.local.get(p).map(_ -> arg)).toMap

      /** What `name`, written in the comparison, is in the call, and its scope. */
      moved = (name: Trees.Ident) =>
        scope.get(name.name).filter(whole.local.values.toSet).map(id =>
          passed.get(id).fold(name -> scope)(_ -> at.local)
        )
      side = (next: Boolean) =>
        def read(t: Tree): Option[Term] = t match
          case Trees.IntLit(v, _)                                  => Some(Term.Const(v))
          case Trees.BinOp(op, a, b, _) if arithmetic.contains(op) => read(a).zip(read(b)).map(arithmetic(op)(_, _))
          case n: Trees.Ident                                      =>
            moved(n).flatMap((arg, of) => if next then goal.term(arg, of) else goal.term(n, scope))
          case m @ Trees.MethodCall(n: Trees.Ident, _, _, _) =>
            for
              part <- goal.measured(m)
              (arg, of) <- moved(n)
              size <- if next then goal.sizeIn(arg, part, of) else goal.sizeIn(n, part, scope)
            yield size
          case _ => None
        read(x).zip(read(y))
      now <- side(false)
      next <- side(true)
    yield (goal, now, next)

  private val arithmetic: Map[Trees.BinOperator, (Term, Term) => Term] = Map(
    Trees.BinOperator.Add -> Term.Add.apply,
    Trees.BinOperator.Sub -> Term.Sub.apply,
    Trees.BinOperator.Mul -> Term.Mul.apply
  )
