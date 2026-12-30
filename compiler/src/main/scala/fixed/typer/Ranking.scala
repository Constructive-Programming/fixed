package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.SymbolId
import fixed.prover.{CmpOp, Formula, Props, Term}
import fixed.util.Span

import Ranking.{Amount, Call, Tried, arithmetic}
import Totality.{Code, Edge, Node}

/** Rule 7.4.h, point 1: whether the calls of a cycle end by measures. A measure gives each function of the cycle a
  * parameter, whose value a call may pass whole or in part, or an [[Amount]], an integer made of the parameters. Where it
  * rises at no call, the calls at which it falls (to a part, or from 0 or above) can not be made for ever, so they are
  * left out, and the cycles of the others are read in the same way with other measures. Any amount is a sound measure,
  * wherever it comes from: the prover shows the rest. It is asked only where no parts serve.
  */
final private[typer] class Ranking(s: TyperState):
  private type Scope = Map[String, SymbolId]

  /** Whether nothing makes `calls`, of functions to each other, for ever. The first measure that falls anywhere serves:
    * leaving out a call takes nothing from the others.
    */
  def ends(calls: List[Call]): Boolean =
    cycles(calls).forall { cycle =>
      val in = Cycle(cycle)
      in.measures.filter(m => cycle.forall(m.level)).map(m => cycle.filterNot(m.falls)).find(_.sizeIs < cycle.size)
        .exists(ends)
    }

  /** The first comparison read at `calls`. */
  def tried(calls: List[Call]): Option[Tried] =
    val in = Cycle(calls)
    calls.iterator.flatMap((c, e) => in.compared(c, e)).map((op, a, b) =>
      Tried(in.shown(a), in.shown(b), op == Trees.BinOperator.Eq || op == Trees.BinOperator.Neq)
    ).nextOption()

  /** The calls on a cycle of `calls`, those of functions that reach each other together. */
  private def cycles(calls: List[Call]): List[List[Call]] =
    val next = calls.groupMap(_._1.node)(_._2.to)
    @scala.annotation.tailrec
    def reach(seen: Set[Node], last: Set[Node]): Set[Node] =
      val more = last.flatMap(next.getOrElse(_, Nil)) -- seen
      if more.isEmpty then seen else reach(seen ++ more, more)
    val from = next.keySet.map(n => n -> reach(Set.empty, Set(n))).toMap
    val around = (n: Node) => from.get(n).toSet.flatten.filter(from.get(_).exists(_(n)))
    calls.filter((c, e) => around(c.node)(e.to)).groupBy((c, _) => around(c.node)).values.toList
      .sortBy(part => calls.indexOf(part.head))

  /** The calls `calls` of a cycle, read. */
  final private class Cycle(calls: List[Call]):
    private val codes = calls.map(_._1).distinctBy(_.node)

    /** The names each function sees outside its body, its parameters among them. */
    private val whole: Map[Node, Scope] =
      codes.map(c => c.node -> c.fn.body.flatMap(s.contextOf).fold(Map.empty)(_.local)).toMap

    private val params: Map[Node, List[Option[SymbolId]]] =
      codes.map(c => c.node -> c.params.map(whole(c.node).get)).toMap

    /** The names bound outside every function of the cycle, which no call on it binds again. */
    private val outside: Set[SymbolId] =
      whole.values.map(_.values.toSet).reduceOption(_ & _).getOrElse(Set.empty) -- params.values.flatten.flatten

    /** `t` in `scope`, code of `c`, as an amount; a `let` is what it is bound to. */
    private def read(t: Tree, scope: Scope, c: Code): Option[Amount] = t match
      case Trees.IntLit(v, _)                                  => Some(Amount.Number(v))
      case Trees.Ascribed(a, _, _)                             => read(a, scope, c)
      case Trees.BinOp(op, a, b, _) if arithmetic.contains(op) =>
        read(a, scope, c).zip(read(b, scope, c)).map(Amount.Made(op, _, _))
      case Trees.Ident(n, _) =>
        scope.get(n).flatMap { id =>
          params(c.node).indexOf(Some(id)) match
            case -1 if outside(id) => Some(Amount.Outside(id))
            case -1                => s.lets.get(id).flatMap((init, at) => read(init, at, c))
            case i                 => Some(Amount.Param(c.params(i), i))
        }
      case m: Trees.MethodCall =>
        Ranges.measured(s, m).zip(read(m.receiver, scope, c)).collect {
          case (part, of @ (_: Amount.Param | _: Amount.Outside)) => Amount.Part(of, part)
        }
      case _ => None

    /** The comparisons known at call `e` of `c`, their sides as amounts. */
    def compared(c: Code, e: Edge): List[(Trees.BinOperator, Amount, Amount)] =
      for
        at <- e.args.flatMap(s.contextOf).take(1)
        (condition, scope) <- at.facts
        case Trees.BinOp(op, a, b, _) <- Trees.subtrees(condition) if Props.comparison.contains(op)
        (x, y) <- read(a, scope, c).zip(read(b, scope, c))
      yield (op, x, y)

    /** The measures to try: each parameter by its parts, each as an integer, and the distance between the sides of each
      * comparison known at a call, in either order; of the other functions of the cycle, what they pass for it.
      */
    def measures: Iterator[Measure] = lines.iterator.map(Parts(_)) ++ amounts.iterator.map(Amounts(_))

    /** Each parameter with those the other functions pass for it, whole or in part. */
    private def lines: List[Map[Node, Int]] =
      codes.flatMap(c => c.params.indices.map(i => Map(c.node -> i)))
        .flatMap(spread(_)((j, _, e) => e.same.get(j).orElse(e.descent.get(j)))).distinct

    private def amounts: List[Map[Node, Amount]] =
      val distances = calls.flatMap((c, e) =>
        compared(c, e).flatMap((_, a, b) => List(b -> a, a -> b)).map((x, y) =>
          c.node -> Amount.Made(Trees.BinOperator.Sub, x, y)
        )
      )
      val counters = codes.flatMap(c => c.params.zipWithIndex.map((p, i) => c.node -> Amount.Param(p, i)))
      (counters ++ distances).distinct.flatMap((n, a) => spread(Map(n -> a))(passed)).distinct

    /** `m` for every function of the cycle: one that has none and calls one that has takes what it passes there, by
      * `back`.
      */
    @scala.annotation.tailrec
    private def spread[A](m: Map[Node, A])(back: (A, Code, Edge) => Option[A]): Option[Map[Node, A]] =
      if m.sizeIs == codes.size then Some(m)
      else
        val more = calls.iterator.filterNot((c, _) => m.contains(c.node)).flatMap((c, e) =>
          m.get(e.to).flatMap(back(_, c, e)).map(c.node -> _)
        ).nextOption()
        more match
          case Some(found) => spread(m + found)(back)
          case None        => None

    /** The amount `a` of the function that call `e` of `c` calls, over `c`'s parameters. For a parameter that gets
      * something else, as `n / 2`, it is the first parameter named there.
      */
    private def passed(a: Amount, c: Code, e: Edge): Option[Amount] = a match
      case Amount.Param(_, i) => e.args.lift(i).flatMap(x =>
          s.contextOf(x).flatMap { at =>
            read(x, at.local, c).orElse(named(x, at.local, c).nextOption())
          }
        )
      case Amount.Made(op, l, r) => passed(l, c, e).zip(passed(r, c, e)).map(Amount.Made(op, _, _))
      case Amount.Part(of, part) =>
        passed(of, c, e).collect { case p @ (_: Amount.Param | _: Amount.Outside) => Amount.Part(p, part) }
      case other => Some(other)

    /** The parameters of `c` named in `t`, in `scope`, or in what a `let` named there is bound to. */
    private def named(t: Tree, scope: Scope, c: Code): Iterator[Amount] =
      Trees.subtrees(t).iterator.collect { case n: Trees.Ident => n }.flatMap(n =>
        read(n, scope, c).collect { case p: Amount.Param => p }.iterator ++
          scope.get(n.name).flatMap(s.lets.get).iterator.flatMap((init, at) => named(init, at, c))
      )

    /** One value of each function, which `falls` in a call where that passes less, in an order in which nothing falls for
      * ever, and is `level` there where it passes no more.
      */
    sealed trait Measure:
      def level(call: Call): Boolean
      def falls(call: Call): Boolean

    /** The parameter `at` of each function: a call passes it whole, or a strict sub-value. */
    final private class Parts(at: Map[Node, Int]) extends Measure:
      private def passes(from: Map[Int, Int], call: Call) = from.get(at(call._2.to)).contains(at(call._1.node))
      def level(call: Call): Boolean = passes(call._2.same, call) || falls(call)
      def falls(call: Call): Boolean = passes(call._2.descent, call)

    final private class Amounts(m: Map[Node, Amount]) extends Measure:
      def level(call: Call): Boolean = holds(m, call)((now, next) => Formula.Cmp(CmpOp.Le, next, now))
      def falls(call: Call): Boolean = holds(m, call)((now, next) =>
        Formula.And(Formula.Cmp(CmpOp.Ge, now, RangeGoal.zeroC), Formula.Cmp(CmpOp.Lt, next, now))
      )

    /** The state for a call in the prelude's code: no budget of a package decides its goals and no lock records them, but
      * the compiler brings their results ([[Stdlib.goals]]). The prelude's own state decides them with its other goals.
      */
    private lazy val ofPrelude: TyperState =
      if s.inPrelude then s else s.copy(goals = RangeGoals(recorded = Stdlib.goals), inPrelude = true)

    /** Whether the prover shows `goal` of the measure `m` at a call and in it. None of it is known where the call does
      * not pass its arguments, as where the function is a value.
      */
    private def holds(m: Map[Node, Amount], call: Call)(goal: (Term, Term) => Formula): Boolean =
      val (c, e) = call
      val shown =
        for
          x <- e.args.headOption if params.get(e.to).exists(_.sizeIs == e.args.size)
          at <- s.contextOf(x)
          range = RangeGoal(if c.prelude then ofPrelude else s, at, None, e.span, branches = true, callee = true)
          own = c.params.map(p => Trees.Ident(p, Span.NoSpan))
          now <- term(m(c.node), own, whole(c.node), range)
          next <- term(m(e.to), e.args, at.local, range)
        yield
          range.assumeFacts()
          range.proves(goal(now, next), "T027")
      shown.contains(true)

    /** The amount `a` where the parameters are `args`, in `scope`. */
    private def term(a: Amount, args: List[Tree], scope: Scope, range: RangeGoal): Option[Term] =
      def value(of: Amount): Option[(Tree, Scope)] = of match
        case Amount.Param(_, i) => args.lift(i).map(_ -> scope)
        case Amount.Outside(id) =>
          val name = s.symbols(id).name
          Some(Trees.Ident(name, Span.NoSpan) -> Map(name -> id))
        case _ => None
      a match
        case Amount.Number(v)      => Some(Term.Const(v))
        case Amount.Made(op, l, r) =>
          term(l, args, scope, range).zip(term(r, args, scope, range)).map(arithmetic(op)(_, _))
        case Amount.Part(of, part) => value(of).flatMap((t, at) => range.sizeIn(t, part, at))
        case of                    => value(of).flatMap(range.term(_, _))

    /** `a` as Fixed text. */
    def shown(a: Amount): String = a match
      case Amount.Number(v)      => v.toString
      case Amount.Param(name, _) => name
      case Amount.Outside(id)    => s.symbols(id).name
      case Amount.Part(of, part) => s"${shown(of)}.$part()"
      case Amount.Made(op, l, r) =>
        val sign = if op == Trees.BinOperator.Add then "+" else if op == Trees.BinOperator.Sub then "-" else "*"
        s"(${shown(l)} $sign ${shown(r)})"

private[typer] object Ranking:
  /** A call and the function that makes it. */
  type Call = (Code, Edge)

  /** Whether the typer gave `x` a bounded integer type. */
  def integer(s: TyperState, x: Tree): Boolean = s.typeOf(x).exists {
    case fixed.core.Type.PrimType(p) => Ranges.bounded(p).isDefined
    case _                           => false
  }

  /** The sides `a` and `b` of a comparison, and whether it is `==` or `!=`. */
  final case class Tried(a: String, b: String, equality: Boolean)

  /** An integer that a function's parameters give, or a value ([[Amount.Param]], [[Amount.Outside]]) whose size is one:
    * parameter `i`, a name bound outside the cycle, the size or side of one of these.
    */
  private enum Amount:
    case Number(v: BigInt)
    case Param(name: String, i: Int)
    case Outside(id: SymbolId)
    case Part(of: Amount, name: String)
    case Made(op: Trees.BinOperator, l: Amount, r: Amount)

  private val arithmetic: Map[Trees.BinOperator, (Term, Term) => Term] = Map(
    Trees.BinOperator.Add -> Term.Add.apply,
    Trees.BinOperator.Sub -> Term.Sub.apply,
    Trees.BinOperator.Mul -> Term.Mul.apply
  )
