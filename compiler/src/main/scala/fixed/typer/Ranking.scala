package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{SymbolId, Type}
import fixed.prover.{CmpOp, Formula, Term, VarType}
import fixed.source.Span

import Origins.{Found, Place, Scope}
import Ranking.{Amount, Call, Tried, arithmetic}
import Totality.{Code, Edge, Node}
import Weights.Weight

/** Rule 7.4.h, point 1: whether the calls of a cycle end by measures. A measure gives each function of the cycle a
  * part of a parameter, or an [[Amount]], an integer made of the parameters. Where it rises at no call, the calls at
  * which it falls (to a part of the value, to a value that weighs less, or from 0 or above) can not be made for ever, so
  * they are left out, and the cycles of the others are read in the same way with other measures. Any amount is a sound
  * measure, wherever it comes from: the prover shows the rest. It is asked only where no value serves.
  *
  * `tree`: the program. `types`: what a function's type parameters stand for where it is judged.
  */
final private[typer] class Ranking(s: TyperState, tree: Tree, types: Code => Map[SymbolId, Type] = _.at):
  private val places = Origins(s, tree :: Stdlib.prelude)
  private val weights =
    val functions = Weights.Functions(s, tree, places)
    List(false, true).map(Weights(s, places, functions, _))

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

    /** The names that no call on the cycle binds to another value: those bound outside every function of it, and the
      * parameters of its only function that each call passes on.
      */
    private val outside: Set[SymbolId] =
      val steady = codes match
        case List(c) => params(c.node).zipWithIndex.collect {
            case (Some(id), i) if calls.forall((_, e) => !e.derived && e.same.get(i).contains(i)) => id
          }
        case _ => Nil
      whole.values.map(_.values.toSet).reduceOption(_ & _).getOrElse(Set.empty) -- params.values.flatten.flatten ++
        steady

    /** The position of the parameter of `n` that `p` is a part of. */
    private def position(p: Place, n: Node): Option[Int] =
      p.root.left.toOption.map(id => params(n).indexOf(Some(id))).filter(_ >= 0)

    /** What call `e` passes for the parameter that `p` is a part of; none where the code does not say it. */
    private def argument(p: Place, e: Edge): Option[Tree] =
      position(p, e.to).filter(_ => !e.derived && params(e.to).sizeIs == e.args.size).map(e.args)

    /** `t` in `scope`, code of `c`, as an amount; a `let` is what it is bound to. */
    private def read(t: Tree, scope: Scope, c: Code): Option[Amount] = t match
      case Trees.IntLit(v, _)                                  => Some(Amount.Number(v))
      case Trees.Ascribed(a, _, _)                             => read(a, scope, c)
      case Trees.BinOp(op, a, b, _) if arithmetic.contains(op) =>
        read(a, scope, c).zip(read(b, scope, c)).map(Amount.Made(op, _, _))
      case m: Trees.MethodCall if Ranges.measured(s, m).isDefined =>
        part(m.receiver, Ranges.measured(s, m), scope, c).orElse(fixed(t, scope))
      case _ =>
        part(t, None, scope, c).orElse(fixed(t, scope)).orElse(t match
          case Trees.Ident(n, _) => scope.get(n).flatMap(s.lets.get).flatMap((init, at) => read(init, at, c))
          case _                 => None)

    private def part(t: Tree, size: Option[String], scope: Scope, c: Code): Option[Amount] =
      places.of(t, scope).filter(position(_, c.node).isDefined).map(Amount.Part(_, size))

    /** `t`, if every call on the cycle finds the same value for it: it names only what is bound outside. */
    private def fixed(t: Tree, scope: Scope): Option[Amount] =
      Option.when(Trees.subtrees(t).forall {
        case Trees.Ident(n, _)   => scope.get(n).forall(outside)
        case _: Trees.LambdaExpr => false
        case _                   => true
      })(Amount.Fixed(t, scope))

    /** The comparisons known at call `e` of `c`, their sides as amounts. */
    def compared(c: Code, e: Edge): List[(Trees.BinOperator, Amount, Amount)] =
      for
        at <- e.args.flatMap(s.contextOf).take(1)
        (condition, scope) <- at.facts
        case Trees.BinOp(op, a, b, _) <- Trees.subtrees(condition) if Conditions.comparison.contains(op)
        (x, y) <- read(a, scope, c).zip(read(b, scope, c))
      yield (op, x, y)

    /** The measures to try: each parameter by its parts, each value in it by its weight, each integer in it, and the
      * distance between the sides of each comparison known at a call, in either order; of the other functions of the
      * cycle, what they pass for it.
      */
    def measures: Iterator[Measure] =
      lines.iterator.map(Parts(_)) ++ values.iterator.flatMap(m => weights.map(Weighed(m, _))) ++
        amounts.iterator.map(Amounts(_))

    /** Each parameter with those the other functions pass for it, whole or in part. */
    private def lines: List[Map[Node, Int]] =
      codes.flatMap(c => c.params.indices.map(i => Map(c.node -> i)))
        .flatMap(spread(_)((j, _, e) => e.same.get(j).orElse(e.descent.get(j)))).distinct

    /** The values that each function has whatever is passed: its parameters and the parts of them. */
    private val components: List[(Node, Place, Type)] =
      for
        c <- codes
        id <- params(c.node).flatten
        (steps, t) <- places.components(s.symbols(id).info)
      yield (c.node, Place(Left(id), steps), t)

    private def values: List[Map[Node, Place]] =
      components.filter((_, _, t) => Ranges.dataType(s, t).isDefined && !Ranges.isArray(s, t))
        .flatMap((n, p, _) => spread(Map(n -> p))(source)).distinct

    /** The first of `c`'s values that call `e` passes, whole or in part, at place `p` of the function it calls. */
    private def source(p: Place, c: Code, e: Edge): Option[Place] =
      for
        x <- argument(p, e)
        of <- s.contextOf(x).flatMap(at => weights.last.at(x, at.local, p.steps))
        q <- of.parts.keysIterator.filter(position(_, c.node).isDefined).nextOption()
        (_, found, _) <- components.filter((n, k, _) => n == c.node && k.root == q.root && q.steps.startsWith(k.steps))
          .maxByOption(_._2.steps.size)
      yield found

    private def amounts: List[Map[Node, Amount]] =
      val distances = calls.flatMap((c, e) =>
        compared(c, e).flatMap((_, a, b) => List(b -> a, a -> b)).map((x, y) =>
          c.node -> Amount.Made(Trees.BinOperator.Sub, x, y)
        )
      )
      val counters = components.filter((n, _, t) =>
        codes.find(_.node == n).flatMap(c => Ranges.primitive(s, t, types(c))).exists(_ != VarType.Bool)
      ).map((n, p, _) => n -> Amount.Part(p, None))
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
      case Amount.Part(p, size) =>
        argument(p, e).flatMap(x =>
          s.contextOf(x).flatMap(at => places.at(x, at.local, p.steps)).flatMap {
            case Found.At(q) => Option.when(position(q, c.node).isDefined)(Amount.Part(q, size))
            case Found.Code(t, scope) if size.isDefined => part(t, size, scope, c)
            case Found.Code(t, scope)                   => read(t, scope, c).orElse(named(t, scope, c).nextOption())
            case Found.Other                            => None
          }
        )
      case Amount.Made(op, l, r) => passed(l, c, e).zip(passed(r, c, e)).map(Amount.Made(op, _, _))
      case other                 => Some(other)

    /** The parameters of `c` named in `t`, in `scope`, or in what a `let` named there is bound to. */
    private def named(t: Tree, scope: Scope, c: Code): Iterator[Amount] =
      Trees.subtrees(t).iterator.collect { case n: Trees.Ident => n }.flatMap(n =>
        part(n, None, scope, c).iterator ++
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

    /** The value `m` of each function, by its weight. */
    final private class Weighed(m: Map[Node, Place], by: Weights) extends Measure:
      private def less(call: Call): Option[Boolean] =
        val (c, e) = call
        for
          x <- argument(m(e.to), e)
          at <- s.contextOf(x)
          next <- by.at(x, at.local, m(e.to).steps)
          less <- by.falls(next, Weight.of(m(c.node)), at.local)
        yield less
      def level(call: Call): Boolean = less(call).isDefined
      def falls(call: Call): Boolean = less(call).contains(true)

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
      * not pass its arguments, as where the function is a value, and none taken from members that a program's type may
      * write otherwise.
      */
    private def holds(m: Map[Node, Amount], call: Call)(goal: (Term, Term) => Formula): Boolean =
      val (c, e) = call
      val shown =
        for
          x <- e.args.headOption
          at <- s.contextOf(x)
          range = RangeGoal(
            if c.prelude then ofPrelude else s,
            at,
            e.span,
            callee = true,
            arrays = true,
            types = types(c)
          )
          now <- term(m(c.node), range)((p, size) => valueAt(p, size, range))
          next <- term(m(e.to), range)((p, size) =>
            argument(p, e).flatMap(places.at(_, at.local, p.steps)).flatMap {
              case Found.At(q)          => valueAt(q, size, range)
              case Found.Code(t, scope) => size.fold(range.term(t, scope))(range.sizeIn(t, _, scope))

              /** The function called finds no value there, so it makes no call that this measure is read at. */
              case Found.Other => Option.when(size.isEmpty)(Term.Const(-1))
            }
          )
        yield
          at.local.values.foreach(id => same(id, range))
          range.assumeFacts()
          range.proves(goal(now, next), "T027") && range.onCalls.isEmpty
      shown.contains(true)

    /** The amount `a`, `part` its parts of the parameters. */
    private def term(a: Amount, range: RangeGoal)(part: (Place, Option[String]) => Option[Term]): Option[Term] = a match
      case Amount.Number(v)       => Some(Term.Const(v))
      case Amount.Fixed(t, scope) => range.term(t, scope)
      case Amount.Part(p, size)   => part(p, size)
      case Amount.Made(op, l, r)  => term(l, range)(part).zip(term(r, range)(part)).map(arithmetic(op)(_, _))

    /** The value at place `p` of a parameter, or its size; none where the call does not know that `p` is there. */
    private def valueAt(p: Place, size: Option[String], range: RangeGoal): Option[Term] =
      p.root.left.toOption.filter(_ => places.present(p, range.ctx.local)).flatMap { id =>
        val name = s.symbols(id).name
        lazy val (t, in) = (Trees.Ident(name, Span.NoSpan), Map(name -> id))
        if p.steps.isEmpty then size.fold(range.term(t, in))(range.sizeIn(t, _, in))
        else
          val (called, of) = p.steps.foldLeft(range.name(id) -> s.symbols(id).info) { case ((n, t), step) =>
            range.invariants(n, t, places.spelled(step))
            (n + places.spelled(step), places.typed(t, step))
          }
          range.named(called, of, size)
      }

    /** That what a pattern within a pattern binds to `id` is the part it takes; [[Guards.paths]] says it of the others. */
    private def same(id: SymbolId, range: RangeGoal): Unit =
      val p = places.named(id)
      if p.steps.sizeIs > 1 && !range.ctx.paths.contains(id) &&
        range.typed(s.symbols(id).info).exists(_ != VarType.Bool)
      then
        range.hyps ++= valueAt(Place(Left(id)), None, range).zip(valueAt(p, None, range))
          .map(Formula.Cmp(CmpOp.Eq, _, _))

    /** `a` as Fixed text. */
    def shown(a: Amount): String = a match
      case Amount.Number(v)     => v.toString
      case Amount.Fixed(t, _)   => text(t)
      case Amount.Part(p, size) =>
        val fields = p.steps.map(step => places.spelled(step).dropWhile(_ != '.')).mkString
        s"${p.root.fold(s.symbols(_).name, _ => "")}$fields${size.fold("")(m => s".${m.stripSuffix("()")}()")}"
      case Amount.Made(op, l, r) =>
        val sign = if op == Trees.BinOperator.Add then "+" else if op == Trees.BinOperator.Sub then "-" else "*"
        s"(${shown(l)} $sign ${shown(r)})"

    private def text(t: Tree): String = t match
      case Trees.Ident(n, _)              => n
      case Trees.IntLit(v, _)             => v.toString
      case Trees.MethodCall(of, m, as, _) => s"${text(of)}.$m${as.fold("")(_.map(text).mkString("(", ", ", ")"))}"
      case Trees.Apply(f, as, _)          => s"${text(f)}${as.map(text).mkString("(", ", ", ")")}"
      case _                              => "…"

private[typer] object Ranking:
  /** A call and the function that makes it. */
  type Call = (Code, Edge)

  /** Whether `x` has a bounded integer type where the type parameters stand for `types`. */
  def integer(s: TyperState, x: Tree, types: Map[SymbolId, Type]): Boolean =
    s.typeOf(x).flatMap(Ranges.primitive(s, _, types)).exists(_ != VarType.Bool)

  /** The sides `a` and `b` of a comparison, and whether it is `==` or `!=`. */
  final case class Tried(a: String, b: String, equality: Boolean)

  /** An integer that a function's parameters give: a part of one, or its size or side `size`; `t`, whose names are bound
    * outside the cycle.
    */
  private enum Amount:
    case Number(v: BigInt)
    case Fixed(t: Tree, scope: Scope)
    case Part(p: Place, size: Option[String])
    case Made(op: Trees.BinOperator, l: Amount, r: Amount)

  private val arithmetic: Map[Trees.BinOperator, (Term, Term) => Term] = Map(
    Trees.BinOperator.Add -> Term.Add.apply,
    Trees.BinOperator.Sub -> Term.Sub.apply,
    Trees.BinOperator.Mul -> Term.Mul.apply
  )
