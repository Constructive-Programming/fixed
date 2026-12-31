package fixed.typer

import cats.syntax.all.*
import fixed.ast.*
import fixed.core.*
import fixed.prover.{CmpOp, Formula, Term}
import fixed.source.Span

import Origins.{Found, Place, Scope}
import Ranking.{Amount, Call, Measure, Tried, arithmetic}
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
  private[typer] val places = Origins(s, tree :: Stdlib.prelude)
  private val weights =
    val functions = Weights.Functions(s, tree)
    List(false, true).map(Weights(s, places, functions, _))

  /** Whether nothing makes `calls`, of functions to each other, for ever. The first measure that falls anywhere serves:
    * leaving out a call takes nothing from the others.
    */
  def ends(calls: List[Call]): Boolean =
    cycles(calls).forall { cycle =>
      Cycle(cycle).measures.flatMap(falls => cycle.traverse(call => falls(call).map(call -> _)))
        .map(_.collect { case (call, false) => call }).find(_.sizeIs < cycle.size).exists(ends)
    }

  /** Whether each of `calls`, of one function to itself, passes, at `steps` of the first argument, a value that is `op`
    * the one there in the parameter.
    */
  def keep(calls: List[Call], steps: List[Origins.Step], op: CmpOp): Boolean = Cycle(calls).keep(steps, op)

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

    /** What call `e` passes for `p`. */
    private def next(p: Place, e: Edge): Option[Found] =
      argument(p, e).flatMap(x => s.contextOf(x).flatMap(at => places.at(x, at.local, p.steps)))

    /** `t` in `scope`, code of `c`, as an amount; a `let` is what it is bound to. */
    private def read(t: Tree, scope: Scope, c: Code): Option[Amount] = t match
      case Trees.IntLit(v, _)                                  => Some(Amount.Number(v))
      case Trees.Ascribed(a, _, _)                             => read(a, scope, c)
      case Trees.BinOp(op, a, b, _) if arithmetic.contains(op) =>
        read(a, scope, c).zip(read(b, scope, c)).map(Amount.Made(op, _, _))
      case m: Trees.MethodCall if Ranges.measured(s, m).isDefined =>
        part(m.receiver, Ranges.measured(s, m), scope, c).orElse(fixed(t, scope))
      case _ =>
        part(t, None, scope, c).orElse(fixed(t, scope))
          .orElse(s.letOf(t, scope).flatMap((init, at) => read(init, at, c)))

    private def part(t: Tree, size: Option[String], scope: Scope, c: Code): Option[Amount] =
      places.of(t, scope).filter(position(_, c.node).isDefined).map(Amount.Part(_, size))

    /** `t`, if every call on the cycle finds the same value for it: it names only what is bound outside. */
    private def fixed(t: Tree, scope: Scope): Option[Amount] =
      Option.when(Trees.subtrees(t).forall {
        case Trees.Ident(n, _)   => scope.get(n).forall(outside)
        case _: Trees.LambdaExpr => false
        case _                   => true
      })(Amount.Fixed(t, scope))

    /** The comparisons known at call `e`, each with its scope. */
    private def comparisons(e: Edge): List[(Trees.BinOp, Scope)] =
      for
        at <- e.args.flatMap(s.contextOf).take(1)
        (condition, scope) <- at.facts
        case t: Trees.BinOp <- Trees.subtrees(condition) if Conditions.comparison.contains(t.op)
      yield t -> scope

    /** Those of them whose sides are amounts, for a call of `c`. */
    def compared(c: Code, e: Edge): List[(Trees.BinOperator, Amount, Amount)] =
      comparisons(e).flatMap((t, scope) => read(t.lhs, scope, c).zip(read(t.rhs, scope, c)).map((t.op, _, _)))

    /** Whether a comparison known at a call names the value that it passes for the part `m`. */
    private def tested(m: Map[Node, Amount])(call: Call): Boolean = m(call._2.to) match
      case Amount.Part(p, None) =>
        next(p, call._2).flatMap {
          case Found.At(q)          => Some(q)
          case Found.Code(t, scope) => places.of(t, scope)
          case Found.Other          => None
        }.exists(q => comparisons(call._2).exists((t, in) => List(t.lhs, t.rhs).exists(places.of(_, in).contains(q))))
      case _ => false

    /** The measures to try: each parameter by its parts, each value in it by its weight, each integer in it, and the
      * distance between the sides of each comparison known at a call, in either order; of the other functions of the
      * cycle, what they pass for it.
      */
    def measures: Iterator[Measure] =
      lines.iterator.map(inParts) ++ values.iterator.flatMap(m => weights.map(byWeight(m, _))) ++
        amounts.iterator.map(byAmount) ++ amounts.iterator.filter(m => calls.exists(tested(m)))
          .flatMap(m => List(byTest(m, CmpOp.Lt, CmpOp.Le), byTest(m, CmpOp.Gt, CmpOp.Ge)))

    /** Each of `calls` as [[Ranking.keep]] asks. What is known of the seed of an `unfold` is not used: it comes from these
      * answers, and one that rests on another could be there in every other round only.
      */
    def keep(steps: List[Origins.Step], op: CmpOp): Boolean = calls.forall { (c, e) =>
      params(c.node).headOption.flatten.exists(id =>
        holds(Map(c.node -> Amount.Part(Place(Left(id), steps), None)), c -> e, _.copy(seedBounds = Map.empty))(
          (now, next) =>
            Formula.Cmp(op, next, now)
        )
      )
    }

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
        codes.find(_.node == n).exists(c => Ranges.integer(s, t, types(c)))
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
        next(p, e).flatMap {
          case Found.At(q) => Option.when(position(q, c.node).isDefined)(Amount.Part(q, size))
          case Found.Code(t, scope) if size.isDefined => part(t, size, scope, c)
          case Found.Code(t, scope)                   => read(t, scope, c).orElse(named(t, scope, c).nextOption())
          case Found.Other                            => None
        }
      case Amount.Made(op, l, r) => passed(l, c, e).zip(passed(r, c, e)).map(Amount.Made(op, _, _))
      case other                 => Some(other)

    /** The parameters of `c` named in `t`, in `scope`, or in what a `let` named there is bound to. */
    private def named(t: Tree, scope: Scope, c: Code): Iterator[Amount] =
      Trees.subtrees(t).iterator.collect { case n: Trees.Ident => n }.flatMap(n =>
        part(n, None, scope, c).iterator ++
          s.letOf(n, scope).iterator.flatMap((init, at) => named(init, at, c))
      )

    /** By the parameter `at` of each function: a call passes a strict sub-value, or it whole. */
    private def inParts(at: Map[Node, Int])(call: Call): Option[Boolean] =
      val (c, e) = call
      def passes(from: Map[Int, Int]) = from.get(at(e.to)).contains(at(c.node))
      if passes(e.descent) then Some(true) else Option.when(passes(e.same))(false)

    /** By what the value `m` of each function weighs. */
    private def byWeight(m: Map[Node, Place], weights: Weights)(call: Call): Option[Boolean] =
      val (c, e) = call
      for
        x <- argument(m(e.to), e)
        at <- s.contextOf(x)
        next <- weights.at(x, at.local, m(e.to).steps)
        less <- weights.falls(next, Weight.of(m(c.node)), at.local)
      yield less

    private def byAmount(m: Map[Node, Amount])(call: Call): Option[Boolean] =
      val falls = holds(m, call)((now, next) =>
        Formula.And(Formula.Cmp(CmpOp.Ge, now, RangeGoal.zeroC), Formula.Cmp(CmpOp.Lt, next, now))
      )
      if falls then Some(true) else Option.when(holds(m, call)((now, next) => Formula.Cmp(CmpOp.Le, next, now)))(false)

    /** By what the integer `m` of each function is `strictly` from it on, or `weakly`: it has finitely many values. Only
      * a call that tests the value it passes counts as one that ends so. Another, `f(n + 1)`, ends by an abort.
      */
    private def byTest(m: Map[Node, Amount], strictly: CmpOp, weakly: CmpOp)(call: Call): Option[Boolean] =
      def passes(op: CmpOp) = holds(m, call)((now, next) => Formula.Cmp(op, next, now))
      if tested(m)(call) && passes(strictly) then Some(true) else Option.when(passes(weakly))(false)

    /** The state for a call in the prelude's code: no budget of a package decides its goals and no lock records them, but
      * the compiler brings their results ([[Stdlib.goals]]). The prelude's own state decides them with its other goals.
      */
    private lazy val ofPrelude: TyperState =
      if s.inPrelude then s else s.copy(goals = RangeGoals(recorded = Stdlib.goals), inPrelude = true)

    /** Whether the prover shows `goal` of the measure `m` at a call and in it. None of it is known where the call does
      * not pass its arguments, as where the function is a value, and none taken from members that a program's type may
      * write otherwise.
      */
    private def holds(m: Map[Node, Amount], call: Call, known: Context => Context = identity)(
        goal: (Term, Term) => Formula
    ): Boolean =
      val (c, e) = call
      val shown =
        for
          x <- e.args.headOption
          at <- s.contextOf(x)
          range = RangeGoal(
            if c.prelude then ofPrelude else s,
            known(at),
            e.span,
            callee = true,
            arrays = true,
            types = types(c)
          )
          now <- term(m(c.node), range)((p, size) => valueAt(p, size, range))
          next <- term(m(e.to), range)((p, size) =>
            next(p, e).flatMap {
              case Found.At(q)          => valueAt(q, size, range)
              case Found.Code(t, scope) => size.fold(range.term(t, scope))(range.sizeIn(t, _, scope))

              /** The function called finds no value there, so it makes no call that this measure is read at. */
              case Found.Other => Option.when(size.isEmpty)(Term.Const(-1))
            }
          )
        yield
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
          val types = p.steps.scanLeft(s.symbols(id).info)(places.typed)
          range.valued(range.partOf(range.name(id), p.steps.zip(types)), types.last, size)
      }

    /** `a` as Fixed text. */
    def shown(a: Amount): String = a match
      case Amount.Number(v)     => v.toString
      case Amount.Fixed(t, _)   => text(t)
      case Amount.Part(p, size) =>
        val fields = p.steps.map(step => Origins.spelled(s, step).dropWhile(_ != '.')).mkString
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

  /** One value of each function, in an order in which nothing falls for ever: whether a call passes less than its
    * function has, or no more; none where it may pass more.
    */
  private type Measure = Call => Option[Boolean]

  /** Whether `x` has a bounded integer type where the type parameters stand for `types`. */
  def integer(s: TyperState, x: Tree, types: Map[SymbolId, Type]): Boolean =
    s.typeOf(x).exists(Ranges.integer(s, _, types))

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

  private val arithmetic: Map[Trees.BinOperator, (Term, Term) => Term] =
    import Trees.BinOperator.*
    Conditions.arithmetic.view.filterKeys(Set(Add, Sub, Mul)).toMap
