package fixed.typer

import fixed.ast.*
import fixed.core.*
import fixed.prover.{CmpOp, Formula, Term}
import fixed.source.Span

import Lists.traverse
import Origins.{Found, Place, Scope}
import Ranking.{Amount, Call, Measure, arithmetic}
import Totality.{Code, Edge, Node}
import Weights.Weight

/** Rule 7.4.h, point 1: whether the calls of a cycle end by measures. A measure gives each function of the cycle a
  * part of a parameter, or an [[Amount]], an integer made of the parameters. Where it rises at no call, the calls at
  * which it falls (to a part of the value, to a value that weighs less, or to a smaller integer) can not be made for ever,
  * so they are left out, and the cycles of the others are read in the same way with other measures. Any amount is a sound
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

    /** The position of the parameter of `n` that `p` is a part of. */
    private def position(p: Place, n: Node): Option[Int] =
      p.root.left.toOption.map(id => params(n).indexOf(Some(id))).filter(_ >= 0)

    /** What call `e` passes for the parameter that `p` is a part of; none where the code does not say it. */
    private def argument(p: Place, e: Edge): Option[Tree] =
      position(p, e.to).filter(_ => !e.derived && params(e.to).sizeIs == e.args.size).map(e.args)

    /** What call `e` passes for `p`. */
    private def next(p: Place, e: Edge): Option[Found] =
      argument(p, e).flatMap(x => s.contextOf(x).flatMap(at => places.at(x, at.local, p.steps)))

    /** `t` in `scope`, code of `c`, as an amount: a `let` is what it is bound to, and what no parameter gives is 0. */
    private def read(t: Tree, scope: Scope, c: Code): Amount = t match
      case Trees.IntLit(v, _)                                  => Amount.Number(v)
      case Trees.Ascribed(a, _, _)                             => read(a, scope, c)
      case Trees.BinOp(op, a, b, _) if arithmetic.contains(op) => Amount.Made(op, read(a, scope, c), read(b, scope, c))
      case _                                                   =>
        val size = t match
          case m: Trees.MethodCall => Ranges.measured(s, m).map(m.receiver -> _)
          case _                   => None
        size.fold(part(t, None, scope, c))((of, m) => part(of, Some(m), scope, c))
          .orElse(s.letOf(t, scope).map((init, at) => read(init, at, c))).getOrElse(Amount.Number(0))

    private def part(t: Tree, size: Option[String], scope: Scope, c: Code): Option[Amount] =
      places.of(t, scope).filter(position(_, c.node).isDefined).map(Amount.Part(_, size))

    /** The sides of each comparison known at call `e` of `c`, and what is between them. */
    private def sides(c: Code, e: Edge): List[Amount] =
      for
        at <- e.args.flatMap(s.contextOf).take(1)
        (condition, scope) <- at.facts
        case t: Trees.BinOp <- Trees.subtrees(condition) if Conditions.comparison.contains(t.op)
        (l, r) = (read(t.lhs, scope, c), read(t.rhs, scope, c))
        side <- List(l, r) ++
          Option.when(List(l, r).forall(placesOf(_).nonEmpty))(Amount.Made(Trees.BinOperator.Sub, l, r))
      yield side

    /** The measures to try: each parameter by its parts, each value in it by its weight, and downwards and upwards each
      * integer in it, each side of a comparison known at a call and what is between the two; of the other functions of
      * the cycle, what they pass for it.
      */
    def measures: Iterator[Measure] =
      lines.iterator.map(inParts) ++ values.iterator.flatMap(m => weights.map(byWeight(m, _))) ++
        amounts.iterator.flatMap(m => List(byAmount(m, CmpOp.Lt, CmpOp.Le), byAmount(m, CmpOp.Gt, CmpOp.Ge)))

    /** Each of `calls` as [[Ranking.keep]] asks. */
    def keep(steps: List[Origins.Step], op: CmpOp): Boolean = calls.forall { (c, e) =>
      params(c.node).headOption.flatten.exists(id =>
        holds(Map(c.node -> Amount.Part(Place(Left(id), steps), None)), c -> e)((now, next) =>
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
      val counters = components.filter((n, _, t) =>
        codes.find(_.node == n).exists(c => Ranges.integer(s, t, types(c)))
      ).map((n, p, _) => n -> Amount.Part(p, None))
      (counters ++ calls.flatMap((c, e) => sides(c, e).map(c.node -> _))).filter((_, a) =>
        placesOf(a).nonEmpty
      ).distinct
        .flatMap((n, a) => spread(Map(n -> a))(passed)).distinct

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
          case Found.Code(t, scope)                   =>
            Some(read(t, scope, c)).filter(placesOf(_).nonEmpty).orElse(named(t, scope, c).nextOption())
          case Found.Other => None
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

    /** By how far the integer `m` of each function falls, or rises: a call passes one that is `strictly` it, or `weakly`.
      * It has finitely many values, since what it is made of does, so it can not go on for ever: an operation that would
      * leave its type, as in `f(n + 1)` at the largest value, aborts.
      */
    private def byAmount(m: Map[Node, Amount], strictly: CmpOp, weakly: CmpOp)(call: Call): Option[Boolean] =
      def passes(op: CmpOp) = holds(m, call)((now, next) => Formula.Cmp(op, next, now))
      if passes(strictly) then Some(true) else Option.when(passes(weakly))(false)

    /** The state for a call in the prelude's code: no budget of a package decides its goals and no lock records them, but
      * the compiler brings their results ([[Stdlib.goals]]). The prelude's own state decides them with its other goals.
      */
    private lazy val ofPrelude: TyperState =
      if s.inPrelude then s else s.copy(goals = RangeGoals(recorded = Stdlib.goals), inPrelude = true)

    /** Whether the prover shows `goal` of the measure `m` at a call and in it. None of it is known where the call does
      * not pass its arguments, as where the function is a value, and none taken from members that a program's type may
      * write otherwise. A function that finds no value at a place of its measure, since it gets another variant, makes no
      * call that the measure is read at.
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
          to = m(e.to)
          passed = term(to, range)((p, size) =>
            next(p, e).flatMap {
              case Found.At(q)          => valueAt(q, size, range)
              case Found.Code(t, scope) => size.fold(range.term(t, scope))(range.sizeIn(t, _, scope))
              case Found.Other          => None
            }
          )
        yield placesOf(to).exists(next(_, e).contains(Found.Other)) || passed.exists { next =>
          range.assumeFacts()
          range.proves(goal(now, next), "T027") && range.onCalls.isEmpty
        }
      shown.contains(true)

    /** The places that `a` reads. */
    private def placesOf(a: Amount): List[Place] = a match
      case Amount.Part(p, _)    => List(p)
      case Amount.Made(_, l, r) => placesOf(l) ++ placesOf(r)
      case _                    => Nil

    /** The amount `a`, `part` its parts of the parameters. */
    private def term(a: Amount, range: RangeGoal)(part: (Place, Option[String]) => Option[Term]): Option[Term] = a match
      case Amount.Number(v)      => Some(Term.Const(v))
      case Amount.Part(p, size)  => part(p, size)
      case Amount.Made(op, l, r) => term(l, range)(part).zip(term(r, range)(part)).map(arithmetic(op)(_, _))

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

object Ranking:
  /** A call and the function that makes it. */
  type Call = (Code, Edge)

  /** One value of each function, in an order in which nothing falls for ever: whether a call passes less than its
    * function has, or no more; none where it may pass more.
    */
  private type Measure = Call => Option[Boolean]

  /** Whether `x` has a bounded integer type where the type parameters stand for `types`. */
  def integer(s: TyperState, x: Tree, types: Map[SymbolId, Type]): Boolean =
    s.typeOf(x).exists(Ranges.integer(s, _, types))

  /** An integer that a function's parameters give: a part of one, or its size or side `size`. */
  private enum Amount:
    case Number(v: BigInt)
    case Part(p: Place, size: Option[String])
    case Made(op: Trees.BinOperator, l: Amount, r: Amount)

  private val arithmetic: Map[Trees.BinOperator, (Term, Term) => Term] =
    import Trees.BinOperator.*
    Conditions.arithmetic.view.filterKeys(Set(Add, Sub, Mul)).toMap
