package fixed.backend

import scala.collection.mutable

import fixed.backend.Atom.Var
import fixed.backend.Core.Last
import fixed.backend.Expr.{Drop, Dup, Let, Ret}

/** The loops that a fused stream becomes ([[CodataFusion]]), in the form in which lanes find them ([[Reductions]]). Each
  * step leaves the program with the same results, in whatever build:
  *
  *   1. two parameters that every call gives one value are one: the bound of a `range` is captured by the stream and by its
  *      step ([[Shared]]);
  *   1. a loop that always goes on with one other function gives that function's argument back instead, and its callers go on.
  *      So the loops of a `flatMap`, which call each other in turn, are one inside the other, and those of an `append` one
  *      after the other ([[Nests]]);
  *   1. a loop that ends where the first of several counters does, or where one has come down to zero, counts its rounds
  *      instead: `take`, `zipWith` ([[Rounds]]).
  */
private[backend] object StreamLoops:

  /** `fns` with the loops among them for which `may` holds rewritten. `named` is told of each function that is made, and of
    * each variable, with the one it stands for.
    */
  def apply(
      fns: List[Fn],
      may: String => Boolean,
      named: (String, String) => Unit,
      typed: (Var, Var) => Unit
  ): List[Fn] =
    val indirect = Results.unseen(fns)
    val free = (f: String) => may(f) && !indirect(f)

    /** Without those that nothing calls any more, which would count as calls with values of their own. */
    def called(fs: List[Fn]): List[Fn] =
      val run = Core.reach(fs.map(_.name).filterNot(free).toSet, fs.map(f => f.name -> f).toMap)
      fs.filter(f => run(f.name))
    if !fns.exists(f => free(f.name)) then fns
    else
      val nested = Nests(Shared(called(fns), free), free, typed, named).run()
      Shared(called(nested), free).zipWithIndex.flatMap((f, i) =>
        if free(f.name) then Rounds(f, s"rounds$$in$i", named) else List(f)
      )

  private val loop = ".loop"

  /** The functions that `f` leaves the value so far to: those it goes on with, and the loops taken out of it. */
  def follow(f: Fn): List[String] =
    goes(f.body).flatten ++ Regions.direct(f.body).filter(_.endsWith(loop))

  private def over(e: Expr)(to: Atom => Atom): Expr = e match
    case Let(x, r, b) => Let(x, r.mapAtoms(to).mapBranches(over(_)(to)), over(b)(to))
    case Ret(a)       => Ret(to(a))
    case Dup(x, b)    => Dup(x, over(b)(to))
    case Drop(x, b)   => Drop(x, over(b)(to))

  private def variable(name: String, t: CType): Var = Var(name, t)

  private def put(sub: Map[Atom, Atom])(a: Atom): Atom = a match
    case t: Atom.DynTable => t.copy(captures = t.captures.map(put(sub)))
    case _                => sub.getOrElse(a, a)

  /** The ways a loop ends a round. */
  private enum End:
    case Goes(fn: String, args: List[Atom])
    case Gives(a: Atom)
    case Stops

  /** How each path of `e` ends. */
  private def ends(e: Expr): List[End] = e match
    case Let(_, _: Rhs.Panic, _)                 => List(End.Stops)
    case Last(_, Rhs.Call(g, as, false))         => List(End.Goes(g, as))
    case Last(_, r) if Core.branches(r).nonEmpty => Core.branches(r).flatMap(ends)
    case Let(_, _, b)                            => ends(b)
    case Ret(a)                                  => List(End.Gives(a))
    case Dup(_, b)                               => ends(b)
    case Drop(_, b)                              => ends(b)

  /** The ways `e` ends: the function it calls last, or none. */
  def goes(e: Expr): List[Option[String]] = ends(e).map {
    case End.Goes(g, _) => Some(g)
    case _              => None
  }

  /** What `f` calls itself with, if it is a loop: that is the last thing it does wherever it does it. */
  private def again(f: Fn): Option[List[List[Atom]]] =
    val last = ends(f.body).collect { case End.Goes(f.name, as) => as }
    Option.when(last.nonEmpty && Regions.direct(f.body).count(_ == f.name) == last.size)(last)

  private object Shared:
    def apply(fns: List[Fn], free: String => Boolean): List[Fn] =
      val mine = fns.filter(f => free(f.name)).map(f => f.name -> f).toMap
      val calls =
        for
          f <- fns
          (_, g, as) <- Regions.calls(f.body) if mine.contains(g)
        yield (f.name, g, as)

      /** For each parameter, the first that has its value; fewer share one from round to round. */
      type Firsts = Map[String, List[Int]]
      def refined(now: Firsts): Firsts =
        val at = mine.map((n, f) => n -> f.params.zipWithIndex.map((p, i) => (p: Atom) -> f.params(now(n)(i))).toMap)
        calls.groupMap(_._2)((f, _, as) => as.map(put(at.getOrElse(f, Map.empty)))).foldLeft(now) {
          case (all, (g, passed)) =>
            val keys = all(g).indices.map(i => (all(g)(i), passed.map(_(i))))
            all.updated(g, keys.map(keys.indexOf).toList)
        }
      val firsts = Core.fix(mine.map((n, f) =>
        n ->
          (if calls.exists(_._2 == n) then f.params.map(p => f.params.indexWhere(_.ctype == p.ctype))
           else f.params.indices.toList)
      ))(refined)
      def kept(g: String) = firsts(g).distinct
      fns.map { f =>
        val body = Core.mapLets(f.body) {
          case (_, Rhs.Call(g, as, false)) if mine.contains(g) => Rhs.Call(g, kept(g).map(as), false)
          case (_, r)                                          => r
        }
        if !mine.contains(f.name) then f.copy(body = body)
        else
          val sub = f.params.zip(firsts(f.name).map(f.params)).toMap[Atom, Atom]
          f.copy(params = kept(f.name).map(f.params), body = over(body)(put(sub)))
      }

  final private class Nests(
      fns: List[Fn],
      free: String => Boolean,
      typed: (Var, Var) => Unit,
      named: (String, String) => Unit
  ):
    private val ids = Iterator.from(1)
    private val now = mutable.LinkedHashMap.from(fns.map(f => f.name -> f))

    /** What `fn` is without `loop`, which gives `value` back: `after`, which goes on with that. */
    final private case class Split(fn: Fn, loop: Fn, value: Var, after: Expr):
      def whole: Fn = fn.copy(body = Let(value, Rhs.Call(loop.name, fn.params, false), after))

      /** The call `x` of `fn` with `as`, where all that `fn` does after the loop is a call. */
      def call(x: Var, as: List[Atom], rest: Expr): Option[Expr] = after match
        case Last(_, Rhs.Call(g, next, false)) =>
          val v = fresh(value, value)
          val sub = put(fn.params.zip(as).toMap[Atom, Atom] + (value -> v))
          Some(Let(v, Rhs.Call(loop.name, as, false), Let(x, Rhs.Call(g, next.map(sub), false), rest)))
        case _ => None

    /** A variable named after `x` for a value like `of`. */
    private def fresh(x: Var, of: Var): Var =
      val y = variable(s"${x.name}$$end${ids.next()}", of.ctype)
      typed(of, y)
      y

    def run(): List[Fn] =
      @annotation.tailrec
      def go(done: Set[String]): Unit =
        now.values.iterator.filter(f => free(f.name) && !done(f.name)).flatMap(f => onward(f).orElse(exit(f)))
          .nextOption() match
          case None    => ()
          case Some(s) =>
            val f = s.fn.name
            named(f, s.loop.name)
            now(s.loop.name) = s.loop
            now(f) = s.whole
            now.valuesIterator.filter(g => g.name != f && Regions.direct(g.body).contains(f)).toList.foreach(g =>
              now(g.name) = g.copy(body = Core.rebuilt(g.body) {
                case (y, r @ Rhs.Call(`f`, as, false), b) => s.call(y, as, b).getOrElse(Let(y, r, b))
                case (y, r, b)                            => Let(y, r, b)
              })
            )
            go(done + f)
      go(Set.empty)
      now.values.toList

    private def leads(from: String, to: String): Boolean =
      Core.closure(Set(from), g => now.get(g).toList.flatMap(h => Regions.direct(h.body)))(to)

    /** What `f`, a loop that goes on with one function, or code that leads back to itself through that, calls it with: the
      * same each time, but for one argument, which the loop gives back.
      */
    private def onward(f: Fn): Option[Split] =
      val rounds = again(f)
      val out = ends(f.body).filter { case End.Goes(f.name, _) | End.Stops => false; case _ => true }
      for
        calls <- out.foldRight(Option(List.empty[End.Goes])) {
          case (g: End.Goes, Some(all)) => Some(g :: all)
          case _                        => None
        }
        case List(next) <- Some(calls.map(_.fn).distinct)
        g <- now.get(next)
        if rounds.isDefined || !Regions.direct(f.body).contains(f.name) && g.name != f.name && leads(next, f.name)
        same = standing(f, rounds.getOrElse(Nil))
        as = calls.head.args
        case List(at) <- Some(as.indices.toList.filterNot(i => same(as(i)) && calls.forall(_.args(i) == as(i))))
      yield
        val value = fresh(g.params(at), g.params(at))
        val x = variable("rest$end", f.ret)
        val loop = giving(f, value) { case Last(_, Rhs.Call(`next`, as, false)) => as(at) }
        Split(f, loop, value, Let(x, Rhs.Call(next, as.updated(at, value), false), Ret(x)))

    /** What `f`, a loop that ends in one place, does there, where it needs for that one value that the rounds make. */
    private def exit(f: Fn): Option[Split] =
      def outs(e: Expr): List[Expr] = e match
        case _ if !Regions.direct(e).contains(f.name) => List(e)
        case Last(_, r)                               => Core.branches(r).flatMap(outs)
        case Let(_, _, b)                             => outs(b)
        case _                                        => Nil
      for
        rounds <- again(f)
        case List(out) <- Some(outs(f.body).filter(ends(_).exists(_ != End.Stops)))
        if out match { case Ret(_) => false; case _ => true }
        case List(v) <- Some(out.freeVars.toList.filterNot(standing(f, rounds)))
      yield
        val value = fresh(v, v)
        Split(f, giving(f, v) { case `out` => v }, value, over(out)(put(Map(v -> value))))

    /** What is the same in every round of `f`, which goes on with one of `rounds`. */
    private def standing(f: Fn, rounds: List[List[Atom]]): Atom => Boolean =
      val same = f.params.zipWithIndex.collect { case (p, i) if rounds.forall(_(i) == p) => p }.toSet
      (a: Atom) => Core.vars(a).forall(same)

    /** Loop `f` as one that gives a value like `of` back: where it ends, what `out` says. */
    private def giving(f: Fn, of: Var)(out: PartialFunction[Expr, Atom]): Fn =
      val name = f.name + loop
      def go(e: Expr): Expr = e match
        case Last(x, Rhs.Call(f.name, as, false))    => result(x, Rhs.Call(name, as, false))
        case Let(x, r: Rhs.Panic, _)                 => Let(x, r, Ret(Atom.UnitC))
        case out(a)                                  => Ret(a)
        case Last(x, r) if Core.branches(r).nonEmpty => result(x, r.mapBranches(go))
        case Let(x, r, b)                            => Let(x, r, go(b))
        case Dup(x, b)                               => Dup(x, go(b))
        case Drop(x, b)                              => Drop(x, go(b))
        case Ret(_)                                  => e
      def result(x: Var, r: Rhs): Expr =
        val y = fresh(x, of)
        Let(y, r, Ret(y))
      Fn(name, f.params, of.ctype, go(f.body))

  private object Rounds:

    /** What `f` does between its tests, those in turn as the rounds each leaves, and the rest of a round. */
    final private case class Head(before: List[(Var, Rhs)], tests: List[(PrimOp, Atom, Atom)], end: Atom, step: Expr)

    /** `f`, or what it is as such a loop: `call` is the name of the variable for what the loop gives. */
    def apply(f: Fn, call: String, named: (String, String) => Unit): List[Fn] =
      counting(f).fold(List(f)) { (by, acc, head) =>
        val run = s"${f.name}.rounds"
        named(f.name, run)
        named(f.name, call)
        val t = head.tests.head._2.tpe
        val (k, n) = (variable("round", t), variable("rounds", t))
        val starts = by.map((p, _) => p -> variable(s"${p.name}$$from", p.ctype)).toMap
        val next = variable("round$next", t)
        def turn(from: Atom, until: Atom, as: List[Atom]) =
          Rhs.Call(run, from :: until :: as, false)
        val step = Core.mapLets(head.step) {
          case (_, Rhs.Call(f.name, as, false)) =>
            turn(next, n, f.params.zip(as).map((p, a) => if p == acc then a else starts.getOrElse(p, p)))
          case (_, r) => r
        }
        val now = by.flatMap { (p, c) =>
          val off = variable(s"${p.name}$$off", t)
          if c.abs == 1 then
            List(p -> Rhs.Prim(if c == 1 then PrimOp.Add else PrimOp.Sub, List(starts(p), k)))
          else
            List(
              off -> Rhs.Prim(PrimOp.Mul, List(k, Atom.IntC(c, t))),
              p -> Rhs.Prim(PrimOp.Add, List(starts(p), off))
            )
        }
        val more = (next -> Rhs.Prim(PrimOp.Exact(PrimOp.Add), List(k, Atom.IntC(1, t)))) :: now ++ head.before
        val (ended, out) = (variable("round$ended", CType.Bool), variable("round$out", f.ret))
        val round = more.foldRight(step) { case ((x, r), e) => Let(x, r, e) }
        val loop = Let(
          ended,
          Rhs.Prim(PrimOp.Ge, List(k, n)),
          Let(out, Rhs.If(ended, Ret(acc), round), Ret(out))
        )
        val params = k :: n :: f.params.map(p => starts.getOrElse(p, p))
        List(
          f.copy(body = entry(f, call, head.tests, t)(least => turn(Atom.IntC(0, t), least, f.params))),
          Fn(run, params, f.ret, loop)
        )
      }

    /** `go` of the least of the rounds that `tests` leave. */
    private def entry(f: Fn, out: String, tests: List[(PrimOp, Atom, Atom)], t: CType)(go: Atom => Rhs): Expr =
      val x = variable(out, f.ret)
      def least(all: List[((PrimOp, Atom, Atom), Int)], so: Option[Atom]): Expr = all match
        case Nil                         => Let(x, go(so.getOrElse(Atom.IntC(0, t))), Ret(x))
        case ((op, to, from), i) :: more =>
          val (has, left, rounds) =
            (variable(s"has$$$i", CType.Bool), variable(s"left$$$i", t), variable(s"rounds$$$i", t))
          val apart = Rhs.Prim(PrimOp.Sub, List(to, from))
          def smaller(b: Expr) = so.fold(Let(rounds, Rhs.Move(left), b)) { a =>
            val less = variable(s"less$$$i", CType.Bool)
            Let(less, Rhs.Prim(PrimOp.Lt, List(a, left)), Let(rounds, Rhs.If(less, Ret(a), Ret(left)), b))
          }
          val rest = smaller(least(more, Some(rounds)))
          if op == PrimOp.Eq then Let(left, apart, rest)
          else
            val some = variable(s"some$$$i", t)
            Let(
              has,
              Rhs.Prim(PrimOp.Lt, List(from, to)),
              Let(left, Rhs.If(has, Let(some, apart, Ret(some)), Ret(Atom.IntC(0, t))), rest)
            )
      least(tests.zipWithIndex, None)

    /** The parameters of `f` that go up or down by a constant in each round, by how much, the one other that changes, and
      * how a round begins, if `f` ends by such counters alone and not as a loop that counts to a bound does already.
      */
    private def counting(f: Fn): Option[(List[(Var, BigInt)], Var, Head)] =
      for
        rounds <- again(f)
        defs = Core.lets(f.body).toMap[Atom, Rhs]
        changing = f.params.zipWithIndex.filter((p, i) => rounds.exists(_(i) != p))
        by = changing.flatMap((p, i) => stride(p, rounds.map(_(i)), defs).map(p -> _))
        acc <- changing.map(_._1).filterNot(by.map(_._1).contains) match
          case List(acc) => Some(acc)
          case _         => None
        head <- begins(f.body, by.toMap, f.params.toSet -- changing.map(_._1), acc)
        if by.sizeIs > 1 || LoopHints.bounds(f).isEmpty || head.tests.exists(_._1 == PrimOp.Eq)
        if by.map(_._1.ctype).distinct.sizeIs == 1
      yield (by, acc, head)

    private def stride(p: Var, next: List[Atom], defs: Map[Atom, Rhs]): Option[BigInt] = p.ctype match
      case CType.Int(_, false) =>
        next.map(defs.get).distinct match
          case List(Some(Rhs.Prim(PrimOp.Add | PrimOp.Exact(PrimOp.Add), List(`p`, Atom.IntC(c, _))))) => Some(c)
          case List(Some(Rhs.Prim(PrimOp.Sub | PrimOp.Exact(PrimOp.Sub), List(`p`, Atom.IntC(c, _))))) => Some(-c)
          case _                                                                                       => None
      case _ => None

    /** The comparison with its sides the other way round, and the one that holds where it does not. */
    private val turned = Map(PrimOp.Ge -> PrimOp.Le, PrimOp.Le -> PrimOp.Ge, PrimOp.Eq -> PrimOp.Eq)
    private val against = Map(
      PrimOp.Lt -> PrimOp.Ge,
      PrimOp.Gt -> PrimOp.Le,
      PrimOp.Ne -> PrimOp.Eq
    )

    /** The rounds until `i op n`, where each adds `c` to `i`. */
    private def ended(op: PrimOp, i: Var, c: BigInt, n: Atom): Option[(PrimOp, Atom, Atom)] =
      val zero = n match
        case Atom.IntC(z, _) => z == 0
        case _               => false
      if c == 1 && (op == PrimOp.Ge || op == PrimOp.Eq) then Some((op, n, i))
      else Option.when(c == -1 && (op == PrimOp.Eq || op == PrimOp.Le && zero))((PrimOp.Eq, i, n))

    private def begins(e: Expr, by: Map[Var, BigInt], same: Set[Var], acc: Var): Option[Head] =
      def fixed(a: Atom) = a match
        case v: Var => same(v)
        case _      => true

      /** The rounds until `l op r`, as the two numbers they lie between. */
      def until(op: PrimOp, l: Atom, r: Atom): Option[(PrimOp, Atom, Atom)] = (l, r) match
        case (i: Var, n) if fixed(n) => by.get(i).flatMap(ended(op, i, _, n))
        case (n, i: Var) if fixed(n) => turned.get(op).flatMap(o => by.get(i).flatMap(ended(o, i, _, n)))
        case _                       => None
      def go(e: Expr, before: List[(Var, Rhs)]): (List[(Var, Rhs)], List[(PrimOp, Atom, Atom)], Expr) =
        @annotation.tailrec
        def plain(e: Expr, all: List[(Var, Rhs)]): Option[(List[(Var, Rhs)], Atom, Expr, Expr)] = e match
          case Last(_, Rhs.If(c, yes, no))                       => Some((all, c, yes, no))
          case Let(x, r @ Rhs.Prim(op, _), b) if Choice.quiet(r) => plain(b, all :+ (x -> r))
          case _                                                 => None
        val found =
          for
            (all, c, yes, no) <- plain(e, before)
            (op, l, r) <- all.collectFirst { case (`c`, Rhs.Prim(op, List(l, r))) => (op, l, r) }
            (test, step) <-
              if yes == Ret(acc) then until(op, l, r).map(_ -> no)
              else if no == Ret(acc) then against.get(op).flatMap(until(_, l, r)).map(_ -> yes)
              else None
          yield (all.filterNot(_._1 == c), test, step)
        found.fold((before, Nil, e)) { (all, test, step) =>
          val (lets, tests, rest) = go(step, all)
          (lets, test :: tests, rest)
        }
      val (before, tests, step) = go(e, Nil)
      Option.when(tests.nonEmpty)(Head(before, tests, acc, step))
