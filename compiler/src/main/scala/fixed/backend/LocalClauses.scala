package fixed.backend

import scala.util.boundary
import scala.util.boundary.{Label, break}

import fixed.backend.Atom.Var
import fixed.backend.Expr.{Let, Ret}
import fixed.backend.YieldRests.plain

/** A `handle` whose clauses resume, built with no saved continuation (`spec/compilation_model.md` Rule CM5.5,
  * `formal/Fixed/LocalClause.lean`). Each function between the operation and the handler gets a copy that returns the
  * answer of the `handle`, not the value of its subject:
  *   - where the function returned a value, the copy runs the return clause on it, and where it failed with an effect that
  *     the `handle` catches, that clause;
  *   - at an operation it runs the clause, and what follows the operation is a function of the value resumed with. Each
  *     `resume` is a call of it.
  *
  * For this what follows a call of such a copy must be nothing: [[YieldRests]] has put the code after a call at the
  * returns of the callee. A `handle` with any other form is left to [[Yields]], as is one whose clauses give their
  * continuation away. The clauses run with the handlers of the `handle`, since the copies install none.
  *
  * @param yields     the functions that may yield
  * @param sites      each `handle` by its prompt
  * @param skip       functions left as they are
  * @param arithmetic the effects that a failed check of a number raises
  */
final private[backend] class LocalClauses(
    fns: List[Fn],
    yields: Set[String],
    sites: Map[String, YieldSite],
    skip: String => Boolean,
    tracked: String => Boolean,
    arithmetic: Set[BigInt],
    onFresh: (Var, Var) => Unit
) extends YieldRests.Moving(fns, tracked, onFresh, 'c'):
  import LocalClauses.*

  /** `fns`, less those that ran before and do no more. */
  def run(running: List[Fn] => Set[String]): List[Fn] =
    val done = fns.map(f => f -> handler(f).flatMap(h => boundary(Some(Direct(h).run()))))
    if done.forall(_._2.isEmpty) then fns
    else needed(done.flatMap((f, to) => to.getOrElse(List(f))), running)

  private def handler(f: Fn): Option[Handler] =
    if skip(f.name) then None else Site.unapply(f).filter(h => sites.contains(h.prompt.name))

  final private class Direct(h: Handler)(using Label[Option[List[Fn]]]):
    private val copies = collection.mutable.Map.empty[String, Copy]

    /** The copies and what follows each operation. */
    private val made = collection.mutable.ListBuffer.empty[Fn]
    private val called = collection.mutable.Set.empty[String]
    private val keys = collection.mutable.Set.empty[Atom]
    private val site = sites(h.prompt.name)

    /** The types of the values that the clauses resume with. */
    private val shots = collection.mutable.Set.empty[CType]

    private def refuse: Nothing = break(None)
    private val room = YieldRests.Room(YieldRests.maxAdded)

    /** `e`, which is to be put in a copy: refused before it is, where the copies get too large. */
    private def spend(e: Expr): Expr =
      spend(Core.lets(e).size)
      e
    private def spend(lets: Int): Unit = if !room.take(lets) then refuse

    /** Each clause with `resume` as a call of [[resumed]]. */
    private val clauses: Map[BigInt, Clause] = h.clauses.map { (op, c) =>
      val inlined = onto(c.before) { _ =>
        val f = byName.getOrElse(c.code, refuse)
        if Core.lets(f.body).size > YieldRests.maxLets then refuse
        renamed(f.body, f.params.map(_.name).zip(c.args).toMap)
      }
      val code = Core.mapLets(inlined) {
        case (_, Rhs.Call(r, k :: as, false)) if site.resumes.contains(Steps.origin(r)) && k == h.k =>
          val params = byName.get(r).fold(refuse)(_.params.tail)
          val same = params.zip(as).init.forall((p, a) => p == a || a == h.prompt || h.snapshot.contains(a))
          if !same then refuse
          shots += params.last.ctype
          Rhs.Call(resumed, List(as.last), true)
        case (_, r) => r
      }
      if !outside(code) then refuse
      op -> Clause(c.raw, code)
    }
    if !outside(h.returned) || !h.aborts.values.forall(outside) || !plain(h.driver.ret) then refuse

    /** What the clauses read of the function with the `handle`, and the parameters of the copies for it, which the
      * subject may have by the same names.
      */
    private val context: List[(Var, Var)] =
      val read = (h.returned.freeVars - h.value) ++ h.aborts.values.flatMap(_.freeVars) ++
        clauses.values.flatMap(c => c.code.freeVars - c.raw)
      if read.exists(v => v == h.k || v == h.prompt || h.known.contains(v.name) || h.snapshot.contains(v)) then refuse
      if !read.forall(kept) then refuse
      read.toList.sortBy(_.name).map(v => v -> fresh(v))
    private val inside = context.map((v, to) => v.name -> to).toMap

    def run(): List[Fn] =
      val out = fresh(h.out)
      val moves = context.map((v, to) => to -> Rhs.Move(v))
      val body = (h.before ++ moves).foldRight(Let(
        out,
        copied(h.subject, h.args, h.known, Set.empty),
        Ret(out)
      ): Expr) {
        case ((x, r), b) => Let(x, r, b)
      }
      val all = h.driver.copy(body = body) :: made.toList
      if all.map(f => Core.lets(f.body).size).sum > YieldRests.maxAdded then refuse
      if all.exists(f => !(f.body.freeVars -- f.params).isEmpty) then refuse
      val others = Core.reach(called.toSet, byName).toList.flatMap(byName.get)
      if !others.forall(quiet) || !(all ++ others).forall(finds) then refuse
      all.map(f => f.copy(body = read(f.body)))

    /** `e` without the moves that nothing reads, as of the payload of a failure whose clause leaves it. */
    private def read(e: Expr): Expr = without(e, collection.mutable.Set.empty) {
      case (_, _: Rhs.Move) => true
      case _                => false
    }

    private def kept(v: Var): Boolean = plain(v.ctype) && !tracked(v.name)

    /** The call of the copy of `g` for this handler. */
    private def copied(g: String, as: List[Atom], known: Known, now: Installed): Rhs =
      spend(1)
      val means = as.map(meaning(_, known))
      val copy = copies.getOrElse(
        g, {
          val f = byName.getOrElse(g, refuse)
          val (params, bound) = (f.params.zip(means).collect { case (p, None) => p }, Core.lets(f.body).map(_._1))
          if skip(g) || f.ret != h.value.ctype || !params.forall(kept) || bound.exists(v => tracked(v.name)) then refuse
          val copy = Copy(s"$g@answer:${next()}", means, now)
          copies(g) = copy
          val named = f.params.map(_.name).zip(means).collect { case (p, Some(m)) => p -> m }.toMap
          made += Fn(copy.name, params ++ context.map(_._2), h.driver.ret, last(f.body, named, now, f))
          copy
        }
      )
      if copy.means != means || copy.now != now then refuse
      Rhs.Call(copy.name, as.zip(means).collect { case (a, None) => a } ++ context.map(_._2), false)

    /** `e`, whose value `f` returns, with the answer of the `handle` for that value. */
    private def last(e: Expr, known: Known, now: Installed, f: Fn): Expr =
      def next(b: Expr, x: Var, m: Meaning) = last(b, known.updated(x.name, m), now, f)
      e match
        case Ret(a) if YieldRests.dead(a, f.ret) => e
        case Ret(a)                              => renamed(spend(h.returned), inside.updated(h.value.name, a))
        case Let(_, fail, _) if Aborts.fails(e)  =>
          (fail, caught(fail)) match
            case (_, Nil)                                                                       => e
            case (Runtime("fx_abort", Atom.IntC(k, _) :: _), List(c)) if c == k || c == code(c) =>
              renamed(spend(h.aborts(c)), inside)
            case _ => refuse
        case Let(x, rhs, Ret(r)) if r == x && Core.branches(rhs).nonEmpty =>
          spend(1)
          val out = fresh(h.out)
          Let(out, rhs.mapBranches(last(_, known, now, f)), Ret(out))
        case Let(x, Rhs.Call(g, as, false), b) if yields(g) =>
          operation(g, as, known) match
            case Some((op, arg)) =>
              called ++= Core.callees(arg)
              onto(spend(arg))(a => clause(clauses.getOrElse(op, refuse), a, x, last(b, known, now, f), f))
            case _ if b == Ret(x) =>
              val out = fresh(h.out)
              Let(out, copied(g, as, known, now), Ret(out))
            case _ => refuse
        case Let(x, Rhs.Move(a), b) if meaning(a, known).nonEmpty => next(b, x, meaning(a, known).get)
        case Let(x, rhs, b) if ofPrompt(rhs, known)               => next(b, x, Meaning.Prompt)
        case Let(x, Rhs.Call("fx_ev_now", Nil, true), b)          => next(b, x, Meaning.Handlers(now))
        case Let(x, Rhs.Call("fx_ev_enter", List(a), true), b)    =>
          last(b, known.updated(x.name, Meaning.Handlers(now)), handlers(a, known), f)
        case Let(_, Rhs.Call("fx_ev_leave", List(a), true), b)              => last(b, known, handlers(a, known), f)
        case Let(_, Rhs.Call("fx_ev_put", List(effect, op, c, _), true), b) =>
          if !meaning(c, known).contains(Meaning.Clause) then refuse
          keys += effect
          last(b, known, now + (effect -> op), f)
        case Let(x, Rhs.Call("fx_ev_get", List(effect, op), true), b) if now(effect -> op) => next(b, x, Meaning.Clause)
        case Let(x, rhs, b)                                                                =>
          if !runs(rhs) then refuse
          called ++= Core.callees(spend(Let(x, rhs, Ret(Atom.UnitC))))
          Let(x, rhs, last(b, known, now, f))
        case _ => refuse

    private def handlers(a: Atom, known: Known): Installed = meaning(a, known) match
      case Some(Meaning.Handlers(at)) => at
      case _                          => refuse

    /** `c` on `arg`, where `after` is what follows the operation, whose value is `x`. */
    private def clause(c: Clause, arg: Atom, x: Var, after: => Expr, f: Fn): Expr =
      val code = renamed(spend(c.code), inside.updated(c.raw.name, arg))
      if !Core.calls(List(Fn("", Nil, CType.Unit, code)), resumed) then code
      else
        val rest = after
        val live = (rest.freeVars - x).toList.sortBy(_.name)
        if !(x :: live).forall(kept) || shots.exists(_ != x.ctype) then refuse
        val name = s"${f.name}@resumed:${next()}"
        made += Fn(name, live :+ x, h.driver.ret, rest)
        Core.mapLets(code) {
          case (_, Rhs.Call(`resumed`, as, _)) => Rhs.Call(name, live ++ as, false)
          case (_, r)                          => r
        }

    /** The operation that `g` is of this `handle`, if it is one, and its argument as the runtime keeps it. */
    private def operation(g: String, as: List[Atom], known: Known): Option[(BigInt, Expr)] =
      def go(e: Expr, known: Known): Option[(BigInt, Expr)] = e match
        case Let(x, rhs, b) if ofPrompt(rhs, known) =>
          go(b, known.updated(x.name, Meaning.Prompt))
        case Let(_, Rhs.Call("fx_yield_start_op", List(p, Atom.IntC(op, _), arg), true), _)
            if meaning(p, known).contains(Meaning.Prompt) =>
          Some(op -> Ret(arg))
        case Let(x, rhs, b) if runs(rhs) => go(b, known).map((op, arg) => op -> Let(x, rhs, arg))
        case _                           => None
      byName.get(g).flatMap { f =>
        val means = f.params.map(_.name).zip(as)
        go(f.body, means.flatMap((p, a) => meaning(a, known).map(p -> _)).toMap)
          .map((op, arg) => op -> renamed(arg, means.toMap))
      }

    /** Whether `rhs` may run in a copy: it does not yield, reads no handler, and does not fail with an effect that the
      * `handle` catches.
      */
    private def runs(rhs: Rhs): Boolean = (rhs :: Core.branches(rhs).flatMap(Core.lets).map(_._2)).forall {
      case _: Rhs.Catch | _: Rhs.CallClosure | _: Rhs.CallTable => false
      case Rhs.Call(g, _, false)                                => !yields(g)
      case r                                                    => passes(r)
    }

    private def passes(rhs: Rhs): Boolean = rhs match
      case Runtime(f, _) if machinery(f) => lookup(rhs).nonEmpty
      case _                             => caught(rhs).isEmpty

    /** The effects that the `handle` catches of which `rhs` may be a failure. One whose instance is not known may be of
      * any, and a catch for one instance ends the program on it (`effect_matches` in the runtime).
      */
    private def caught(rhs: Rhs): List[BigInt] =
      val all = h.aborts.keys.toList
      rhs match
        case Runtime("fx_abort", Atom.IntC(k, _) :: _) => all.filter(code(_) == code(k))
        case Runtime(f, _) if Aborts.records(f)        => all
        case Rhs.Prim(op, _) if Aborts.checks(op)      => all.filter(c => arithmetic(code(c)))
        case _                                         => Nil

    /** Whether a function that a copy calls does not fail with an effect that the `handle` catches. */
    private def quiet(f: Fn): Boolean = Core.lets(f.body).forall {
      case (_, _: Rhs.CallClosure | _: Rhs.CallTable)   => false
      case (_, Runtime(f, _)) if machinery(f) && own(f) => true
      case (_, r)                                       => passes(r)
    }

    /** Whether `f` looks for no operation of this `handle`, whose handlers the copies do not install. */
    private def finds(f: Fn): Boolean = Core.lets(f.body).flatMap((_, r) => lookup(r)).forall {
      case Atom.IntC(e, _) => !keys.exists { case Atom.IntC(k, _) => code(k) == code(e); case _ => true }
      case _               => keys.isEmpty
    }

    /** Whether `e` may run in a copy as code of the `handle`: it does not yield. */
    private def outside(e: Expr): Boolean = Core.lets(e).forall {
      case (_, _: Rhs.Catch | _: Rhs.CallClosure | _: Rhs.CallTable)    => false
      case (_, Rhs.Call(`resumed` | "fx_ev_get" | "fx_abort", _, true)) => true
      case (_, Rhs.Call(f, _, true))  => !machinery(f) && !f.startsWith("fx_abort") && !f.startsWith("fx_suppressed")
      case (_, Rhs.Call(g, _, false)) => !yields(g)
      case _                          => true
    }

private[backend] object LocalClauses:
  /** Stands for the function of what follows an operation, in a clause. */
  private val resumed = "fx.resumed"

  /** Runtime calls that make or read handlers and continuations. */
  private[backend] def machinery(f: String): Boolean =
    List("fx_ev_", "fx_yield", "fx_prompt", "fx_kframe").exists(f.startsWith)

  /** Those of them that a function may run for handlers of its own, or with those it was called with. */
  private def own(f: String): Boolean =
    f.startsWith("fx_yield") || f.startsWith("fx_prompt") || f.startsWith("fx_kframe") ||
      Set("fx_ev_now", "fx_ev_enter", "fx_ev_leave", "fx_ev_put", "fx_ev_snapshot", "fx_ev_restore")(f)

  /** The effect whose handler `r` looks for. */
  private def lookup(r: Rhs): Option[Atom] = r match
    case Runtime("fx_ev_get" | "fx_ev_crosses", effect :: _) => Some(effect)
    case _                                                   => None

  /** The effect of `id` without its instance (`spec/effects.md` Rule E4.2). */
  private def code(id: BigInt): BigInt = id & 0xffffffffL

  /** The operations that the current handlers have from this `handle`, each by its effect and number. */
  private type Installed = Set[(Atom, Atom)]

  /** What a variable that only serves the handler holds. */
  private enum Meaning:
    case Prompt, Clause
    case Handlers(now: Installed)

  private type Known = Map[String, Meaning]

  private def meaning(a: Atom, known: Known): Option[Meaning] = a match
    case v: Var => known.get(v.name)
    case _      => None

  /** Whether `r` reads the prompt out of the clause of an operation. */
  private def ofPrompt(r: Rhs, known: Known): Boolean = r match
    case Rhs.Field(c, 0, _) => meaning(c, known).contains(Meaning.Clause)
    case _                  => false

  /** The copy of a function, where its parameters have the meanings `means`. */
  final private case class Copy(name: String, means: List[Option[Meaning]], now: Installed)

  final private case class Clause(raw: Var, code: Expr)
  final private case class ClauseCall(raw: Var, before: Expr, code: String, args: List[Atom])

  final private case class Handler(
      driver: Fn,
      before: List[(Var, Rhs)],
      known: Known,
      prompt: Var,
      subject: String,
      args: List[Atom],
      value: Var,
      out: Var,
      k: Var,
      snapshot: Option[Var],
      returned: Expr,
      aborts: Map[BigInt, Expr],
      clauses: Map[BigInt, ClauseCall]
  )

  /** `e`, which has no branch around its end, with `rest` of its value for that. */
  private[backend] def onto(e: Expr)(rest: Atom => Expr): Expr = e match
    case Let(x, r, b)    => Let(x, r, onto(b)(rest))
    case Expr.Dup(x, b)  => Expr.Dup(x, onto(b)(rest))
    case Expr.Drop(x, b) => Expr.Drop(x, onto(b)(rest))
    case Ret(a)          => rest(a)

  private def left(e: Expr): Expr = e match
    case Let(_, Rhs.Call("fx_ev_leave", _, true), b) => b
    case _                                           => e

  /** `if test: yes else: no`, whose value is returned. */
  private object Test:
    def unapply(e: Expr): Option[(Rhs, Expr, Expr)] = e match
      case Let(c, test, Let(x, Rhs.If(d, yes, no), Ret(r))) if c == d && x == r => Some((test, yes, no))
      case _                                                                    => None

  private object Runtime:
    def unapply(r: Rhs): Option[(String, List[Atom])] =
      PartialFunction.condOpt(r) { case Rhs.Call(f, as, true) => f -> as }

  /** A function that installs one handler with clauses that resume, as `Handlers.handleCapturing` makes it. */
  private object Site:
    def unapply(f: Fn): Option[Handler] = start(f, f.body, Nil, Map.empty, None)

    private def start(f: Fn, e: Expr, before: List[(Var, Rhs)], known: Known, prompt: Option[Var]): Option[Handler] =
      e match
        case Let(x, Runtime("fx_prompt_next", Nil), b) if prompt.isEmpty =>
          start(f, b, before, known.updated(x.name, Meaning.Prompt), Some(x))
        case Let(x, Runtime("fx_ev_now", Nil), b) =>
          start(f, b, before, known.updated(x.name, Meaning.Handlers(Set.empty)), prompt)
        case Let(x, Rhs.Con(_, List(p)), b) if prompt.contains(p) =>
          start(f, b, before, known.updated(x.name, Meaning.Clause), prompt)
        case Let(x, Rhs.Catch(g, as), b) => prompt.flatMap(p => after(b, p).map(_(f, before.reverse, known, g, as, x)))
        case Let(_, Runtime(g, _), _) if machinery(g) => None
        case Let(x, r, b)                             => start(f, b, (x, r) :: before, known, prompt)
        case _                                        => None

    private type Rest = (Fn, List[(Var, Rhs)], Known, String, List[Atom], Var) => Handler

    private def after(e: Expr, p: Var): Option[Rest] = e match
      case Let(_, _, Let(out, _, _)) => e match
          case Test(
                Runtime("fx_aborting", Nil),
                aborted,
                Test(Runtime("fx_yield_catch", List(`p`)), yielded, Test(Runtime("fx_yielding", Nil), _, returned))
              ) =>
            for
              aborts <- failures(left(aborted))
              (k, snapshot, clauses) <- taken(yielded, None, None)
            yield (f, before, known, g, as, x) =>
              Handler(f, before, known, p, g, as, x, out, k, snapshot, left(returned), aborts, clauses)
          case _ => None
      case _ => None

    private def failures(e: Expr): Option[Map[BigInt, Expr]] = e match
      case Ret(Atom.UnitC) => Some(Map.empty)
      case Test(
            Runtime("fx_abort_catch", List(Atom.IntC(key, _))),
            Let(_, Runtime("fx_abort_caught_end", Nil), code),
            others
          ) =>
        failures(others).map(_ + (key -> code))
      case _ => None

    private def taken(
        e: Expr,
        k: Option[Var],
        snapshot: Option[Var]
    ): Option[(Var, Option[Var], Map[BigInt, ClauseCall])] =
      e match
        case Let(x, Runtime("fx_yield_take", Nil), b)  => taken(b, Some(x), snapshot)
        case Let(x, Runtime("fx_ev_snapshot", Nil), b) => taken(b, k, Some(x))
        case Let(_, Runtime("fx_ev_leave", _), b)      => taken(b, k, snapshot)
        case Let(op, Runtime("fx_yield_op", Nil), b)   => k.map((_, snapshot, chosen(b, op)))
        case _                                         => None

    private def chosen(e: Expr, op: Var): Map[BigInt, ClauseCall] = e match
      case Test(Rhs.Prim(PrimOp.Eq, List(`op`, Atom.IntC(i, _))), Let(raw, Runtime("fx_yield_arg", Nil), b), others) =>
        chosen(others, op) ++ call(b, raw).map(i -> _)
      case _ => Map.empty

    private def call(e: Expr, raw: Var): Option[ClauseCall] = e match
      case Let(x, Rhs.Call(c, as, false), Ret(r)) if x == r => Some(ClauseCall(raw, Ret(Atom.UnitC), c, as))
      case Let(x, r, b) => call(b, raw).map(c => c.copy(before = Let(x, r, c.before)))
      case _            => None
