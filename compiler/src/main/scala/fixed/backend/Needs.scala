package fixed.backend

import fixed.backend.Atom.Var
import fixed.backend.Expr.Let
import fixed.source.Span
import fixed.typer.Relied

/** That a proof took a check from the code of `site`, or handed one to its callers, and may hold only once other code
  * has returned: `on`. A lane that starts before that code has returned may not run the site, though the site reads no
  * result of it (`spec/quantities.md` Rule Q5.13.a). It stands in Core right before the site ([[Rhs.Needs]]) from
  * lowering on, so what a pass puts in place of the site comes after it.
  *
  * Both are named by their `let`s: those of `site` with whether a pass may put other code in place of one. With no site,
  * all that follows is one. A pass that renames `let`s renames them here ([[Needs.renamed]]). A `let` that is gone counts
  * as code that has not returned, so a pass that forgets to costs a lane, and never a check. `callee`: the proof is of the
  * code that the site calls ([[Relied]]). For the next round of a loop it says nothing: a call of itself keeps every test,
  * and each run has an end of its own.
  */
final case class Needs(site: Map[String, Boolean], on: List[Needs.Code], callee: Boolean = false)

object Needs:

  /** The `let`s of code that a proof reads, with whether one may stop (if not, a [[Needs]] of its own says what it takes),
    * and whether the proof fails without: `asked` of the prover where a lane depends on it.
    */
  final case class Code(lets: Map[String, Boolean])(asked: => Boolean):
    lazy val needed: Boolean = asked

  /** Every [[Needs]] in `e`, its branches' included. */
  def in(e: Expr): List[Needs] =
    e match
      case Let(_, Rhs.Needs(n), b) => n :: in(b)
      case Let(_, r, b)            => Core.branches(r).flatMap(in) ++ in(b)
      case Expr.Dup(_, b)          => in(b)
      case Expr.Drop(_, b)         => in(b)
      case Expr.Ret(_)             => Nil

  /** `e` with the `let`s that `to` renamed under their new names. */
  def renamed(e: Expr, to: String => Option[String]): Expr =
    def name(x: String, b: Boolean) = Map(to(x).getOrElse(x) -> b)
    changed(e)(n => n.copy(n.site.flatMap(name), read(n, name)))

  /** The code that `copy` makes, which tells each `let` that it renames and its new name. */
  def copied(copy: ((Var, Var) => Unit) => Expr): Expr =
    val names = collection.mutable.Map.empty[String, String]
    renamed(copy((from, to) => names(from.name) = to.name), names.get)

  /** `e`, what follows `x`, with the `let`s of `code` for `x`, whose place `code` takes. */
  def instead(e: Expr, x: Var, code: Expr): Expr =
    def spine(e: Expr): Map[String, Boolean] =
      e match
        case Let(y, r, b)    => spine(b) + (y.name -> stops(r))
        case Expr.Dup(_, b)  => spine(b)
        case Expr.Drop(_, b) => spine(b)
        case Expr.Ret(_)     => Map.empty
    changed(e)(n => n.copy(on = read(n, (y, b) => if y == x.name then spine(code) else Map(y -> b))))

  private def changed(e: Expr)(to: Needs => Needs): Expr =
    if in(e).isEmpty then e
    else
      Core.mapLets(e) {
        case (_, Rhs.Needs(n)) => Rhs.Needs(to(n))
        case (_, r)            => r
      }

  /** What `n` needs, with `to` of each `let` for it. */
  private def read(n: Needs, to: (String, Boolean) => Map[String, Boolean]): List[Code] =
    n.on.map(c => Code(c.lets.flatMap(to(_, _)))(c.needed))

  /** `e` with `call` for the code bound to `x`, now a function of its own, and before it what that code needs of `e`: all
    * of this has returned once `x` may run, so the function itself needs none of it ([[own]]).
    */
  def without(e: Expr, x: Var, call: Rhs): Expr =
    e match
      case Let(`x`, r, b) =>
        val code = Let(x, r, Expr.Ret(x))
        val here = Core.lets(code).map(_._1.name).toSet
        val rest = in(code).flatMap(n => kept(n, !here(_)).on)
        Let(Var(s"needs.${x.name}", CType.Unit), Rhs.Needs(Needs(Map(x.name -> true), rest)), Let(x, call, b))
      case Let(y, r, b)    => Let(y, r.mapBranches(without(_, x, call)), without(b, x, call))
      case Expr.Dup(y, b)  => Expr.Dup(y, without(b, x, call))
      case Expr.Drop(y, b) => Expr.Drop(y, without(b, x, call))
      case Expr.Ret(_)     => e

  /** `e`, the body of a function made of code of another one, without what it needs of the rest of that. */
  def own(e: Expr): Expr =
    val here = Core.lets(e).map(_._1.name).toSet + ""
    changed(e)(kept(_, here))

  private def kept(n: Needs, of: String => Boolean): Needs =
    n.copy(on = read(n, (x, b) => Map(x -> b).filter(_ => of(x))).filter(_.lets.nonEmpty))

  /** `f`, as it was lowered, with what the proofs `all` of the checks it does not have need. `spans` of a variable is where
    * the program computes it, and `lambda` of a place the innermost lambda around it. A site without a `let` here may be in
    * a lambda or a local function that this code makes or calls: its site is then the call around it, or, for want of one,
    * all that follows what it needs.
    */
  def placed(f: Fn, all: List[Relied], spans: String => Span, lambda: Span => Option[Span], names: Iterator[Var]): Fn =
    val (captured, own) = Core.lets(f.body).partition {
      case (_, Accessors.Read(env: Var, _)) => env.name.startsWith("env.") && f.params.headOption.contains(env)
      case _                                => false
    }
    val lets = own.map((x, r) => (spans(x.name), x.name, r)).filter(_._1 != Span.NoSpan)
    val here = lets.groupMap(_._1)(l => (l._2, l._3))
    val plain = lets.collect { case (s, _, r) if Core.branches(r).isEmpty => s }.distinct
    def around(t: Span, of: Iterable[Span]) = of.filter(_.encloses(t)).minByOption(s => s.end - s.start)
    lazy val bodies = here.keySet.map(lambda)

    /** `r` where its site has no `let` here: the code of a lambda has its own order. */
    def outside(r: Relied, t: Span): Relied =
      if lambda(t).isEmpty || bodies(lambda(t)) then r
      else Relied(r.sites, r.on.filterNot(c => !here.contains(c) && lambda(c) == lambda(t)), r.callee, r.code)
    val sites = all.filter(_.on.exists(around(_, here.keys).isDefined)).flatMap(r =>
      r.sites.distinct.map(t => if here.contains(t) then (r, t, Some(t)) else (outside(r, t), t, around(t, plain)))
    )

    /** What the proofs `rs` need at `site`, or after it, of the code `known` so far. Code without a `let` has returned with
      * what is around it; what is inside the site is still to come, if there is `more` of that. A proof that reads what the
      * site itself returns is of what the site's function states of its result: whoever uses that needs the site.
      */
    def needs(rs: List[Relied], site: Option[Span], known: Set[Span], more: Boolean)(rest: Expr): Expr =
      val on = rs.flatMap(r => r.on.distinct.map(r -> _)).flatMap { (r, c) =>
        around(c, known) match
          case Some(s) =>
            here.get(s).map(_.map((x, r) => x -> stops(r)).toMap -> (r, c))
          case None if site.exists(s => s == c || more && s.encloses(c)) => None
          case None => around(c, here.keys).map(_ => Map("" -> true) -> (r, c))
      }.groupMap(_._1)(_._2).toList.map((lets, cs) => Code(lets)(cs.exists((r, c) => r.code(c))))
      if on.isEmpty then rest
      else
        val own = site.toList.flatMap(here).map((x, r) => x -> replaceable(r)).toMap
        Let(names.next(), Rhs.Needs(Needs(own, on, rs.forall(_.callee))), rest)

    /** The places of what `e` computes one after another. */
    def row(e: Expr): List[Span] =
      e match
        case Let(x, _, b)    => spans(x.name) :: row(b)
        case Expr.Dup(_, b)  => row(b)
        case Expr.Drop(_, b) => row(b)
        case Expr.Ret(_)     => Nil

    /** `due`: the sites without a `let` that are still to come, with what they need. Their code comes after all that stands
      * before it in the source.
      */
    def go(e: Expr, known: Set[Span], due: List[(Relied, Span)]): Expr =
      e match
        case Let(x, r, b) =>
          val s = if captured.contains((x, r)) then Span.NoSpan else spans(x.name)
          val (later, now) = due.partition((_, t) =>
            row(e).exists(s => s != Span.NoSpan && s.file == t.file && (s.start < t.start || s.encloses(t)))
          )
          val more = Core.lets(b).exists((y, _) => spans(y.name) == s)
          val own = if s == Span.NoSpan then Nil else sites.collect { case (r, _, Some(`s`)) => r }
          val next = if s == Span.NoSpan then Nil
          else sites.collect { case (r, t, None) if !s.encloses(t) && r.on.exists(s.encloses) => r -> t }
          val since = if s == Span.NoSpan then known else known + s
          val (inside, after) = later.diff(next).partition((_, t) => s.encloses(t))
          val rest = Let(x, r.mapBranches(go(_, known, inside)), go(b, since, after ++ next))
          val (callee, site) = own.partition(_.callee)
          needs(now.map(_._1), None, known, more = false)(
            needs(site, Some(s), known, more)(needs(callee, Some(s), known, more)(rest))
          )
        case Expr.Dup(x, b)  => Expr.Dup(x, go(b, known, due))
        case Expr.Drop(x, b) => Expr.Drop(x, go(b, known, due))
        case Expr.Ret(_)     => e
    if sites.isEmpty then f else f.copy(body = early(go(f.body, captured.map((x, _) => spans(x.name)).toSet, Nil)))

  /** `e` with each [[Needs]] before the arithmetic that it follows and that cannot stop: a pass that looks for two `let`s in
    * a row, such as a comparison and its `if`, finds them.
    */
  private def early(e: Expr): Expr =
    e match
      case Let(x, r: Rhs.Needs, b) => Let(x, r, early(b))
      case Let(x, r, b)            =>
        val Past(notes, rest) = early(b)
        r match
          case Rhs.Prim(op, _) if !Aborts.checks(op) => notes(Let(x, r, rest))
          case _                                     => Let(x, r.mapBranches(early), notes(rest))
      case Expr.Dup(x, b)  => Expr.Dup(x, early(b))
      case Expr.Drop(x, b) => Expr.Drop(x, early(b))
      case Expr.Ret(_)     => e

  /** Each [[Needs]] that `e` starts with, to put before other code, and what follows them. */
  object Past:
    def unapply(e: Expr): Some[(Expr => Expr, Expr)] =
      e match
        case Let(x, r: Rhs.Needs, Past(notes, b)) => Some((e => Let(x, r, notes(e)), b))
        case _                                    => Some((identity, e))

  /** Whether a pass may put other code in place of `r`: that of a call, a branch, or what reads the parts of a value. */
  private def replaceable(r: Rhs): Boolean =
    r match
      case Rhs.Call(_, _, true) => false
      case _                    => !Between.repeats(r) || Core.branches(r).nonEmpty

  /** Whether `r` itself may stop: a call, a check, `unreachable`, or a branch that has one. */
  private def stops(r: Rhs): Boolean =
    r match
      case Rhs.Call(g, _, runtime) => !runtime || Aborts.records(g) || Panics.ends(g)
      case _: Rhs.CallClosure | _: Rhs.CallTable | _: Rhs.Catch | _: Rhs.Panic => true
      case _                                                                   =>
        Between.checks(r) || Core.branches(r).exists(Core.lets(_).exists((_, r) => stops(r)))

  /** What the checks that are gone from `f` need. */
  final class Of(f: Fn):
    private val bound = Core.lets(f.body).toMap.map((x, r) => x.name -> r)
    private val all = in(f.body)

    /** Whether the `let` `n` is there no more, or only as a name of what took its place. */
    private def gone(n: String): Boolean = bound.get(n).forall { case _: Rhs.Move => true; case _ => false }

    /** Whether the site of `n` is one of `own`, or code that took its place. */
    private def of(n: Needs, own: String => Boolean): Boolean =
      n.site.isEmpty || n.site.exists((s, replaceable) => own(s) || replaceable && gone(s))

    /** Whether no check was taken from `x` by a proof that reads other code, be it code that cannot stop. */
    def free(x: Var): Boolean = !all.exists(of(_, _ == x.name))

    /** Whether `n` needs one of `late`, code that has not returned where a lane comes to the site. `since`: the code that
      * the lane does not follow, `late` among it.
      */
    private def waits(n: Needs, late: List[(Var, Rhs)], since: List[(Var, Rhs)]): Boolean =
      val stopping = late.collect { case (x, r) if stops(r) => x.name }.toSet
      val within = since.map(_._1.name).toSet
      def needs(n: Needs, seen: Set[String]): Boolean = n.on.exists(c =>
        c.lets.exists {
          case (x, true) => stopping(x) || gone(x) && (within(x) || !bound.contains(x))
          case (x, _)    => !seen(x) && all.exists(m => m.site.contains(x) && needs(m, seen + x))
        } && c.needed
      )
      stopping.nonEmpty && needs(n, Set.empty)

    /** Whether the call `y`, which runs `steps` first, must wait for something of `past`, the first side and what follows
      * it before `y`, the last first, that `steps` does not have.
      */
    def wait(past: List[(Var, Rhs)], steps: List[(Var, Rhs)], y: Var): Boolean =
      val again = steps.map((x, r) => x.name.stripSuffix(".on") -> r).toMap
      val own = again.keySet ++ nested(steps).map(_._1.name) + y.name
      val since = nested(past)
      def ahead(ns: List[Needs], before: List[(Var, Rhs)]) =
        ns.exists(n => of(n, own) && waits(n, nested(before.filterNot((x, _) => again.contains(x.name))), since))
      past.tails.exists {
        case (_, Rhs.Needs(n)) :: before => ahead(List(n), before)
        case (x, _) :: before            => again.get(x.name).exists(r => ahead(Core.branches(r).flatMap(in), before))
        case Nil                         => false
      }

    /** Whether the call `x` of the next round needs code of `round`, a round of the loop `f`: a call or a check, or, if `x`
      * is `beside` a branch that ends the loop, the test. What a round does itself comes after the code that it needs.
      */
    def next(x: Var, round: Expr, beside: => Boolean): Boolean =
      val rest = Core.lets(round).filter(_._1 != x)
      val own = all.filter(n => !n.callee && of(n, _ == x.name))
      own.exists(waits(_, rest, rest)) || own.nonEmpty && beside

  /** `ls`, with what is in their branches. */
  private def nested(ls: List[(Var, Rhs)]): List[(Var, Rhs)] =
    ls.flatMap((x, r) => (x, r) :: Core.branches(r).flatMap(Core.lets))
