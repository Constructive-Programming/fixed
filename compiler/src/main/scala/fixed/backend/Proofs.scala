package fixed.backend

import scala.collection.mutable.HashMap

import fixed.backend.Atom.Var
import fixed.typer.Relied
import fixed.util.Span

/** What the proofs of the typer say of a side of a fork, which starts before the first one has returned
  * (`spec/quantities.md` Rule Q5.13.a). A proof takes a check from the code at its site, and may hold only once code
  * before that has returned (`all`): the side may not run the site ahead of it, though it reads no result of it.
  *
  * Code is found by its place in the source: `spans` of a variable is where the program computes it. `copied`: the
  * variables of code put in place of a call, whose own proofs count too. A call that is gone has returned once all of
  * that has; what only names its result, a move, is not its code. `gone`: the places where some copy of the code has no
  * call or value any more, so that another copy which has it says nothing. A function that has code of a lambda
  * (`lambdas`) need not have the code around that lambda; one that has the code around it may call the rest.
  */
final private[backend] class Proofs(
    all: List[Relied],
    lambdas: => List[Span],
    spans: String => Span,
    copied: String => Boolean,
    gone: Span => Boolean
):
  private lazy val sites = all.flatMap(_.sites).toSet
  private lazy val bodies = (lambdas ++ all.map(_.unit)).distinct
  private val within = HashMap.empty[Span, Option[Span]]

  /** The innermost lambda or function that has the code at `t`. */
  private def body(t: Span): Option[Span] =
    within.getOrElseUpdate(t, bodies.filter(_.encloses(t)).minByOption(b => b.end - b.start))

  /** Whether nothing before the code of `x` must have returned for what a proof says of it. */
  def free(x: Var): Boolean = spans(x.name) != Span.NoSpan && !sites(spans(x.name))

  /** Whether the call `y` in `f`, which runs `steps` first, must wait for something of `between`, the first side and
    * what follows it before `y`, that `steps` does not have.
    */
  def wait(f: Fn, between: List[(Var, Rhs)], steps: List[(Var, Rhs)], y: Var): Boolean =
    wait(f, between, steps, y, alone = false)

  /** Whether `y`, by which a round of the loop `f` calls the next, is proved safe by code of `round`, the rest of it: the
    * next one then can't start without this one. What the round itself does comes after the code it needs.
    */
  def next(f: Fn, round: List[(Var, Rhs)], y: Var): Boolean =
    wait(f, round, Nil, y, alone = !copied(y.name))

  private def wait(f: Fn, between: List[(Var, Rhs)], steps: List[(Var, Rhs)], y: Var, alone: Boolean): Boolean =
    def at(ls: List[(Var, Rhs)]) = ls.map((x, _) => spans(x.name.stripSuffix(".on")))
    def nested(ls: List[(Var, Rhs)]) = ls.flatMap((x, r) => (x, r) :: Core.branches(r).flatMap(Core.lets))
    val mine = spans(y.name) :: at(nested(steps))
    val known = Proofs.kept(f.body).map(x => spans(x.name)).filterNot(gone).toSet
    val here = at(Core.lets(f.body)).toSet.flatMap(body)
    val again = steps.map(_._1.name.stripSuffix(".on")).toSet
    val late = nested(between.filterNot((x, _) => again(x.name))).filter((_, r) => Proofs.stops(r))
    val lateAt = at(late)
    val inlined = lateAt.contains(Span.NoSpan) || late.exists((x, _) => copied(x.name))
    def runs(r: Relied)(t: Span) =
      mine.contains(t) || !alone && !known(t) && {
        val (own, end) = (!copied(y.name) && r.unit.encloses(spans(y.name)), spans(y.name).end)
        here.exists(_.encloses(t)) && !lateAt.exists(_.encloses(t)) && !(own && t.start >= end)
      }
    def waits(c: Span) =
      lateAt.contains(c) || !known(c) && (inlined || lateAt.exists(_.encloses(c)))

    /** What these rely on, and what the values they read of were built or computed with. */
    def through(rs: Set[Relied]): Set[Relied] =
      val code = rs.flatMap(_.code)
      rs ++ all.filter(_.sites.exists(code))
    Core.fix(all.filter(r => r.sites.exists(runs(r))).toSet)(through).exists(_.code.exists(waits))

private[backend] object Proofs:
  val none: Proofs = Proofs(Nil, Nil, _ => Span.NoSpan, _ => false, _ => false)

  /** The variables of `e` that name what is computed there, and not another variable. */
  def kept(e: Expr): List[Var] = Core.lets(e).flatMap {
    case (_, _: Rhs.Move) => None
    case (x, _)           => Some(x)
  }

  /** Whether `r` itself may stop: a call, a check, or a branch that has one. */
  private def stops(r: Rhs): Boolean =
    r match
      case Rhs.Call(g, _, runtime)               => !runtime || Aborts.records(g)
      case _: Rhs.CallClosure | _: Rhs.CallTable => true
      case _                                     =>
        Between.checks(r) || Core.branches(r).exists(Core.lets(_).exists((_, r) => stops(r)))
