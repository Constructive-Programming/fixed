package fixed.backend

import java.util.concurrent.atomic.AtomicInteger

import scala.collection.mutable

import fixed.backend.Atom.Var
import fixed.backend.Expr.*

/** Fewer continuation frames for a yield (`spec/memory_management.md` Rule MM14.3). [[Yields]] saves one frame for each
  * call or branch between an operation and its handler that has code after it. This pass moves that code, the rest, to
  * where the callee returns, so that the callee's own frame holds it:
  *   - a callee that is not recursive is inlined, with the rest at its returns;
  *   - a callee that is a loop (its self-calls are in tail position) is copied, with the rest at its exits and the
  *     variables the rest reads as further parameters;
  *   - the rest of a branch goes into the cases.
  *
  * The order of evaluation is unchanged. A loop is not copied for a rest that leads back to the caller: the two would
  * call each other, and only a self-call is certain to run in constant stack.
  */
private[backend] object YieldRests:

  /** The most `let`s of a callee, and of a rest. */
  val maxLets: Int = 48

  /** The most `let`s added to one function and its copies. */
  val maxAdded: Int = 256

  /** Code after a call or a branch, which reads the value as `x`. */
  final private case class Rest(x: Var, code: Expr):
    def live: List[Var] = (code.freeVars - x).toList.sortBy(_.name)

  /** Code that installs a handler or yields: [[Yields]] reads its form and its prompt's name. */
  private def handles(e: Expr): Boolean = Core.lets(e).exists {
    case (_, _: Rhs.Catch)         => true
    case (_, Rhs.Call(f, _, true)) => List("fx_yield", "fx_prompt", "fx_kframe").exists(f.startsWith)
    case _                         => false
  }

  private[backend] def plain(t: CType): Boolean = t match
    case _: CType.Slot | CType.Witness | CType.Table | CType.Position | CType.Hole => false
    case CType.Words(ts)                                                           => ts.forall(plain)
    case _                                                                         => true

  /** An `If` or a `Switch` whose value is returned. */
  private object LastBranch:
    def unapply(e: Expr): Option[Rhs] = e match
      case Let(y, rhs, Ret(r)) if r == y && Core.branches(rhs).nonEmpty => Some(rhs)
      case _                                                            => None

  private def size(e: Expr): Int = Core.lets(e).size

  /** How many returns of `e` a rest of type `t` follows: a unit of another type stands for dead code after an abort. */
  private def returns(e: Expr, t: CType): Int = e match
    case _ if Aborts.fails(e) => 0
    case LastBranch(rhs)      => Core.branches(rhs).map(returns(_, t)).sum
    case Let(_, _, b)         => returns(b, t)
    case Ret(a)               => if dead(a, t) then 0 else 1
    case Dup(_, b)            => returns(b, t)
    case Drop(_, b)           => returns(b, t)

  private[backend] def dead(a: Atom, t: CType): Boolean = a == Atom.UnitC && t != CType.Unit

  /** How many `let`s may still be added to a function and its copies. */
  final class Room(lets: Int):
    private val left = AtomicInteger(lets)

    /** Whether `lets` more may be added, which are then. */
    def take(lets: Int): Boolean = lets <= left.get && left.addAndGet(-lets) >= 0

  /** Code of `fns` put in another place, with new names for what it binds. They end in `mark`, which is of one pass, and
    * a number: the names of two passes differ, though each counts from 1.
    */
  abstract class Moving(fns: List[Fn], tracked: String => Boolean, onFresh: (Var, Var) => Unit, mark: Char):
    protected val byName: Map[String, Fn] = fns.map(f => f.name -> f).toMap
    private val ids = Iterator.from(1)
    protected def next(): Int = ids.next()

    /** `now`, less the functions that ran in `fns` and that no call or value needs any more. One that never ran keeps
      * what it calls, as later passes read its code.
      */
    protected def needed(now: List[Fn], running: List[Fn] => Set[String]): List[Fn] =
      val after = now.map(f => f.name -> f).toMap
      val stay = Core.reach(running(now) ++ (after.keySet -- running(fns)), after)
      now.filter(f => stay(f.name))

    /** `e` without what nothing reads of the `idle`, which do nothing but give a value. `used`: what the code after `e`
      * reads, and then what `e` does.
      */
    protected def without(e: Expr, used: mutable.Set[String])(idle: (Var, Rhs) => Boolean): Expr = e match
      case Let(x, rhs, b) =>
        val after = without(b, used)(idle)
        if idle(x, rhs) && !used(x.name) then after
        else
          used ++= Core.atoms(rhs).flatMap(Core.vars).map(_.name)
          Let(x, rhs.mapBranches(without(_, used)(idle)), after)
      case _ =>
        used ++= e.freeVars.map(_.name)
        e

    protected def fresh(v: Var): Var = fresh(v, v.ctype)

    protected def fresh(v: Var, t: CType): Var =
      val to: Var = Var(s"${v.name}$$$mark${next()}", t)
      onFresh(v, to)
      to

    protected def instead(a: Atom, sub: Map[String, Atom]): Atom = a match
      case v: Var => sub.getOrElse(v.name, v)
      case other  => other

    /** `e` with its free variables replaced as `sub` says, and every variable it binds a new one. */
    protected def renamed(e: Expr, sub: Map[String, Atom]): Expr = Needs.copied(renaming(e, sub, _))

    private def renaming(e: Expr, sub: Map[String, Atom], named: (Var, Var) => Unit): Expr =
      def atom(a: Atom): Atom = instead(a, sub)
      e match
        case Ret(a)         => Ret(atom(a))
        case Dup(x, b)      => Dup(x, renaming(b, sub, named))
        case Drop(x, b)     => Drop(x, renaming(b, sub, named))
        case Let(x, rhs, b) =>
          val to = x.ctype match
            case CType.Slot(w) =>
              fresh(
                x,
                sub.get(w).fold(x.ctype) {
                  case v: Var => CType.Slot(v.name)
                  case _      => x.ctype
                }
              )
            case _ => fresh(x)
          named(x, to)
          Let(to, rhs.mapAtoms(atom).mapBranches(renaming(_, sub, named)), renaming(b, sub.updated(x.name, to), named))

    /** Whether `e`, which reads `params`, may be moved. A slot may be bound in it, as the payload of a failure, if its
      * witness is too.
      */
    protected def movable(e: Expr, params: List[Var]): Boolean =
      val (outer, bound) = (params ++ e.freeVars, Core.lets(e).map(_._1))
      val witnesses = bound.filter(_.ctype == CType.Witness).map(_.name).toSet
      def local(t: CType) = t match
        case CType.Slot(w) => witnesses(w)
        case CType.Witness => true
        case _             => plain(t)
      !handles(e) && outer.forall(v => plain(v.ctype)) && bound.forall(v => local(v.ctype)) &&
      !(outer ++ bound).exists(v => tracked(v.name))

  /** @param yields  the functions that may yield
    * @param skip    functions left as they are, by name
    * @param tracked whether a variable's source type carries an ownership obligation
    * @param onFresh copies what is known of a variable to a new one that stands for it
    */
  final class Mover(
      fns: List[Fn],
      yields: Set[String],
      skip: String => Boolean,
      tracked: String => Boolean,
      onFresh: (Var, Var) => Unit
  ) extends Moving(fns, tracked, onFresh, 'r'):
    private val copies = scala.collection.mutable.ListBuffer.empty[Fn]

    /** `fns` with rests moved, if any of them yields. */
    def run(): List[Fn] =
      val moved = fns.map { f =>
        if !yields(f.name) || skip(f.name) || !plain(f.ret) then f else f.copy(body = Walk(f.name).walk(f.body, f.ret))
      }
      moved ++ copies

    private def reaches(from: Set[String], to: String): Boolean = Core.reach(from, byName).contains(to)

    /** Whether every self-call of `f` in `e` is in tail position. */
    private def loops(f: String, e: Expr, tail: Boolean): Boolean = e match
      case Let(x, rhs, b) =>
        val last = tail && b == Ret(x)
        val here = rhs match
          case Rhs.Call(`f`, _, false) => last
          case _                       => Core.branches(rhs).forall(loops(f, _, last))
        here && loops(f, b, tail)
      case Dup(_, b)  => loops(f, b, tail)
      case Drop(_, b) => loops(f, b, tail)
      case Ret(_)     => true

    /** The rests moved within `self`, a function or a copy of one, with `left` `let`s still to add. */
    final private class Walk(self: String, left: Room = Room(maxAdded)):

      def walk(e: Expr, rt: CType): Expr = e match
        case Let(x, rhs, code) if code != Ret(x) && mayYield(rhs) =>
          val rest = Rest(x, code)
          moved(rhs, rest, rt).fold(Let(x, rhs.mapBranches(walk(_, x.ctype)), walk(code, rt)))(walk(_, rt))
        case Let(x, rhs, b) => Let(x, rhs.mapBranches(walk(_, x.ctype)), walk(b, rt))
        case Dup(x, b)      => Dup(x, walk(b, rt))
        case Drop(x, b)     => Drop(x, walk(b, rt))
        case Ret(_)         => e

      private def mayYield(rhs: Rhs): Boolean = rhs match
        case Rhs.Call(f, _, false) => yields(f)
        case _                     => Core.branches(rhs).exists(b => Core.lets(b).exists((_, r) => mayYield(r)))

      /** The value of `rhs` followed by `rest`, with `rest` moved into it, if it may be. */
      private def moved(rhs: Rhs, rest: Rest, rt: CType): Option[Expr] =
        if size(rest.code) > maxLets || !movable(rest.code, List(rest.x)) then None
        else
          rhs match
            case Rhs.Call(g, args, false) => byName.get(g).filterNot(_ => skip(g)).flatMap(into(_, args, rest, rt))
            case _                        =>
              val cases = Core.branches(rhs)
              Option.when(cases.forall(!handles(_)) &&
                left.take(cases.map(returns(_, rest.x.ctype)).sum * size(rest.code)))(
                branched(rhs, rest, rt)(followed(_, rest, rt))
              )

      private def into(g: Fn, args: List[Atom], rest: Rest, rt: CType): Option[Expr] =
        val callees = Core.callees(g.body)
        val added = size(g.body) + returns(g.body, rest.x.ctype) * size(rest.code)
        if size(g.body) > maxLets || !movable(g.body, g.params) || reaches(callees - g.name, g.name) then None
        else if !callees(g.name) then
          Option.when(left.take(added))(
            followed(renamed(g.body, g.params.map(_.name).zip(args).toMap), rest, rt)
          )
        else
          val back = Core.callees(rest.code)
          Option.when(
            !back(self) && !reaches(back, self) && loops(g.name, g.body, tail = true) && left.take(added)
          )(copied(g, args, rest, rt))

      private def copied(g: Fn, args: List[Atom], rest: Rest, rt: CType): Expr =
        val name = s"${g.name}@rest:${next()}"
        val params = g.params.map(fresh)
        val live = rest.live
        val carried = live.map(fresh)
        val own = Rest(rest.x, renamed(rest.code, live.map(_.name).zip(carried).toMap))
        val body = renamed(g.body, g.params.map(_.name).zip(params).toMap)
        val exits = followed(body, own, rt, Some((g.name, name, carried)))
        copies += Fn(name, params ++ carried, rt, Walk(name, left).walk(exits, rt))
        val out = result(rest, rt)
        Let(out, Rhs.Call(name, args ++ live, runtime = false), Ret(out))

      private def result(rest: Rest, rt: CType): Var =
        Core.result(rest.code) match
          case v: Var if v.ctype == rt => fresh(v)
          case _                       => Var(s"rest.${next()}", rt)

      private def branched(rhs: Rhs, rest: Rest, rt: CType)(f: Expr => Expr): Expr =
        val out = result(rest, rt)
        Let(out, rhs.mapBranches(f), Ret(out))

      /** `e` with `rest` at its returns. `loop`: the name of a function, that of its copy and what it takes besides. */
      private def followed(
          e: Expr,
          rest: Rest,
          rt: CType,
          loop: Option[(String, String, List[Var])] = None
      ): Expr = e match
        case _ if Aborts.fails(e)            => e
        case Ret(a) if dead(a, rest.x.ctype) => e
        case Ret(a)                          =>
          val x = fresh(rest.x)
          Let(x, Rhs.Move(a), renamed(rest.code, Map(rest.x.name -> x)))
        case LastBranch(rhs) =>
          branched(rhs, rest, rt)(followed(_, rest, rt, loop))
        case Let(y, Rhs.Call(g, args, false), Ret(r)) if r == y && loop.exists(_._1 == g) =>
          val out = result(rest, rt)
          Let(out, Rhs.Call(loop.get._2, args ++ loop.get._3, runtime = false), Ret(out))
        case Let(y, rhs, b) => Let(y, rhs, followed(b, rest, rt, loop))
        case Dup(x, b)      => Dup(x, followed(b, rest, rt, loop))
        case Drop(x, b)     => Drop(x, followed(b, rest, rt, loop))
