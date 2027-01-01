package fixed.backend

import java.util.concurrent.atomic.AtomicInteger

import scala.collection.mutable
import scala.util.boundary
import scala.util.boundary.break

import fixed.backend.Atom.Var
import fixed.backend.Expr.*

/** A `fold` of linear data whose cells the same function has just made, unfolded: the loops that [[Generated]] builds for
  * it become the calls of its callbacks, in the order of the loops (`spec/type_system.md` Rule 7.4.b.3), with neither the
  * cells nor the reversed copy of a shared list (`spec/compilation_model.md` Rule CM5.5). The call may be in a function
  * that is given the cells. Only the choice of a branch and the reading of a field are done here, so what is left runs in
  * the order it had. A call that would keep one of its cells, or a loop, is left whole.
  *
  * @param folds whether a function is one of the two loops of a derived `fold`
  */
final private[backend] class Spines(
    fns: List[Fn],
    tracked: String => Boolean,
    onFresh: (Var, Var) => Unit,
    folds: String => Boolean,
    skip: String => Boolean
) extends YieldRests.Moving(fns, tracked, onFresh, 's'):

  /** The variants and fields of the cells in sight, by variable. */
  private type Cells = Map[String, Rhs.Con]

  /** Whether the code of a function may take the place of a call. */
  private val fitting = mutable.Map.empty[String, Boolean]

  def run(running: List[Fn] => Set[String]): List[Fn] =
    val now = fns.map(f => if skip(f.name) then f else Walk(f).done)
    if now.corresponds(fns)(_ eq _) then fns else needed(now, running)

  private def fits(f: Fn): Boolean = fitting.getOrElseUpdate(
    f.name, {
      val vars = f.params ++ Core.lets(f.body).map(_._1)
      !skip(f.name) && vars.sizeIs <= YieldRests.maxLets && vars.forall(v => YieldRests.plain(v.ctype)) &&
      movable(f.body, f.params)
    }
  )

  /** `e` without the cells that nothing reads. `used`: what the code after `e` reads, and then what `e` does. */
  private def swept(e: Expr, used: mutable.Set[String]): Expr = e match
    case Let(x, rhs, b) =>
      val after = swept(b, used)
      rhs match
        case _: Rhs.Con if x.ctype == CType.Boxed && !used(x.name) && !tracked(x.name) => after
        case _                                                                         =>
          used ++= Core.atoms(rhs).flatMap(Core.vars).map(_.name)
          Let(x, rhs.mapBranches(swept(_, used)), after)
    case _ =>
      used ++= e.freeVars.map(_.name)
      e

  /** `code`, with `rest` of what it returns in place of the return, or as it is from where it always fails. */
  private def followed(code: Expr, rest: Atom => Expr): Expr = code match
    case _ if Aborts.fails(code) => code
    case Let(x, rhs, b)          => Let(x, rhs, followed(b, rest))
    case Ret(a)                  => rest(a)
    case _                       => code

  final private class Walk(f: Fn):
    private val room = YieldRests.Room(YieldRests.maxAdded)

    /** How many loops are unfolded in the code so far. */
    private val unfolded = AtomicInteger()

    /** The cells with a field that is written later. */
    private val holed = Core.lets(f.body).collect { case (_, Rhs.Hole(v: Var, _, _)) => v.name }.toSet

    def done: Fn =
      val body = walk(f.body, Map.empty)
      if body == f.body then f else f.copy(body = swept(body, mutable.Set.empty))

    private def walk(e: Expr, cells: Cells): Expr = e match
      case Let(x, c: Rhs.Call, b) =>
        inside(c, x.ctype, cells).fold(Let(x, c, walk(b, cells))) { code =>
          followed(code, a => Let(x, Rhs.Move(a), walk(Needs.instead(b, x, code), cells)))
        }
      case Let(x, c: Rhs.Con, b) if x.ctype == CType.Boxed && !holed(x.name) && !tracked(x.name) =>
        Let(x, c, walk(b, cells.updated(x.name, c)))
      case Let(x, rhs, b) => Let(x, rhs.mapBranches(walk(_, cells)), walk(b, cells))
      case _              => e

    /** The code of `c`, which gives a `t`, if it unfolds a loop and has no use for the cells that `c` is given. */
    private def inside(c: Rhs.Call, t: CType, cells: Cells): Option[Expr] =
      val seen = c.args.flatMap(Core.vars).map(_.name).filter(cells.contains)
      if c.runtime || seen.isEmpty then None
      else
        val before = unfolded.get
        val used = mutable.Set.empty[String]
        val code = byName.get(c.fn).filter(fits).flatMap { g =>
          val sub = g.params.map(_.name).zip(c.args).toMap
          boundary(Some(swept(Needs.copied(named => Copy(named).read(g.body, sub, cells)), used)))
        }.filter(e => Core.result(e).tpe == t && !seen.exists(used))
          .filter(_ => folds(c.fn) || unfolded.get > before)
        unfolded.set(if code.isEmpty then before else unfolded.get + 1)
        code

    /** A copy of the code of a function. `named` is told each `let` and its new name. */
    final private class Copy(named: (Var, Var) => Unit)(using boundary.Label[Option[Expr]]):

      private def spend(): Unit = if !room.take(1) then break(None)

      /** `e` with `sub` for its variables, less what the `cells` answer. */
      def read(e: Expr, sub: Map[String, Atom], cells: Cells): Expr =
        def atom(a: Atom): Atom = instead(a, sub)
        def known(a: Atom): Option[(Var, Rhs.Con)] = atom(a) match
          case v: Var => cells.get(v.name).map(v -> _)
          case _      => None
        def let(x: Var, rhs: Rhs, b: Expr): Expr =
          spend()
          val to = fresh(x)
          named(x, to)
          val more = rhs match
            case c: Rhs.Con if x.ctype == CType.Boxed => cells.updated(to.name, c)
            case _                                    => cells
          Let(to, rhs, read(b, sub.updated(x.name, to), more))
        def is(x: Var, b: Expr)(a: Atom): Expr =
          if YieldRests.dead(a, x.ctype) then Ret(a) else read(b, sub.updated(x.name, a), cells)
        def spliced(x: Var, code: Expr, b: Expr): Expr = followed(code, is(x, Needs.instead(b, x, code)))
        e match
          case Ret(a)                                       => Ret(atom(a))
          case Let(x, Rhs.Move(a), b) if a.tpe == x.ctype   => is(x, b)(atom(a))
          case Let(x, f @ Rhs.Field(o, slot, Past.none), b) =>
            known(o).flatMap((v, c) => Layout.of(v, c.fields, slot)).filter(_.tpe == x.ctype)
              .fold(let(x, f.mapAtoms(atom), b))(is(x, b))
          case Let(x, s @ Rhs.Switch(o, cases), b) =>
            known(o).filter(_ => cases.nonEmpty).fold(let(x, s.mapAtoms(atom).mapBranches(read(_, sub, cells)), b)) {
              (_, c) =>
                spliced(x, read(cases.find(_._1 == c.tag).getOrElse(cases.last)._2, sub, cells), b)
            }
          case Let(x, c: Rhs.Call, b) =>
            spend()
            val as = c.args.map(atom)
            inside(c.copy(args = as), x.ctype, cells) match
              case Some(code)          => spliced(x, code, b)
              case None if folds(c.fn) => break(None)
              case None                => let(x, c.copy(args = as), b)
          case Let(x, rhs, b) => let(x, rhs.mapAtoms(atom).mapBranches(read(_, sub, cells)), b)
          case _              => break(None)
