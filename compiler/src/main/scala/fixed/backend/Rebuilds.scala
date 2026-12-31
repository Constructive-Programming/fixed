package fixed.backend

import fixed.backend.Atom.Var
import fixed.backend.Expr.{Let, Ret}

/** The body of a small function that builds more cells than it takes apart, in place of its call, where the caller has
  * taken one of that size apart and returns what the call gives: a cell that dies in the caller cannot be reused in another function
  * (`spec/compilation_model.md` Rule CM5.5, `spec/memory_management.md` Rule MM11.5). Whether the cell is reused, and
  * under which test, is decided afterwards as for any other code ([[Demands]]).
  *
  * @param skip     the functions left as they are, and never put elsewhere
  * @param cellSize the number of fields of the cell of a variable in a variant
  */
final private[backend] class Rebuilds(
    fns: List[Fn],
    skip: String => Boolean,
    cellSize: (Var, Int) => Option[Int],
    tracked: String => Boolean,
    onFresh: (Var, Var) => Unit
) extends YieldRests.Moving(fns, tracked, onFresh):

  /** A function goes only where its requests for clones weigh what they did (Rule CM5.4). */
  private lazy val depths = Versions.depths(fns)

  /** `fns`, less those that ran before and do no more, and the names of those with a helper in them. These get no clones
    * for exclusive cells: a test costs little beside a new cell, and a clone would copy the helper again.
    */
  def run(running: List[Fn] => Set[String]): (List[Fn], Set[String]) =
    val placed = fns.map(f => if skip(f.name) then f else f.copy(body = Walk(f.name).last(f.body, Map.empty)))
    if placed == fns then (fns, Set.empty)
    else
      val gone = running(fns) -- running(placed)
      (placed.filterNot(f => gone(f.name)), placed.zip(fns).collect { case (f, g) if f != g => f.name }.toSet)

  final private class Walk(self: String):
    private val left = YieldRests.Room(Rebuilds.maxAdded)

    /** `e`, whose value the function returns, where `open` has the size of each cell taken apart. */
    def last(e: Expr, open: Map[Var, Int]): Expr = e match
      case Let(x, Rhs.Call(g, as, false), Ret(r)) if r == x =>
        byName.get(g).filter(fits(_, open.removedAll(as.collect { case v: Var => v }).values.toSet)).fold(e) { h =>
          last(renamed(h.body, h.params.map(_.name).zip(as).toMap), open)
        }
      case Let(x, Rhs.Switch(v: Var, cases), Ret(r)) if r == x =>
        val each =
          cases.map((tag, c) => tag -> last(c, open ++ cellSize(v, tag).filter(_ > 0 && !tracked(v.name)).map(v -> _)))
        Let(x, Rhs.Switch(v, each), Ret(r))
      case Let(x, rhs, Ret(r)) if r == x => Let(x, rhs.mapBranches(last(_, open)), Ret(r))
      case Let(x, rhs, b)                => Let(x, rhs, last(b, open))
      case _                             => e

    private def fits(g: Fn, open: Set[Int]): Boolean =
      val size = Core.lets(g.body).size
      size <= Rebuilds.maxLets && !skip(g.name) && g.ret == CType.Boxed &&
      wants(g.body, open, 0) && movable(g.body, g.params) &&
      !Core.reach(Core.callees(g.body), byName - self).contains(g.name) && depths.get(g.name) == depths.get(self) &&
      left.take(size)

  /** Whether `e` makes a cell of a size in `open` on a path where it has taken fewer apart itself; `spare` of them are left. */
  private def wants(e: Expr, open: Set[Int], spare: Int): Boolean = e match
    case Let(x, Rhs.Con(_, fs), b) if x.ctype == CType.Boxed && open(fs.size) =>
      spare == 0 || wants(b, open, spare - 1)
    case Let(_, Rhs.Switch(v: Var, cases), b) =>
      cases.exists((tag, c) => wants(c, open, spare + cellSize(v, tag).count(open))) || wants(b, open, spare)
    case Let(_, rhs, b) => Core.branches(rhs).exists(wants(_, open, spare)) || wants(b, open, spare)
    case _              => false

private[backend] object Rebuilds:
  /** The most `let`s of a function put in place of its call, and of all in one function. */
  val maxLets: Int = 48
  val maxAdded: Int = 96
