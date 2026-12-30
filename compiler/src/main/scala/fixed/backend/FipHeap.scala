package fixed.backend

import fixed.diagnostics.Diagnostic

/** The heap half of the `fip` contract on the placed code (Rule MM18.1(1); the coordinator's queue, item 63): what
  * [[Frames]] made of the cells [[Memory]] classes `Frame` or `Dest(result)`. `Heap` and `Region` cells are
  * [[FipCheck]]'s, before placement. In each `fip fn` and every function it reaches, a cell of either class allocates
  * nothing only where it is bumped on a frame (`Own` in [[Frames.areas]]) or built unconditionally in the memory of a
  * consumed one. A `Dest` cell that its function returns, or stores in what it returns, is written into its caller's
  * destination: the `fip fn`'s own is its caller's, and any other is a fresh heap cell where a call does not give the
  * function its caller's own area (a destination only passed on may be the heap). A `Dest`
  * cell of which only a field, or nothing, leaves is a fresh cell like any other. A value the runtime builds (a
  * string, [[RuntimeCalls]]) is a fresh heap cell wherever it goes.
  */
object FipHeap:

  private val item = "heap allocation (Rule MM18.1(1))"

  def apply(a: Analysed, placed: Frames): List[Diagnostic] =
    FipCheck.eachFip(a, placed.fns)((fip, byName, reached) => reached.flatMap(Placed(a, placed, byName, fip, _).heap))

  /** Function `fn` of the placed code, which `fip fn` `fip` reaches. */
  final private case class Placed(a: Analysed, placed: Frames, byName: Map[String, Fn], fip: String, fn: Fn):

    def heap: List[Diagnostic] = kept(fn).map((x, why) => error(x, why)) ++ calls ++ runtime

    /** The fresh heap values the runtime builds for `fn` ([[RuntimeCalls]]): never written into a caller's frame or
      * a consumed cell, so a fresh `Heap` cell, also where `fn` returns it.
      */
    private def runtime: List[Diagnostic] =
      Core.lets(fn.body).collect {
        case (x, Rhs.Call(f, as, true)) if RuntimeCalls(f, as, x.ctype).fresh =>
          FipCheck.broken(
            a,
            fip,
            at(x),
            s"$item: ${shown(fn.name)} builds ${RuntimeCalls(f, as, x.ctype).built}"
          )
      }

    /** The `Frame` and `Dest` cells of `g` left on the heap, with why, but those it hands to its caller. */
    private def kept(g: Fn): List[(Allocation, String)] =
      val returned = FipHeap.returned(g.body)
      fresh(g).collect {
        case x if framed(x.cls) => x -> "it stays on the heap, where frame placement left it"
        case x if x.cls == LifetimeClass.Dest && !returned(x.name) =>
          x -> s"${shown(g.name)} does not return it itself, so it is a fresh heap cell, not its caller's destination"
      }

    /** The cells a callee of `fn` writes on the heap for it: those it hands to its caller, but those it writes into the
      * own area of `fn` where the call gives it.
      */
    private def calls: List[Diagnostic] =
      Core.lets(fn.body).collect {
        case (y, Rhs.Call(g, _, false)) if byName.contains(g) => (y, g)
        case (y, Rhs.Catch(g, _)) if byName.contains(g)       => (y, g)
      }.flatMap { (y, g) =>
        val onFrame = placed.area(fn.name, y.name).contains(Frames.Area.Own)
        handed(byName(g)).filterNot(x => onFrame && placed.area(g, x.name).contains(Frames.Area.Dest)).map(x =>
          FipCheck.broken(
            a,
            fip,
            at(y),
            s"$item: ${shown(fn.name)} calls ${shown(g)}, which builds ${named(x)} on the heap for it: the call writes " +
              s"into a frame only where ${shown(fn.name)} keeps the result there" +
              (if Frames.crowded(byName(g)) then s", and ${shown(g)} has fewer than six parameters, floats apart"
               else "")
          )
        )
      }

    /** The `Dest` cells `g` returns or stores in what it returns, not built in a consumed cell. */
    private def handed(g: Fn): List[Allocation] =
      val returned = FipHeap.returned(g.body)
      fresh(g).filter(x => x.cls == LifetimeClass.Dest && returned(x.name))

    /** The cells of `g` that are neither bumped on its frame nor built unconditionally in a consumed cell. */
    private def fresh(g: Fn): List[Allocation] =
      val reused = Core.lets(g.body).collect { case (x, Rhs.Reuse(_, _, _, true)) => x.name }.toSet
      a.memory.allocations.getOrElse(Regions.origin(placed.origin(g.name)), Nil).filterNot(x =>
        placed.area(g.name, x.name).contains(Frames.Area.Own) || reused(x.name)
      )

    private def error(x: Allocation, why: String) =
      FipCheck.broken(
        a,
        fip,
        x.span,
        s"$item: ${named(x)} in ${shown(fn.name)} is ${x.cls.show}; $why"
      )

    /** Where `x` is bound, else `fn`'s body, else the `fip fn`'s. */
    private def at(x: Atom.Var) = FipCheck.at(a, x, fn, fip)

    private def named(x: Allocation): String = a.described(x.name).getOrElse(s"`${x.name}`")

    private def shown(f: String): String = s"`${a.shown(placed.origin(f))}`"

  /** The variables whose value `e` returns whole: its result, a branch's result that is one, and what a cell that is
    * one holds (its fields, the values filled into its holes); not a field read out of one.
    */
  def returned(e: Expr): Set[String] =
    val lets = Core.lets(e)
    val defs = lets.map((x, rhs) => x.name -> rhs).toMap
    val holes = lets.collect { case (h, Rhs.Hole(c: Atom.Var, _, _)) => h.name -> c.name }.toMap
    val fills = lets.collect { case (_, Rhs.Fill(h: Atom.Var, v: Atom.Var)) => (holes.get(h.name), v.name) }
    def names(as: List[Atom]) = as.collect { case v: Atom.Var => v.name }
    Core.fix(names(tails(e)).toSet) { r =>
      r ++ r.flatMap(defs.get).flatMap {
        case Rhs.Move(y)                     => names(List(y))
        case Rhs.Con(_, fs)                  => names(fs)
        case Rhs.Reuse(_, _, fs, _)          => names(fs)
        case b @ (_: Rhs.If | _: Rhs.Switch) => names(Core.branches(b).flatMap(tails))
        case _                               => Nil
      } ++ fills.collect { case (Some(c), v) if r(c) => v }
    }

  private def framed(c: LifetimeClass): Boolean =
    c match
      case _: LifetimeClass.Frame => true
      case _                      => false

  /** The atoms `e` returns. */
  private[backend] def tails(e: Expr): List[Atom] =
    e match
      case Expr.Ret(a)       => List(a)
      case Expr.Let(_, _, b) => tails(b)
      case Expr.Dup(_, b)    => tails(b)
      case Expr.Drop(_, b)   => tails(b)
