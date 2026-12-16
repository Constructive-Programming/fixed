package fixed.backend

import fixed.util.Diagnostic

/** The callers' half of the `fip` contract (Rule MM18.3; the owner's ruling on item 62-2, item 70): a `fip fn` owns
  * its parameters ([[Consume]]), and no caller, `fip` or not, duplicates a value to hand it to one. In the
  * reference-counted code of the whole program, a `dup` belongs to the next use that consumes the value; where that
  * use is an argument of a call of a `fip fn`, the program is refused at the call: the caller still holds the value
  * after it (it uses it again, borrows it, or read it out of a cell that stays).
  */
object FipCalls:

  /** The refusals in the reference-counted code `fns`, whose functions borrow the parameters `lent` says. */
  def apply(a: Analysed, fns: List[Fn], lent: String => Set[Int]): List[Diagnostic] =
    val callees = Map.from(fns.map(f => (f.name, f)))
    fns.flatMap(f => Caller(a, f, callees, lent).calls(f.body, Set.empty)._1).distinct

  final private case class Caller(a: Analysed, f: Fn, byName: Map[String, Fn], lent: String => Set[Int]):

    /** The calls of `e` that consume a value duplicated for them, and whether `e` returns one; `pending`: the values
      * duplicated, not yet consumed. A branch that returns one makes the variable its result is bound to one.
      */
    def calls(e: Expr, pending: Set[Atom.Var]): (List[Diagnostic], Boolean) =
      e match
        case Expr.Dup(v, b)      => calls(b, pending + v)
        case Expr.Drop(_, b)     => calls(b, pending)
        case Expr.Ret(r)         => (Nil, Core.countedVar(r).exists(pending))
        case Expr.Let(x, rhs, b) =>
          val here = rhs match
            case Rhs.Call(g, as, false) if Consume.fip(a, g) =>
              owned(g, as).collect { case v: Atom.Var if pending(v) => refused(x, g, v) }
            case _ => Nil
          val branches = Core.branches(rhs).map(calls(_, pending))
          val joined = if branches.exists(_._2) then Set(x) else Set.empty[Atom.Var]
          val (rest, returned) = calls(b, pending -- consumed(rhs) ++ joined)
          (here ++ branches.flatMap(_._1) ++ rest, returned)

    /** The counted values `rhs` consumes: not a field read, a `match`, an accessor's read or a borrowed argument. */
    private def consumed(rhs: Rhs): Set[Atom.Var] =
      rhs match
        case _: Rhs.Field | _: Rhs.Switch                 => Set.empty
        case Rhs.Call(Accessors.openGet, _ :: rest, true) => rest.flatMap(Core.countedVar).toSet
        case Rhs.Call(g, as, false)                       =>
          as.zipWithIndex.collect { case (v: Atom.Var, i) if v.ctype.counted && !lent(g)(i) => v }.toSet
        case other => Core.atoms(other).flatMap(Core.countedVar).toSet

    /** The arguments of a call of `fip fn` `g` that it owns as values: not the closure a nested one's direct copy
      * receives, whose duplication by a caller is that closure holding captures, which the check refuses in `g` itself
      * (`drops its closure, which holds what it captures`).
      */
    private def owned(g: String, as: List[Atom]): List[Atom] =
      val closure =
        Option.when(
          a.nested.contains(Steps.origin(g))
        )(a.fns.find(_.name == Regions.origin(g)).flatMap(_.params.headOption))
      as.zip(byName.get(g).fold(Nil)(_.params)).collect { case (v, p) if !closure.flatten.contains(p) => v }

    private def refused(at: Atom.Var, g: String, v: Atom.Var): Diagnostic =
      val caller = if f.name.startsWith("handle.") then "the subject of a `handle`" else s"`${a.shown(f.name)}`"
      val held = FipCheck.value(a, v)
      val why =
        if borrowed(v) then
          s"$caller only borrows $held (a caller of $caller keeps it), so it cannot give it to `${a.shown(g)}`, " +
            "which owns it"
        else
          val comma = if held.contains(", ") then "," else ""
          s"$caller still holds $held$comma after it gives it to `${a.shown(g)}`, which owns it"
      FipCheck.broken(
        a,
        g,
        FipCheck.at(a, at, f, g),
        s"duplication at a call (Rule MM18.3): $why; a `fip fn` takes no duplicate: give it a value used here for the " +
          "last time"
      )

    /** The values `f` borrows: its borrowed parameters and what it reads out of them ([[Rc.lentFields]]). */
    private lazy val borrowed: Set[Atom.Var] =
      Rc.lentFields(f.body, f.params.zipWithIndex.collect { case (p, i) if lent(f.name)(i) => p }.toSet)
