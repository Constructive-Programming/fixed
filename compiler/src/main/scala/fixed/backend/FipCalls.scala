package fixed.backend

import fixed.util.Diagnostic

/** The callers' half of the `fip` contract (Rule MM18.3; the owner's ruling on item 62-2, item 70): a `fip fn` owns
  * its parameters ([[Consume]]), and no caller, `fip` or not, duplicates a value to hand it to one. In the
  * reference-counted code of the whole program, a `dup` belongs to the next use that consumes the value; where that
  * use is an argument of a call of a `fip fn`, the program is refused at the call: the caller still holds the value
  * after it (it uses it again, borrows it, or read it out of a cell that stays). A call that cannot give a `fip fn`
  * exclusively a value it reuses in place ([[Versions.unowned]]) is refused too: a `fip fn` has no shared entry that
  * copies. Only code `main` or a `fip fn` reaches is read: a version nothing calls refuses nothing.
  */
object FipCalls:

  /** The refusals in the reference-counted code of `p`. */
  def apply(p: Lending.Prepared): List[Diagnostic] =
    callers(p.a, p).flatMap(c => c.calls(c.f.body, Set.empty)._1 ++ FipValues(c.a, c.f, c.caller)).distinct

  /** The calls of a `fip fn` the refusals of a duplication are at, as (caller, the call's variable, callee): where
    * a borrowing copy of the callee ([[Lending]]) would take the value with no `dup`.
    */
  def kept(p: Lending.Prepared): Set[(String, String, String)] =
    callers(p.a, p).flatMap { c =>
      val _ = c.calls(c.f.body, Set.empty)
      c.duplicated
    }.toSet

  /** The refusals, judged for the `fip fn`s of `a`, in the functions `root` reaches: whether a borrowing copy is free. */
  def within(a: Analysed, p: Lending.Prepared, root: String): List[Diagnostic] =
    val reached = Core.reach(Set(root), Map.from(p.counted.map(f => (f.name, f))))
    callers(a, p).filter(c => reached(c.f.name)).flatMap(c => c.calls(c.f.body, Set.empty)._1)

  private def callers(a: Analysed, p: Lending.Prepared) =
    val callees = Map.from(p.counted.map(f => (f.name, f)))
    val run = Core.reach(a.fips.keySet.toSet + "main", callees)
    p.counted.filter(f => run(f.name)).map(f => Caller(a, f, callees, p.lent, p.version(f.name)))

  final private case class Caller(a: Analysed, f: Fn, byName: Map[String, Fn], lent: String => Set[Int], of: String):

    /** The calls [[calls]] refused for a duplication, as (caller, the call's variable, callee). */
    val duplicated = scala.collection.mutable.ListBuffer.empty[(String, String, String)]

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
              owned(g, as).collect {
                case v: Atom.Var if a.unowned((of, v.name)) => shared(x, g, v, pending(v))
                case v: Atom.Var if pending(v)              =>
                  duplicated += ((f.name, x.name, g))
                  refused(x, g, v)
              }
            case _ => Nil
          val branches = Core.branches(rhs).map(calls(_, pending))
          val joined = if branches.exists(_._2) then Set(x) else Set.empty[Atom.Var]
          val (rest, returned) = calls(b, pending -- consumed(rhs) ++ joined)
          (here ++ branches.flatMap(_._1) ++ rest, returned)

    /** The counted values `rhs` consumes: not a field read, a `match`, an accessor's read or a borrowed argument. */
    private def consumed(rhs: Rhs): Set[Atom.Var] =
      rhs match
        case _: Rhs.Field | _: Rhs.Switch                    => Set.empty
        case Rhs.Call(Accessors.openGet, _ :: rest, true)    => rest.flatMap(Core.countedVar).toSet
        case Rhs.Call(f, _, true) if RuntimeCalls.borrows(f) => Set.empty
        case Rhs.Call(g, as, false)                          =>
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
      val why = if borrowed(v) then only(v, g, reuses = false) else s"${still(v, g)}, which owns it"
      broken(
        at,
        g,
        s"duplication at a call (Rule MM18.3): $why; a `fip fn` takes no duplicate: give it a value used here " +
          "for the last time"
      )

    /** `E110` for a call that cannot give `fip fn` `g` exclusively a value it reuses in place: `g` takes no copy. */
    private def shared(at: Atom.Var, g: String, v: Atom.Var, kept: Boolean): Diagnostic =
      val why =
        if borrowed(v) then only(v, g, reuses = true)
        else if kept then s"${still(v, g)}, which reuses it in place"
        else s"$caller gives ${held(v)} to `${a.shown(g)}`, which reuses it in place, but does not hold it alone"
      broken(
        at,
        g,
        s"shared value at a call (Rule MM18.3): $why; a `fip fn` takes no copy: give it a value nothing " +
          "else holds"
      )

    def caller: String =
      if f.name.startsWith("handle.") then "the subject of a `handle`"
      else if Forks.lane(f.name) then "a lane of a `par`"
      else s"`${a.shown(Steps.origin(f.instance))}`"

    private def only(v: Atom.Var, g: String, reuses: Boolean) =
      s"$caller only borrows ${FipCheck.value(a, v)} (a caller of $caller keeps it), so it cannot give it to " +
        s"`${a.shown(g)}`, which ${if reuses then "reuses it in place" else "owns it"}"

    private def still(v: Atom.Var, g: String) = s"$caller still holds ${held(v)} after it gives it to `${a.shown(g)}`"

    /** `v` as a message names it, with a comma after its type where one follows. */
    private def held(v: Atom.Var) =
      val named = FipCheck.value(a, v)
      if named.contains(", ") then s"$named," else named

    private def broken(at: Atom.Var, g: String, what: String) = FipCheck.broken(a, g, FipCheck.at(a, at, f, g), what)

    /** The values `f` borrows: its borrowed parameters and what it reads out of them ([[Rc.lentFields]]). */
    private lazy val borrowed: Set[Atom.Var] =
      Rc.lentFields(f.body, f.params.zipWithIndex.collect { case (p, i) if lent(f.name)(i) => p }.toSet)
