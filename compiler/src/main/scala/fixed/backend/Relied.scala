package fixed.backend

import fixed.backend.Atom.Var
import fixed.backend.Expr.Let
import fixed.backend.Relied.{After, calls, stands}
import fixed.core.Type

/** What a call relies on that its arguments do not show (`spec/quantities.md` Rule Q5.13.a). The proof of an argument may
  * use what an earlier call states of its result, and then the source of the argument reads that result, directly or in a
  * data value whose invariant it proves. [[ScalarReplace]] and [[FlatValues]] remove such a read: of `let x = f(i)`, `let p = P.P(i, x)`,
  * `g(p.i)` it leaves `g(i)`, and nothing tells [[Forks]] that `g` may not start before `f` has returned. So a note before
  * each call names the results it reads ([[noted]]), and once the pass is done a mark stays before a call that no longer
  * reads them all ([[marked]]). A step that can fail has a note too, since a side runs it first whether it needs its value
  * or not. [[Consume]] removes the arguments that a callee does not use, with a mark too ([[Relied.dropping]]).
  */
private[backend] trait Relied:
  this: Lower =>

  /** `from`: the results of calls that a variable is computed from; `plain`: the fields of the cells built whose fields
    * state nothing of each other.
    */
  final private class Reads(from: Map[Var, Set[Var]], plain: Map[Atom, List[Atom]], source: Rhs => Boolean):
    private def of(vs: Iterable[Var]): Set[Var] = vs.flatMap(from.getOrElse(_, Set.empty)).toSet

    /** The results that `rhs` reads, and those of the calls in its branches. A branch for another variant than the cell's
      * never runs, and may read a field that the cell does not have.
      */
    def apply(rhs: Rhs): Set[Var] =
      rhs match
        case Rhs.Field(o: Var, slot, _) if plain.contains(o) =>
          of(Layout.of(o, plain(o), slot).toList.flatMap(Core.vars))
        case _ =>
          val inner = Core.branches(rhs)
          of(Core.atoms(rhs).flatMap(Core.vars) ++ inner.flatMap(_.freeVars)) ++
            inner.flatMap(Core.lets).collect { case (x, r) if source(r) => x }

    private def after(x: Var, rhs: Rhs): Reads =
      val cell = rhs match
        case Rhs.Con(_, fs) if (x.ctype.boxed || x.ctype.flat || isOpen(x.ctype)) && plainly(x) => Some(x -> fs)
        case _                                                                                  => None
      Reads(from.updated(x, apply(rhs) ++ Option.when(source(rhs))(x)), plain ++ cell, source)

    /** `x` bound to `rhs` before `b`, with `go` applied to the branches and to `b`. */
    def let(x: Var, rhs: Rhs, b: Expr)(go: (Expr, Reads) => Expr): Expr =
      val inner = rhs.mapBranches(go(_, this))
      Let(x, inner, go(b, after(x, inner)))

  /** Whether the fields of the cell `x` state nothing of each other: a tuple's, or those of a data type without props
    * and refined fields.
    */
  private def plainly(x: Var): Boolean =
    types.get(x.name).exists {
      case _: Type.TupleType  => true
      case Type.TypeRef(d, _) =>
        !unit.typing.exists(_.invariants.contains(d)) &&
        symbols.variantsOf(d).flatMap(v => symbols.fieldsOf(v.id)).forall(f => symbols.refinementsOf(f.id).isEmpty)
      case _ => false
    }

  /** `e` with a note before each call and each step that can fail; `readers`: the functions whose calls may go, so a note
    * names no result of theirs.
    */
  private[backend] def noted(e: Expr, readers: Map[String, Fn]): Expr =
    def source(rhs: Rhs) =
      calls(rhs) &&
        (rhs match
          case Rhs.Call(g, _, _) => !readers.contains(g)
          case _                 => true)
    def go(e: Expr, reads: Reads): Expr =
      e match
        case Let(x, rhs, b) =>
          noting(if stands(rhs) then reads(rhs).toList.sortBy(_.name) else Nil)(reads.let(x, rhs, b)(go))
        case _ => e
    go(e, Reads(Map.empty, Map.empty, source))

  private def noting(read: List[Atom])(e: Expr): Expr =
    if read.isEmpty then e else Let(fresh(After, CType.Unit), Rhs.Call(After, read, runtime = true), e)

  /** `e`, put in place of a call that has a note of `read`, with that note before each step of it that needs one: what the
    * call takes may prove any of them.
    */
  private[backend] def renoted(e: Expr, read: List[Atom]): Expr =
    e match
      case Let(x, rhs, b) => noting(if stands(rhs) then read else Nil)(Let(x, rhs, renoted(b, read)))
      case _              => e

  /** `e` with a mark for each note whose call or step no longer reads all that it names, and without the others: what a
    * note inside a branch names is not read there.
    */
  private[backend] def marked(e: Expr): Expr =
    def go(e: Expr, reads: Reads): Expr =
      e match
        case Let(x, Rhs.Call(After, was, true), b) =>
          val rest = go(b, reads)
          val now = rest match
            case Let(_, rhs, _) => reads(rhs)
            case _              => Set.empty[Var]
          if was.flatMap(Core.vars).forall(now) then rest else Let(x, Rhs.Move(Atom.UnitC), rest)
        case Let(x, rhs, b) => reads.let(x, rhs, b)(go)
        case _              => e
    go(e, Reads(Map.empty, Map.empty, calls))

private[backend] object Relied:

  /** The name of a note and a mark, which no name of a program is. */
  private val After = "fx#after"

  /** The results that the note `rhs` names. */
  def note(rhs: Rhs): Option[List[Atom]] =
    rhs match
      case Rhs.Call(After, read, true) => Some(read)
      case _                           => None

  /** `e`, code of `self`, with a mark before each call from which `drop` takes its only sign that it comes after a call
    * of `self`, or one that follows such a call: an argument that the callee takes only for what its type states.
    */
  def dropping(e: Expr, self: String, drop: (String, List[Atom]) => List[Atom]): Expr =
    def go(e: Expr, after: Set[Atom]): Expr =
      e match
        case Let(x, rhs, b) =>
          val reads = Core.atoms(rhs).exists(after)
          val (late, lost) = rhs match
            case Rhs.Call(g, as, false) => (g == self || after.nonEmpty, reads && !drop(g, as).exists(after))
            case _                      => (reads, false)
          val rest = Let(x, rhs.mapBranches(go(_, after)), go(b, if late then after + x else after))
          if lost then Let(Var(s"$After.${x.name}", CType.Unit), Rhs.Move(Atom.UnitC), rest) else rest
        case Expr.Dup(x, b)  => Expr.Dup(x, go(b, after))
        case Expr.Drop(x, b) => Expr.Drop(x, go(b, after))
        case Expr.Ret(_)     => e
    go(e, Set.empty)

  /** Whether the call after `x` relies on an earlier one that it does not read. */
  def mark(x: Var): Boolean = x.name.startsWith(After)

  /** Whether `rhs` is a call, or a step that a side may repeat though no argument of its call needs it: it can fail, or has
    * a call inside.
    */
  private def stands(rhs: Rhs): Boolean =
    calls(rhs) || Between.checks(rhs) || Between.quits(rhs) ||
      Core.branches(rhs).exists(Core.lets(_).exists((_, r) => calls(r)))

  private def calls(rhs: Rhs): Boolean =
    rhs match
      case Rhs.Call(_, _, runtime)               => !runtime
      case _: Rhs.CallClosure | _: Rhs.CallTable => true
      case _                                     => false
