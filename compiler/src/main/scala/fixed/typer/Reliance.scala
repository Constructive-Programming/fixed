package fixed.typer

import scala.collection.mutable

import fixed.ast.Trees.MethodCall
import fixed.ast.{Tree, Trees}
import fixed.core.{Context, SymbolId, Type}
import fixed.prover.{Formula, Obligation, Result}
import fixed.util.Span

/** A proof that takes a check from the code at one of `sites` and holds only once all of `code`, which may stop, has
  * returned: some of `on`, which the proof may read, found where it is asked for, by asking the prover again. `callee`:
  * the sites are names of what calls run, and the proof is of that code: that it ends, or an entry of its table.
  */
final class Relied(val sites: List[Span], val on: Seq[Span], val callee: Boolean, found: => Set[Span]):
  lazy val code: Set[Span] = found

/** The premises of a range goal at `site` that hold because code before it returned: what a call states of its result,
  * that a test or a read passed, and that arithmetic was exact. A lane that starts before that code has returned may not
  * run what a proof from them made safe (`spec/quantities.md` Rule Q5.13.a), so each such proof is kept for the backend
  * ([[RangeGoals.relied]]). What cannot stop is true of its result whether it has run or not.
  */
final private[typer] class Reliance(s: TyperState, ctx: Context, site: Span, callee: Boolean):
  private val from = mutable.Map.empty[Formula, List[Span]]

  /** The premises `hyps`, which come from `code`. */
  def on(code: Iterable[Span], hyps: Iterable[Formula]): Iterable[Formula] =
    if code.nonEmpty then hyps.foreach(h => from(h) = from.getOrElse(h, Nil) ++ code)
    hyps

  /** `whole`, a premise made of `parts`. */
  def of(whole: Formula, parts: Iterable[Formula]): Formula =
    val _ = on(parts.flatMap(from.getOrElse(_, Nil)), List(whole))
    whole

  /** The code that each premise comes from, under the names `r` gives. */
  def renamed(r: String => String): List[(Formula, List[Span])] =
    from.toList.map((h, code) => Obligation.renamed(h, r) -> code)

  /** What `ask` finds of a goal from the premises `hyps`, among them those of the calls `at` of
    * local functions ([[LocalCalls]]), kept where it is a proof and takes a premise that code before the goal gives.
    */
  def proof(hyps: Vector[Formula], at: List[LocalCall])(
      ask: Vector[Formula] => (Result, Obligation)
  ): (Result, Obligation) =
    val found = ask(hyps)
    if found._1.proved then
      val all = (from.toList ++ at.flatMap(_.after)).groupMapReduce(_._1)(_._2)(_ ++ _)
      val code = hyps.flatMap(all.getOrElse(_, Nil)).distinct.sortBy(-_.start)
      def without(out: Set[Span]) =
        s.goals.aside(ask(hyps.filterNot(all.getOrElse(_, Nil).exists(out)))._1.proved)
      keep(site :: at.map(_.at), code) {
        if without(code.toSet) then Set.empty
        else code.toSet -- code.foldLeft(Set.empty[Span])((out, c) => if without(out + c) then out + c else out)
      }
    found

  /** `left`, which the callers are to prove: they take its premises as they are. */
  def handed(left: Option[Obligation]): Option[Obligation] =
    needed(left.toList.flatMap(_.hypotheses).flatMap(from.getOrElse(_, Nil)))
    left

  /** The code at the site relies on all of `code`. */
  def needed(code: Seq[Span]): Unit = keep(List(site), code)(code.toSet)

  private def keep(sites: List[Span], code: Seq[Span])(needed: => Set[Span]): Unit =
    if code.nonEmpty then
      lazy val found = needed
      sites.groupBy(at => callee && at == site).foreach((name, at) => s.goals.relied += Relied(at, code, name, found))
      s.goals.relying ++= sites

  /** The code that has returned where `t` has a value, and may stop or has a proof that relies on such code: that in `t`,
    * and that which gave the value `t` names or is a part of.
    */
  def code(t: Tree, scope: Map[String, SymbolId]): List[Span] =
    val whole = t match
      case Trees.Ident(n, _)                             => scope.get(n).toList.flatMap(bound)
      case Trees.Ascribed(a, _, _)                       => code(a, scope)
      case m: MethodCall if m.args.isEmpty || element(m) => code(m.receiver, scope)
      case _                                             => Nil
    whole ++ s.goals.stopping(t)(Trees.subtrees(t).filter(u => s.goals.relying(u.span) || stops(u)).map(_.span))

  /** [[code]] of what a `let` binds to `id`. */
  def bound(id: SymbolId): List[Span] = s.lets.get(id).toList.flatMap(code(_, _))

  private def element(m: MethodCall): Boolean = s.memberOf(m).contains("DenseIndexed" -> "at")

  /** Whether `t` itself may stop: arithmetic, or a call of what has an effect. */
  private def stops(t: Tree): Boolean =
    import Trees.BinOperator.*
    t match
      case Trees.BinOp(op, _, _, _) => Set(Add, Sub, Mul, Div, Mod)(op)
      case Trees.UnaryOp(op, _, _)  => op == Trees.UnaryOperator.Neg
      case c: Trees.StaticCall if s.typeOf(c).exists(DataEquality.builds(s, _, c.method)) => false
      case _: Trees.Apply | _: Trees.MemberCall                                           =>
        val member = s.types.resolution(t).collect { case Resolution.CapMember(_, m) => m }
        !Ranges.run(s, t)(using s.contextOf(t).getOrElse(ctx)).map(_._1).orElse(member).exists(id =>
          s.symbols(id).info match
            case Type.ArrowType(_, _, row) => row.effects.isEmpty
            case _                         => false
        )
      case _ => false
