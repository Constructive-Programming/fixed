package fixed.typer

import fixed.CompilationUnit
import fixed.ast.{Tree, Trees}
import fixed.core.*
import fixed.prover.{Formula, Law, Laws, Premises, Products, PropStatus, Props, Term, VarType}
import fixed.util.Span

/** A prop that capability `cap` of the program states of its members (`spec/properties.md` Rule P3.1.a), as `law` where
  * a goal may take instances of it. `shown`: what the prover makes of the prop for each satisfaction of the program that
  * must uphold it. `within`: the names of what those bodies
  * may run, so that no proof in one rests on the prop. `everywhere`: a value known by a bound of `cap` upholds it, since
  * there is a satisfaction, every one does, and another package can write none.
  */
final case class MemberLaw(
    cap: SymbolId,
    prop: Span,
    law: Option[Law],
    shown: List[MemberLaw.Shown],
    within: Set[String],
    everywhere: Boolean
)

object MemberLaw:
  /** The `status` of the prop for the type `of`, by the bodies that run there, with the counterexample where it is
    * `Failed`. `at`: the satisfaction, or the `assume prop` that names the prop in it, where `assumed`.
    */
  final case class Shown(
      at: Span,
      of: Type,
      status: PropStatus,
      assumed: Boolean = false,
      broken: Option[String] = None
  ):
    def holds: Boolean = status.counts

object MemberLaws:

  /** The props of the program's capabilities among `items`, after a round that typed them to `s`: each is typed again
    * with `Self` the type of a satisfaction, whose calls take the tables of the bodies they run.
    */
  def of(s: TyperState, unit: CompilationUnit, items: List[Tree]): List[MemberLaw] =
    lazy val runs = mentions(items)
    for
      case d: Trees.CapDecl <- items
      cap <- s.symbols.scope.get(d.name).toList
      p <- Props.declaredIn(d.body)
    yield
      val law = Laws.ofMembers(unit.copy(typing = Some(s)), p, Premises.capSelf(unit.copy(typing = Some(s)), cap))
      val shown =
        for
          case t: Trees.SatisfiesDecl <- items
          c <- Merges.capOf(s, t).toList if s.members.closure(c).contains(cap.toInt)
        yield
          val of = Merges.named(s.symbols, t.typeName)
          if p.assumed then MemberLaw.Shown(t.span, of, PropStatus.Assumed)
          else
            val trust = PropTyper.assumption(s, t, c, of, d.name -> p.name)
            val (status, broken) = upholds(s, unit, at(s, p, d, cap, t), cap, t, of) match
              case (PropStatus.Open, _) if trust.nonEmpty => (PropStatus.Assumed, None)
              case decided                                => decided
            MemberLaw.Shown(trust.getOrElse(t.span), of, status, trust.nonEmpty, broken)
      val everywhere = p.assumed || shown.nonEmpty && shown.forall(_.holds) && !d.isPublic
      MemberLaw(cap, p.span, law, shown, law.fold(Set.empty)(l => reached(runs, members(l))), everywhere)

  /** The names of the functions and members that `l` calls. */
  private def members(l: Law): Set[String] =
    Laws.calls(l.body).map(_.fn.takeWhile(_ != '[').split('.').last).toSet

  /** The prop `p` of `d`, the capability `cap`, for the satisfaction `t`: each value parameter that `p` names is what the
    * clause of `t` gives for it, itself or through `extends` (`One satisfies Fix of (3, u8)`).
    */
  private def at(s: TyperState, p: Trees.PropDecl, d: Trees.CapDecl, cap: SymbolId, t: Trees.SatisfiesDecl) =
    val clause = Declarations.clauseOf(s.symbols, t, Nil)._2.toList
    val known = clause.flatMap(Members.ancestors(s.symbols, _)).collect { case Type.CapRef(c, args, _) =>
      s.symbols.membersOf(c).filter(_.kind == SymKind.ValueParam).map(_.id).toList
        .zip(args.collect { case Type.ValueArg(v) => v })
    }.flatten.toMap
    def value(v: SymbolicTerm): Option[Tree] = v match
      case SymbolicTerm.LitInt(n) if n < 0 =>
        Some(Trees.UnaryOp(Trees.UnaryOperator.Neg, Trees.IntLit(-n, t.span), t.span))
      case SymbolicTerm.LitInt(n)   => Some(Trees.IntLit(n, t.span))
      case SymbolicTerm.LitBool(b)  => Some(Trees.BoolLit(b, t.span))
      case SymbolicTerm.BoundVar(q) => known.get(q).flatMap(value)
      case _                        => None
    val named = NameUses.free(p.body)
    val equal = s.symbols.membersOf(cap).filter(q => q.kind == SymKind.ValueParam && named(q.name)).toList.flatMap(q =>
      value(SymbolicTerm.BoundVar(q.id)).map(v =>
        q.name -> Trees.BinOp(Trees.BinOperator.Eq, Trees.Ident(q.name, p.span), v, p.span)
      )
    ).toMap
    val params = (d.valueParams ++ d.ofParams).collect { case f: Trees.FnParam if equal.contains(f.name) => f }
    if params.isEmpty then p
    else
      val all = equal.values.reduce(Trees.BinOp(Trees.BinOperator.And, _, _, p.span))
      p.copy(body = Trees.ForallExpr(params, Some(all), p.body, p.span))

  /** What the prover makes of prop `p` of `cap` for the type `of` of the satisfaction `t`: as a range goal, else as a prop
    * over the bodies that the type gives; with the counterexample where it refutes it.
    */
  private def upholds(
      s: TyperState,
      unit: CompilationUnit,
      p: Trees.PropDecl,
      cap: SymbolId,
      t: Trees.SatisfiesDecl,
      of: Type
  ): (PropStatus, Option[String]) =
    val own = p.copy(body = copied(p.body))
    val typed = PropTyper.upheld(s.copy(diags = Nil, errors = 0), own, cap, t.typeName)
    if typed.errors > 0 then (PropStatus.Open, None)
    else if holds(typed, own.body) then (PropStatus.Proved, None)
    else Props.shows(unit.copy(typing = Some(typed)), own, of)

  private def holds(s: TyperState, t: Tree): Boolean = t match
    case f: Trees.ForallExpr                         => holds(s, f.body)
    case i: Trees.Implies                            => holds(s, i.consequent)
    case Trees.BinOp(Trees.BinOperator.And, a, b, _) => holds(s, a) && holds(s, b)
    case _                                           =>
      s.contextOf(t).exists(ctx => RangeGoal(s, ctx, None, t.span, branches = true).holds(t))

  /** `t` with nodes of its own, since the types of a tree are recorded by its identity. */
  private def copied(t: Tree): Tree = t match
    case Trees.Ident(n, at)                    => Trees.Ident(n, at)
    case Trees.IntLit(v, at)                   => Trees.IntLit(v, at)
    case Trees.BoolLit(v, at)                  => Trees.BoolLit(v, at)
    case c: Trees.StaticCall if c.args.isEmpty => c.copy(span = c.span)
    case other                                 => Trees.mapChildren(other)(copied)

  /** For the name of each function and member the program writes, the names that its bodies mention; an operator may run
    * any member of an order.
    */
  private[typer] def mentions(items: List[Tree]): Map[String, Set[String]] =
    items.flatMap(Trees.subtrees).collect { case f: Trees.FnLike =>
      f.name -> f.body.toList.flatMap(Trees.subtrees).flatMap {
        case Trees.Ident(n, _)   => List(n)
        case m: Trees.MemberCall => List(m.method)
        case _: Trees.BinOp      => MemberTables.ladder.map(_._2)
        case _                   => Nil
      }.toSet
    }.groupMapReduce(_._1)(_._2)(_ ++ _)

  @annotation.tailrec
  private[typer] def reached(runs: Map[String, Set[String]], from: Set[String]): Set[String] =
    val more = from ++ from.flatMap(runs.getOrElse(_, Set.empty))
    if more == from then from else reached(runs, more)

  /** Call `t` of a member of which a goal in `ctx` may take a law, as the laws write it, with those laws: of a type that
    * upholds them, or of a bound where every satisfaction of the program does.
    */
  private[typer] def application(s: TyperState, ctx: Context, t: Tree)(arg: Tree => Term): Option[(Term, List[Law])] =
    t match
      case c: Trees.StaticCall if s.known.laws.nonEmpty => s.types.qualified(c).flatMap(application(s, ctx, _)(arg))
      case m: Trees.MethodCall if s.known.laws.nonEmpty =>
        for
          case Resolution.CapMember(_, member) <- s.types.resolution(m)
          on <- s.typeOf(m.receiver)
          id = s.symbols(s.members.identity(member))
          name = s"${s.symbols(id.owner).name}.${id.name}"
          caller = s.symbols(ctx.caller).name.split('.').last
          laws = s.known.laws.filter(l => !l.within(caller) && upheld(s, l, on)).flatMap(_.law)
            .filter(l => Laws.calls(l.body).exists(_.fn == s"Self.$name"))
          if laws.nonEmpty
        yield
          val owner = s.symbols.render(on)
          val at = Term.App(s"$owner.$name", (m.receiver :: m.args.toList.flatten).map(arg), None)
          at -> laws.map(l =>
            l.copy(body = Laws.renamed(l.body, f => if f.startsWith("Self.") then s"$owner.${f.drop(5)}" else f))
          )
      case _ => None

  private def upheld(s: TyperState, l: MemberLaw, on: Type): Boolean = Merges.satisfier(s, on) match
    case Some(t) =>
      val at = l.shown.filter(_.of == t)
      at.nonEmpty && at.forall(_.holds)
    case None => l.everywhere && PropTyper.capsOf(s, on).exists(s.members.closure(_).contains(l.cap.toInt))

/** The calls of members with laws that a goal in `ctx` reads, each as the laws write it, with its value. */
final private[typer] class MemberCalls(s: TyperState, ctx: Context):
  private val read = scala.collection.mutable.LinkedHashMap.empty[Term, (Term, List[Law])]

  /** The value of the call `t`: the one it had where the goal read it before, since a prop names only members without
    * an effect, else what `made` gives.
    */
  def valued(t: Tree)(arg: Tree => Term)(made: => Option[Term]): Option[Term] =
    MemberLaws.application(s, ctx, t)(arg).fold(made) { (k, laws) =>
      read.get(k).map(_._1).orElse(made.map { v =>
        read(k) = (v, laws)
        v
      })
    }

  private def unranged(a: Term.App): Term = Term.App(a.fn, a.args)

  /** What the laws of the calls read so far say of the values these have; the size of a value with a name is the
    * variable of `sizes` for it, and another call that the goal does not read is any value of its type.
    */
  def instances(sizes: String => Boolean): (List[(String, VarType)], List[Formula]) =
    val found = Laws.matching(read.values.flatMap(_._2).toList.distinct, read.keys.toList).map(_._2)
    val others = found.flatMap(Laws.calls).collect { case a @ Term.App(_, _, Some(t: VarType)) =>
      unranged(a) -> t
    }.distinct
      .filterNot((a, _) => read.contains(a)).zipWithIndex.map { case ((a, vt), i) => a -> (s"#law$i", vt) }.toMap
    def size(a: Term.App) = a.args match
      case List(Term.Var(n)) if a.fn.contains(".Sized.size") => Some(s"$n.${Ranges.sizeOf}").filter(sizes)
      case _                                                 => None
    def value(t: Term): Term = Products.mapped(t) {
      case a: Term.App =>
        val named = size(a).orElse(others.get(unranged(a)).map(_._1)).map(Term.Var(_))
        read.get(unranged(a)).map(_._1).orElse(named).getOrElse(a)
    }
    (others.values.toList, found.map(Products.replaced(_, value)).filter(Laws.calls(_).isEmpty))
