package fixed.typer

import fixed.prover.{Formula, IntSort, Laws, Obligation, Products, Prover, Result, Term}
import fixed.typer.GoalProof.proved
import fixed.util.Span

/** How the prover is asked for a goal at `site` that removes `effect`, over the variables `vars` and the premises `hyps`
  * of a [[RangeGoal]], which read the quotient and remainder of each of `divisions`.
  */
final private[typer] class GoalProof(
    s: TyperState,
    site: Span,
    effect: String,
    vars: List[(String, IntSort)],
    hyps: Vector[Formula],
    divisions: Map[(Term, Term), (Term, Term)]
):
  /** What the prover finds of `goal`, and the obligation it was given, or the goal alone where it has no variable. One
    * that [[settle]] does not prove is asked again with the props at the top level ([[lawful]]), then with what the
    * laws of the members it reads add, `members`: variables and premises ([[MemberLaws]]). Each is a goal of its own, so
    * an edit of a prop leaves the first as it was.
    */
  def apply(goal: Formula, members: => (Iterable[(String, IntSort)], Iterable[Formula])): (Result, Obligation) =
    Obligation.linked(vars, hyps, goal).fold((Ranges.closed(goal), Obligation(Nil, Nil, goal))) { ob =>
      val reading = effect == RangeGoal.reading
      val result = decided(ob, if reading then "reading" else "goal")(settle(reading))
      (if proved(result) then result else lawful(ob).orElse(byMembers(goal, members)).getOrElse(result), ob)
    }

  /** `ob` decided by `search`, which differs from asking for `ob` itself only where it has products. */
  private def decided(ob: Obligation, way: String)(search: (Obligation, Obligation => Result) => Result): Result =
    s.goals.decide(ob, site, effect, if Products.in(ob) then s"$way ${Products.laws}" else "")(search)

  /** One with products of variables is decided without the premises that have them, whose counterexample then says
    * nothing, and where that does not settle it, with the lemmas for products ([[Products]]). One whose own goal has
    * them takes the lemmas first, since the solver may spend its budget on a quotient it reads itself; that of a read,
    * which no message explains, takes the lemmas alone.
    */
  private def settle(reading: Boolean)(ob: Obligation, asks: Obligation => Result): Result =
    val (plain, products) = (Products.without(ob), Products.in(ob))

    /** [[Products.linear]] leaves out a premise it cannot read, so a counterexample of its result is none of `ob`. */
    lazy val linear = asks(Products.linear(ob)) match
      case Result.Refuted(_, steps, _) => Result.Open(Prover.unchecked, steps)
      case other                       => other
    if products && (reading || (plain == ob && proved(linear))) then linear
    else
      asks(plain) match
        case proved: Result.Proved                  => proved
        case refuted: Result.Refuted if plain == ob => refuted
        case _ if products                          => linear
        case open                                   => open

  /** The proof of `goal` with what the laws of the members it reads add, where they add premises. */
  private def byMembers(
      goal: Formula,
      members: (Iterable[(String, IntSort)], Iterable[Formula])
  ): Option[Result] =
    val (made, stated) = members
    Obligation.linked((vars ++ made).distinct, hyps ++ stated, goal).filter(_ => stated.nonEmpty)
      .map(decided(_, "members")((ob, asks) => asks(Products.linear(ob)))).filter(proved)

  /** The proof of `ob`, which nothing else proves, with the instances of the props at the top level that it matches
    * (`spec/properties.md` Rule P7.2.c): of all of them, else of each alone, so that a prop takes no proof from
    * another by the instances it adds. The prelude's goals have none, so that its rows do not depend on a program.
    */
  private def lawful(ob: Obligation): Option[Result] =
    val laws = if s.inPrelude then Nil else s.laws
    Option.when(laws.nonEmpty) {
      val (goal, names) = Obligation.numbered(ob)
      val written = laws.exists(_.divides)
      val named =
        for
          ((x, y), (q, r)) <- divisions.toList if written
          if List(x, y).flatMap(Obligation.names).forall(names.contains)
          if List(q, r).flatMap(Obligation.names).exists(names.contains)
          List(a, b, c, d) = List(x, y, q, r).map(Obligation.renamed(_, names.getOrElse(_, "#none"))): @unchecked
        yield (a, b) -> (c, d)
      val way = s"laws ${Products.laws} $laws ${named.map(_.toString).sorted}"
      s.goals.decide(goal, site, effect, way) { (o, asks) =>
        val read = Products.divided(o, named.toMap, written)
        (laws :: laws.filter(_ => laws.sizeIs > 1).map(List(_))).iterator
          .flatMap(Laws.applied(_, read)).map((matched, _) => asks(Products.linear(matched))).find(proved)
          .getOrElse(Result.Open(Prover.unchecked, 0))
      }
    }.filter(proved)

private[typer] object GoalProof:
  def proved(r: Result): Boolean = r match
    case _: Result.Proved => true
    case _                => false
