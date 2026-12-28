package fixed.typer

import fixed.prover.{Formula, Laws, Obligation, Products, Prover, Result, Term, VarType}
import fixed.util.Span

/** How the prover is asked for a goal at `site` that removes `effect`, over the variables `vars` and the premises `hyps`
  * of a [[RangeGoal]], which read the quotient and remainder of each of `divisions`.
  */
final private[typer] class GoalProof(
    s: TyperState,
    site: Span,
    effect: String,
    vars: List[(String, VarType)],
    hyps: Vector[Formula],
    divisions: Map[(Term, Term), (Term, Term)]
):
  private def asked(ob: Obligation) = s.goals.decide(ob, site, effect)

  /** What the prover finds of `goal`, and the obligation it was given, or the goal alone where it has no variable. One
    * with products of variables is decided without the premises that have them, whose counterexample then says nothing,
    * and where that does not settle it, with the lemmas for products ([[Products]]). One whose own goal has them takes
    * the lemmas first, since the solver may spend its budget on a quotient it reads itself; that of a read, which no
    * message explains, takes the lemmas alone. `members`: the variables and premises that the laws of the members it
    * reads add ([[MemberLaws]]).
    */
  def apply(goal: Formula, members: => (Iterable[(String, VarType)], Iterable[Formula])): (Result, Obligation) =
    Obligation.linked(vars, hyps, goal).fold((Ranges.closed(goal), Obligation(Nil, Nil, goal))) { ob =>
      val (plain, products) = (Products.without(ob), Products.in(ob))

      /** [[Products.linear]] leaves out a premise it cannot read, so a counterexample of its result is none of `ob`. */
      lazy val linear = asked(Products.linear(ob)) match
        case Result.Refuted(_, steps, _) => Result.Open(Prover.unchecked, steps)
        case other                       => other
      val result =
        if products && (effect == RangeGoal.reading || (plain == ob && proved(linear))) then linear
        else
          asked(plain) match
            case proved: Result.Proved                  => proved
            case refuted: Result.Refuted if plain == ob => refuted
            case _ if products                          => linear
            case open                                   => open
      (if proved(result) then result else lawful(ob).orElse(byMembers(goal, members)).getOrElse(result), ob)
    }

  /** The proof of `goal` with what the laws of the members it reads add, where they add premises. */
  private def byMembers(
      goal: Formula,
      members: (Iterable[(String, VarType)], Iterable[Formula])
  ): Option[Result] =
    val (made, stated) = members
    Obligation.linked((vars ++ made).distinct, hyps ++ stated, goal).filter(_ => stated.nonEmpty)
      .map(o => asked(Products.linear(o))).filter(proved)

  /** The proof of `ob`, which nothing else proves, with the instances of the props at the top level that it matches
    * (`spec/properties.md` Rule P7.2.c): of all of them, else of each alone, so that a prop takes no proof from
    * another by the instances it adds. The prelude's goals have none, so that its rows do not depend on a program.
    */
  private def lawful(ob: Obligation): Option[Result] =
    val laws = if s.inPrelude then Nil else s.laws
    lazy val read = Products.divided(ob, divisions, written = laws.exists(_.divides))
    (laws :: laws.filter(_ => laws.sizeIs > 1).map(List(_))).iterator
      .flatMap(Laws.applied(_, read)).map((matched, _) => asked(Products.linear(matched))).find(proved)

  private def proved(r: Result): Boolean = r match
    case _: Result.Proved => true
    case _                => false
