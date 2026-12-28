package fixed.prover

/** The proof of a goal by induction (`spec/properties.md` Rule P7.2.d). A goal with a call of a function that calls
  * itself is shown of each constructor of its data variables, with the goal itself as a hypothesis for the values of one
  * variable that are smaller: a part of a data value, or an integer nearer to an end of its type. The other variables
  * are any in that hypothesis. Both orders end, since data values are finite, so the goal holds of every value.
  *
  * Princess gets no quantifier: the calls are evaluated on the constructors ([[Unfolding]]), and a hypothesis is given
  * at the calls that its patterns find ([[Laws.bindings]]).
  */
private[prover] object Induction:
  /** ponytail: the most cases of constructors, and the most instances of a hypothesis in one. */
  private val (maxCases, maxInstances) = (64, 24)

  /** The goal by induction on one variable, one obligation for each case, and the functions and the lemmas they use. */
  final case class Attempt(cases: List[Obligation], lemmas: Set[String])

  /** How the values of a variable are ordered: that a term is smaller than it, where it can be. */
  private type Smaller = Term => Option[Formula]

  /** A case: what each variable is, and the variables in that. */
  final private case class Case(at: Map[String, Term], vars: List[(String, Sort)])

  /** The proofs to try of `ob`, whose calls `unfolding` reads, with `lemmas` true of all values of their binders. */
  def attempts(ob: Obligation, unfolding: Unfolding, lemmas: List[Law]): LazyList[Attempt] =
    val goal = unfolding.formula(ob.goal)
    if !Laws.calls(goal).exists(unfolding.recurs) then LazyList.empty
    else
      cases(ob).fold(LazyList.empty) { split =>
        val known = lemmas.map(l => l.copy(body = unfolding.formula(l.body)))
        for
          (x, sort) <- ob.vars.to(LazyList)
          smaller <- orders(x, sort)
          found = split.map(of(ob, goal, unfolding, known, x, smaller, _)) if found.exists(_._2)
        yield Attempt(found.map(_._1._1).filter(_.goal != Formula.Lit(true)), found.flatMap(_._1._2).toSet)
      }

  /** The case `c` of `goal` by induction on `x`, with the lemmas it uses, and whether it has a hypothesis. */
  private def of(
      ob: Obligation,
      goal: Formula,
      unfolding: Unfolding,
      lemmas: List[Law],
      x: String,
      smaller: Smaller,
      c: Case
  ): ((Obligation, List[String]), Boolean) =
    val stated = Laws.substituted(goal, c.at)
    val shown = unfolding.formula(stated)
    val standing = Laws.calls(shown).filter(Laws.calls(stated).toSet)
    val bodies = standing.flatMap(unfolding.defined)
    val calls = (shown :: bodies).flatMap(Laws.calls).distinct
    val named = Laws.calls(goal).flatMap(Obligation.names).toSet
    val own = Laws.over("", ob.vars.filter((n, _) => named(n)), goal)
    val found =
      for
        at <- Laws.bindings(own, calls)
        less <- at.get(x).flatMap(smaller)
      yield unfolding.formula(Formula.Implies(less, Laws.substituted(own.instance(at), c.at)))
    val hypotheses = found.take(maxInstances)
    val all = (calls ++ hypotheses.flatMap(Laws.calls)).distinct
    val instances =
      for
        l <- lemmas
        at <- Laws.bindings(l, all).take(maxInstances)
        f = unfolding.formula(l.instance(at)) if f != Formula.Lit(true)
      yield l.name -> f
    val facts = bodies ++ hypotheses ++ instances.map(_._2)
    val one = Obligation(c.vars, facts.filter(_ != Formula.Lit(true)).distinct, shown, ob.data)
    (one -> instances.map(_._1), hypotheses.nonEmpty)

  /** The orders on the values of `x`: its parts, or the integers below it and those above. */
  private def orders(x: String, sort: Sort): List[Smaller] = sort match
    case _: Sort.Data                    => List(part(x, _))
    case t: VarType if t != VarType.Bool =>
      def between(a: Term, b: Term, end: Term, start: Term) =
        Formula.And(Formula.Cmp(CmpOp.Lt, a, b), Formula.Cmp(CmpOp.Le, end, start))
      List(
        y => Option.when(y != Term.Var(x))(between(y, Term.Var(x), Term.Const(t.lo), y)),
        y => Option.when(y != Term.Var(x))(between(Term.Var(x), y, y, Term.Const(t.hi)))
      )
    case _ => Nil

  /** That `y` is a part of the data value `x`: a field of its constructor, or a part of one. */
  private def part(x: String, y: Term): Option[Formula] = y match
    case Term.Var(n) if n.startsWith(field(x, "")) => Some(Formula.Lit(true))
    case Term.Field(d, v, _, of)                   => part(x, of).map(Formula.And(_, Formula.Test(d, v, of)))
    case _                                         => None

  /** The variable for the field `f` of `x`, a name that no program has. */
  private def field(x: String, f: String): String = s"$x'$f"

  /** The constructors that the data variables of `ob` may be, together; none where they are too many. */
  private def cases(ob: Obligation): Option[List[Case]] =
    val all = ob.vars.foldLeft(LazyList(Case(Map.empty, Nil))) { case (acc, (n, s)) =>
      ob.data.find(d => s == Sort.Data(d.name)) match
        case None    => acc.map(c => Case(c.at.updated(n, Term.Var(n)), c.vars :+ (n -> s)))
        case Some(d) =>
          acc.flatMap(c =>
            d.variants.map { v =>
              val fields = v.fields.map((f, t) => field(n, f) -> t)
              Case(c.at.updated(n, Term.Ctor(d.name, v.name, fields.map(f => Term.Var(f._1)))), c.vars ++ fields)
            }
          )
    }.take(maxCases + 1).toList
    Option.when(all.sizeIs <= maxCases)(all)
