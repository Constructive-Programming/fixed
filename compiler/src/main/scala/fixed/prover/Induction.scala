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

  /** ponytail: how many records in one another are read as their fields; two types that hold each other have no end. */
  private val nested = 4

  /** The goal by induction on one variable, one obligation for each case, and the functions and the lemmas they use. */
  final case class Attempt(cases: List[Obligation], lemmas: Set[String])

  /** How the values of a variable are ordered: that a term is smaller than it, where it can be. */
  private type Smaller = Term => Option[Formula]

  /** A case: what each variable is, and the variables in that. */
  final private case class Case(at: Map[String, Term], vars: List[(String, Sort)])

  /** The proofs to try of `prop`, whose calls `unfolding` reads, with `lemmas` true of all values of their binders. */
  def attempts(prop: Obligation, unfolding: Unfolding, lemmas: List[Law]): LazyList[Attempt] =
    val ob = flattened(prop)
    val goal = unfolding.formula(ob.goal)
    if !unfolding.reaches(goal) then LazyList(Attempt(List(ob.copy(goal = goal)), Set.empty))
    else
      cases(ob).fold(LazyList.empty) { split =>
        val known = lemmas.map(l => l.copy(body = unfolding.formula(l.body))).flatMap(l => l :: turned(l).toList)
        val all =
          for
            (x, sort) <- ob.vars.to(LazyList)
            smaller <- orders(x, sort)
          yield split.map(of(ob, goal, unfolding, known, x, smaller, _))
        val inductive = all.filter(_.exists(_._2))
        (if inductive.isEmpty then all.take(1) else inductive).map(found =>
          Attempt(found.map(_._1._1).filter(_.goal != Formula.Lit(true)), found.flatMap(_._1._2).toSet)
        )
      }

  /** `l` with the sides of its equation in the other order, so that a call of either side finds it. */
  private def turned(l: Law): Option[Law] = l.body match
    case Formula.Cmp(CmpOp.Eq, a, b) => Some(l.copy(body = Formula.Cmp(CmpOp.Eq, b, a)))
    case _                           => None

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
    def supposed(of: List[Term.App]): List[Formula] =
      val found =
        for
          at <- Laws.bindings(own, of)
          less <- at.get(x).flatMap(smaller)
        yield unfolding.formula(Formula.Implies(less, Laws.substituted(own.instance(at), c.at)))
      found.take(maxInstances)
    val all = (calls ++ supposed(calls).flatMap(Laws.calls)).distinct
    val instances =
      for
        l <- lemmas
        at <- Laws.bindings(l, all).take(maxInstances)
        f = unfolding.formula(l.instance(at)) if f != Formula.Lit(true)
      yield l.name -> f
    val hypotheses = supposed((calls ++ instances.flatMap((_, f) => Laws.calls(f))).distinct)
    val facts = bodies ++ hypotheses ++ instances.map(_._2)
    val one = opened(Obligation(c.vars, facts.filter(_ != Formula.Lit(true)).distinct, shown, ob.data))
    (one -> instances.map(_._1), hypotheses.nonEmpty)

  /** `ob` with a variable for each call that returns a data value: what holds of any value holds of that one. Two calls
    * of a function have the same value where their arguments do.
    */
  private def opened(ob: Obligation): Obligation =
    val calls = (ob.goal :: ob.hypotheses).flatMap(Laws.calls).filter(Obligation.returnsData).distinct
    val vars = calls.zipWithIndex.map((a, i) => (a: Term) -> (field(a.fn, i.toString), a.result)).toMap
    def in(t: Term): Term = Products.mapped(t) {
      case a: Term.App if vars.contains(a) => Term.Var(vars(a)._1)
      case Term.Ite(c, a, b)               => Term.Ite(Products.replaced(c, in), in(a), in(b))
    }
    val same =
      for
        case List(a, b) <- calls.combinations(2).toList if a.fn == b.fn
        equal = a.args.zip(b.args).filter(_ != _).map(Formula.Cmp(CmpOp.Eq, _, _))
      yield Formula.Implies(
        equal.reduceOption(Formula.And(_, _)).getOrElse(Formula.Lit(true)),
        Formula.Cmp(CmpOp.Eq, a, b)
      )
    ob.copy(
      vars = ob.vars ++ vars.values.collect { case (n, Some(s)) => n -> s }.toList.sortBy(_._1),
      hypotheses = (ob.hypotheses ++ same.take(maxInstances)).map(Products.replaced(_, in)),
      goal = Products.replaced(ob.goal, in)
    )

  /** `ob` with the fields of each record for the record. */
  private def flattened(ob: Obligation): Obligation =
    val values = ob.vars.map((n, s) => n -> value(ob, n, s))
    ob.copy(
      vars = values.flatMap(_._2._1),
      goal = Laws.substituted(ob.goal, values.map((n, v) => n -> v._2).toMap)
    )

  /** The variables for the value `x` of `ob`, and that value: of a record, a value of one variant that has no field of its
    * own type, its fields.
    */
  private def value(ob: Obligation, x: String, sort: Sort): (List[(String, Sort)], Term) =
    val deep = x.count(_ == '\'') >= nested
    ob.data.collectFirst {
      case DataSort(d, List(v), _) if sort == Sort.Data(d) && !deep && !v.fields.exists(_._2 == sort) =>
        built(ob, x, d, v)
    }.getOrElse(List(x -> sort) -> Term.Var(x))

  /** The variables for the fields of `x`, a value of the variant `v` of `d`, and that value. */
  private def built(ob: Obligation, x: String, d: String, v: DataVariant): (List[(String, Sort)], Term) =
    val fields = v.fields.map((f, t) => value(ob, field(x, f), t))
    fields.flatMap(_._1) -> Term.Ctor(d, v.name, fields.map(_._2))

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
              val (fields, value) = built(ob, n, d.name, v)
              Case(c.at.updated(n, value), c.vars ++ fields)
            }
          )
    }.take(maxCases + 1).toList
    Option.when(all.sizeIs <= maxCases)(all)
