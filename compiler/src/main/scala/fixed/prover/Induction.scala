package fixed.prover

/** The proof of a goal by induction (`spec/properties.md` Rule P7.2.d). A goal with a call of a function that calls
  * itself is shown of each constructor of its data variables, with the goal itself as a hypothesis for smaller values:
  * the first of its variables, in some order, that is not the same is a part of a data value, or an integer nearer to an
  * end of its type. The variables after that one are any in that hypothesis. Such an order ends, since data values are
  * finite, so the goal holds of every value.
  *
  * Princess gets no quantifier: the calls are evaluated on the constructors ([[UnfoldedCalls]]), and a hypothesis is given
  * at the calls that its patterns find ([[Laws.bindings]]).
  */
private[fixed] object Induction:
  /** ponytail: the most cases of constructors, and the most instances of a hypothesis in one. */
  private val (maxCases, maxInstances) = (64, 24)

  /** ponytail: the most orders of the variables that are tried; three data values have six. */
  private val maxOrders = 24

  /** ponytail: how many records in one another are read as their fields; two types that hold each other have no end. */
  private val nested = 4

  /** The goal by induction in one order, one obligation for each case, and the functions and the lemmas they use.
    * For what is said of an open prop (`W121`): the variables of the order, what each case was given ([[Told]]), the
    * lemmas that no case has an instance of, and those of them that have none anywhere ([[Law.patterns]]).
    */
  final case class Attempt(
      cases: List[Obligation],
      lemmas: Set[String],
      order: List[String] = Nil,
      told: List[Told] = Nil,
      idle: List[String] = Nil,
      blind: Set[String] = Set.empty
  )

  /** What a case was given: the constructor of each data variable, its goal before its calls are variables, how many
    * instances of each lemma and of the hypothesis, whether those of a lemma were cut at [[maxInstances]], and the
    * calls of functions that call themselves, on more than variables, that nothing given is about: no body, and no
    * instance of a lemma or of the hypothesis whose pattern is the call. With each, the lemmas with a pattern that is
    * a call of its function on arguments of the same outer form, which all the same has no instance for it.
    */
  final case class Told(
      at: List[(String, Term)],
      goal: Formula,
      lemmas: List[(String, Int)],
      supposed: Int,
      cut: Boolean,
      silent: List[(Term.App, List[String])]
  )

  /** A case of an attempt: its obligation, the lemmas it has instances of, and whether it has a hypothesis. */
  final private case class Shown(ob: Obligation, lemmas: List[String], inductive: Boolean, told: Told)

  /** That a term is smaller than the variable `x`, or the same, where it can be. */
  final private case class Smaller(x: String, falls: Term => Option[Formula], stays: Term => Option[Formula])

  /** A case: what each variable is, and the variables in that. */
  final private case class Case(at: Map[String, Term], vars: List[(String, Sort)])

  /** The proofs to try of `prop`, whose calls `unfolding` reads, with `lemmas` true of all values of their binders. */
  def attempts(prop: Obligation, unfolding: UnfoldedCalls, lemmas: List[Law]): LazyList[Attempt] =
    val ob = flattened(prop)
    val goal = unfolding.formula(ob.goal)
    if !unfolding.reaches(goal) then LazyList(Attempt(List(ob.copy(goal = goal)), Set.empty))
    else
      cases(ob).fold(LazyList.empty) { split =>
        val known = lemmas.flatMap(l => List(l, l.copy(body = unfolding.formula(l.body))).distinct)
          .flatMap(l => l :: turned(l).toList)
        val all =
          orders(ob, moves(ob, goal, unfolding, split))
            .map(o => o.map(_.x) -> split.map(of(ob, goal, unfolding, known, o, _)))
            .distinctBy(_._2.map(s => (s.ob, s.lemmas, s.inductive)))
        val inductive = all.filter(_._2.exists(_.inductive))
        (if inductive.isEmpty then all.take(1) else inductive).map { (order, found) =>
          val kept = found.filter(_.ob.goal != Formula.Lit(true))
          val used = found.flatMap(_.lemmas).toSet
          val idle = lemmas.map(_.name).distinct.filterNot(used)
          val blind = lemmas.filter(_.patterns.isEmpty).map(_.name).toSet
          Attempt(kept.map(_.ob), used, order, kept.map(_.told), idle, blind)
        }
      }

  /** The data variables of `prop` with the number of constructors of each, where the cases of all together are more
    * than [[maxCases]], so that no induction is tried.
    */
  def tooMany(prop: Obligation): Option[List[(String, Int)]] =
    val ob = flattened(prop)
    val sizes = ob.vars.flatMap((n, s) => ob.data.find(d => s == Sort.Data(d.name)).map(d => n -> d.variants.size))
    Option.when(sizes.map(_._2.toLong).product > maxCases)(sizes)

  /** The most cases of an induction. */
  def caseLimit: Int = maxCases

  /** `l` with the sides of its equation in the other order, so that a call of either side finds it. */
  private def turned(l: Law): Option[Law] = l.body match
    case Formula.Cmp(CmpOp.Eq, a, b) => Some(l.copy(body = Formula.Cmp(CmpOp.Eq, b, a)))
    case _                           => None

  /** The goal of `ob` as a hypothesis for any values of the variables that its calls name: as the prop writes it, and as
    * `goal`, evaluated.
    */
  private def hypotheses(ob: Obligation, goal: Formula): List[Law] = List(goal, ob.goal).distinct.map { g =>
    val named = Laws.calls(g).flatMap(Obligation.names).toSet
    Laws.over("", ob.vars.filter((n, _) => named(n)), g)
  }

  /** The values at which `calls` have the hypothesis `own` in the case `c`, but not those that only give the variables
    * the values of one another: no call has made one smaller, and each order of them would be tried for nothing.
    */
  private def used(own: Law, calls: List[Term.App], c: Case): List[Map[String, Term]] =
    val had = c.at.values.toSet
    Laws.bindings(own, calls).filterNot(_.values.forall(had))

  /** What the calls of the cases `split` of `goal` have in the place of each variable. */
  private def moves(
      ob: Obligation,
      goal: Formula,
      unfolding: UnfoldedCalls,
      split: List[Case]
  ): Map[String, List[Term]] =
    val found =
      for
        c <- split
        calls = read(ob.goal, unfolding, c).calls
        law <- hypotheses(ob, goal)
        move <- used(law, calls, c).flatMap(_.toList) if move._2 != c.at(move._1)
      yield move
    found.groupMap(_._1)(_._2)

  /** The goal `prop` in the case `c`, evaluated, the definitions of the calls that it leaves, and the calls of both, also
    * those of functions that do not call themselves.
    */
  private def read(prop: Formula, unfolding: UnfoldedCalls, c: Case): Read =
    val stated = Laws.substituted(prop, c.at)
    val shown = unfolding.formula(stated)
    val had = Laws.calls(Laws.substituted(unfolding.formula(prop), c.at)).toSet
    val left = Laws.calls(shown).filter(a => unfolding.waits(a) || had(a))
    val bodies = left.flatMap(unfolding.defined)
    val named = unfolding.calling.formula(stated) :: left.flatMap(unfolding.calling.defined)
    Read(shown, bodies, (shown :: bodies ++ named).flatMap(Laws.calls).distinct, left)

  /** A case as [[read]]: its goal, the bodies of the calls `left` in it, and the calls of all of it. */
  final private case class Read(shown: Formula, bodies: List[Formula], calls: List[Term.App], left: List[Term.App])

  /** The case `c` of `goal` by induction in `order`, with the lemmas it uses, and whether it has a hypothesis. */
  private def of(
      ob: Obligation,
      goal: Formula,
      unfolding: UnfoldedCalls,
      lemmas: List[Law],
      order: List[Smaller],
      c: Case
  ): Shown =
    val Read(shown, bodies, calls, left) = read(ob.goal, unfolding, c)
    def supposed(of: List[Term.App]): List[Formula] =
      val found =
        for
          own <- hypotheses(ob, goal)
          at <- used(own, of, c)
          less <- falls(order, at, c)
        yield unfolding.formula(Formula.Implies(less, Laws.substituted(own.instance(at), c.at)))
      found.distinct.take(maxInstances)
    val all = (calls ++ supposed(calls).flatMap(Laws.calls)).distinct
    val found = lemmas.map(l => l -> Laws.bindings(l, all))
    val instances =
      for
        (l, ats) <- found
        at <- ats.take(maxInstances)
        f = unfolding.formula(l.instance(at)) if f != Formula.Lit(true)
      yield l.name -> f
    val smaller = supposed((calls ++ instances.flatMap((_, f) => Laws.calls(f))).distinct)
    val facts = bodies ++ smaller ++ instances.map(_._2)
    val one = opened(Obligation(c.vars, facts.filter(_ != Formula.Lit(true)).distinct, shown, ob.data))
    val own = hypotheses(ob, goal)
    val subjects =
      (for (l, ats) <- found; at <- ats.take(maxInstances); p <- l.patterns yield Laws.substituted(p, at)) ++
        (for
          l <- own
          at <- used(l, all, c) if falls(order, at, c).nonEmpty
          p <- l.patterns
        yield Laws.substituted(p, at))
    val said = left.toSet[Term] ++ subjects
    def shaped(a: Term.App) = a.args.exists {
      case _: Term.Var | _: Term.Const => false
      case _                           => true
    }
    def alike(p: Term, t: Term): Boolean = (p, t) match
      case (_: Term.Var, _)                         => true
      case (Term.Ctor(d, v, _), Term.Ctor(e, w, _)) => d == e && v == w
      case (Term.App(f, ps, _), Term.App(g, ts, _)) => f == g && ps.sizeCompare(ts) == 0
      case _                                        => p == t
    def about(a: Term.App)(l: Law) = l.patterns.exists {
      case Term.App(f, ps, _) => f == a.fn && ps.sizeCompare(a.args) == 0 && ps.zip(a.args).forall(alike(_, _))
      case _                  => false
    }
    val silent = Laws.calls(shown).distinct.filter(a => unfolding.recurs(a) && shaped(a) && !said(a)).map { a =>
      a -> (lemmas.filter(about(a)).map(_.name).distinct ++ Option.when(own.exists(about(a)))("the hypothesis"))
    }
    val told = Told(
      c.at.toList.filter((n, t) => t != Term.Var(n)).sortBy(_._1),
      shown,
      instances.map(_._1).distinct.map(n => n -> instances.count(_._1 == n)),
      smaller.size,
      found.exists(_._2.sizeIs > maxInstances),
      silent
    )
    Shown(one, instances.map(_._1), smaller.nonEmpty, told)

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
        apart = a.args.zip(b.args).filter(_ != _) if !apart.exists((x, y) => holds(x, y) || holds(y, x))
        equal = apart.map(Formula.Cmp(CmpOp.Eq, _, _))
      yield Formula.Implies(
        equal.reduceOption(Formula.And(_, _)).getOrElse(Formula.Lit(true)),
        Formula.Cmp(CmpOp.Eq, a, b)
      )
    ob.copy(
      vars = ob.vars ++ vars.values.collect { case (n, Some(s)) => n -> s }.toList.sortBy(_._1),
      hypotheses = (ob.hypotheses ++ same.take(maxInstances)).map(Products.replaced(_, in)),
      goal = Products.replaced(ob.goal, in)
    )

  /** Whether `y` holds `x` or is read of it, so that the two are not taken to be the same. */
  private def holds(y: Term, x: Term): Boolean = y match
    case Term.Ctor(_, _, args)  => args.exists(a => a == x || holds(a, x))
    case Term.Field(_, _, _, a) => a == x || holds(a, x)
    case _                      => false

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

  /** That the variables have smaller values in `at` than in the case `c`: the first of `order` falls, or is the same and
    * the others fall.
    */
  private def falls(order: List[Smaller], at: Map[String, Term], c: Case): Option[Formula] = order match
    case m :: rest =>
      val (now, had) = (at.getOrElse(m.x, c.at(m.x)), c.at(m.x))
      val same = if now == had then Some(Formula.Lit(true)) else m.stays(now)
      (m.falls(now) ++ same.flatMap(s => falls(rest, at, c).map(Formula.And(s, _)))).reduceOption(Formula.Or(_, _))
    case Nil => None

  /** The orders of the variables of `ob` that are tried, by what the calls have in their place. */
  private def orders(ob: Obligation, moves: Map[String, List[Term]]): LazyList[List[Smaller]] =
    val moved = ob.vars.filter((x, _) => moves.contains(x))
    (if moved.isEmpty then ob.vars else moved).map((x, s) => smaller(x, s, moves.getOrElse(x, Nil))).filter(_.nonEmpty)
      .permutations.to(LazyList)
      .flatMap(_.foldRight(LazyList(List.empty[Smaller]))((ms, acc) => ms.to(LazyList).flatMap(m => acc.map(m :: _))))
      .take(maxOrders)

  /** The orders on the values of `x`, which calls have at `moves`: its parts, or the integers below it or those above,
    * both where the calls do not all go one way.
    */
  private def smaller(x: String, sort: Sort, moves: List[Term]): List[Smaller] = sort match
    case _: Sort.Data                    => List(Smaller(x, part(x, _), _ => None))
    case t: VarType if t != VarType.Bool =>
      def between(a: Term, b: Term, end: Term, start: Term) =
        Formula.And(Formula.Cmp(CmpOp.Lt, a, b), Formula.Cmp(CmpOp.Le, end, start))
      val v = Term.Var(x)
      def nearer(f: Term => Formula) =
        Smaller(x, y => Option.when(y != v)(f(y)), y => Some(Formula.Cmp(CmpOp.Eq, y, v)))
      val below = nearer(y => between(y, v, Term.Const(t.lo), y))
      val above = nearer(y => between(v, y, y, Term.Const(t.hi)))
      val up = moves.forall { case Term.Add(`v`, _: Term.Const) => true; case _ => false }
      val down = moves.forall { case Term.Sub(`v`, _: Term.Const) => true; case _ => false }
      if up == down then List(below, above) else if up then List(above) else List(below)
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
