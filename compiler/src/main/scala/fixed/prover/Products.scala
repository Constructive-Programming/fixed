package fixed.prover

/** Products of variables in range goals (`spec/effects.md` Rule E3.6.d, item 2). The prover decides linear arithmetic, so
  * each product of variables becomes one unknown integer, and what multiplication makes true of it is stated by the
  * instances of `lemmas`, the prelude's props over `Integral`, for the products the obligation names, at most [[maxLemmas]];
  * products of sums, quotients and remainders are read by the laws of `Integral` themselves (`integral`).
  * A prop is true of all integers, and the value stated of a product with a constant factor ([[linear]]) wherever the
  * premises are, so a proof of the result is a proof of the obligation; the search is the same linear one, with the
  * same budget. A counterexample of the result says nothing: an unknown need not be a product.
  */
final case class Products(integral: List[Law], lemmas: List[Law]):
  import Products.*

  /** The laws that [[linear]] and [[division]] state, hashed: an answer that rests on them has it in its key. */
  lazy val hashed: String = PropsLock.hash(s"$lemmas $integral")

  /** A law `(a + b) * c == right`. */
  final private case class Distributes(a: String, b: String, c: String, right: Term)

  private lazy val distributes: Option[Distributes] = integral.map(_.body).collectFirst {
    case Formula.Cmp(CmpOp.Eq, Term.Mul(Term.Add(Term.Var(a), Term.Var(b)), Term.Var(c)), right) =>
      Distributes(a, b, c, right)
  }

  /** The lemmas that compare the products of two numbers by a third. */
  private lazy val ordering: List[Law] = lemmas.filter(_.patterns.sizeIs == 2)

  /** The laws that speak of a quotient or a remainder, each with the names of the dividend and of the divisor. */
  private lazy val quotientLaws: List[(Law, String, String)] = integral.flatMap { law =>
    Products.terms(law.body).flatMap(parts).collectFirst {
      case Term.Div(Term.Var(a), Term.Var(b)) => (law, a, b)
      case Term.Mod(Term.Var(a), Term.Var(b)) => (law, a, b)
    }
  }

  private def parts(t: Term): List[Term] =
    t :: Obligation.operands(t).fold(Nil)((l, r) => parts(l) ++ parts(r))

  /** What is true of `x / y`, `q`, and of `x % y`, `r`, where `y != 0`: what the laws of `Integral` say of them
    * ([[integral]]), without the cases and the conditions that no negative value of the variables `unsigned`
    * settles.
    */
  def division(x: Term, y: Term, unsigned: Set[String])(q: Term, r: Term): List[Formula] =
    val nonzero = Formula.Cmp(CmpOp.Neq, y, Term.Const(0))
    quotientLaws.flatMap { case (law, a, b) =>
      val read = replaced(_, mapped(_) { case Term.Div(_, _) => q; case Term.Mod(_, _) => r })
      Laws.settled(read(law.instance(Map(a -> x, b -> y))), unsigned, Set(nonzero))
    }

  /** `ob` with an unknown integer for each quotient and remainder by a term with variables, and what is true of them
    * where the divisor is not zero ([[division]]). Where it is zero the operation has no value and nothing is said of
    * its unknown: a premise that holds there does not depend on it, and a goal is proved for every value of it.
    */
  def undivided(ob: Obligation): Obligation = quotients(ob)._1

  /** [[undivided]], and the names it gives each division. */
  private def quotients(ob: Obligation): (Obligation, List[((Term, Term), (Term, Term))]) =
    val before = ob.vars.count(_._1.startsWith("quotient~"))
    val met = scala.collection.mutable.LinkedHashMap.empty[(Term, Term), (Term, Term)]
    def divided(l: Term, r: Term) =
      val i = before + met.size
      met.getOrElseUpdate((l, r), (Term.Var(s"quotient~$i"), Term.Var(s"remainder~$i")))
    def term(t: Term): Term = mapped(t) {
      case Term.Div(l, r) if variable(r) => divided(term(l), term(r))._1
      case Term.Mod(l, r) if variable(r) => divided(term(l), term(r))._2
    }
    val goal :: hyps = (ob.goal :: ob.hypotheses).map(replaced(_, term)): @unchecked
    val facts = met.toList.flatMap { case ((x, y), (q, r)) =>
      val nonzero = Formula.Cmp(CmpOp.Neq, y, Term.Const(0))
      division(x, y, unsigned(ob))(q, r).map(Formula.Implies(nonzero, _))
    }
    val unknowns = met.values.toList.flatMap((q, r) => List(q, r)).collect { case Term.Var(n) =>
      n -> Sort.Opaque("integer")
    }
    (ob.copy(vars = ob.vars ++ unknowns, hypotheses = hyps ++ facts, goal = goal), met.toList)

  /** [[undivided]] for the instances of laws. Where one of them speaks of quotients they are `written`: those just
    * named and those that `read` names by variables of `ob`, each in place of its name and equal to it.
    */
  def divided(ob: Obligation, read: Map[(Term, Term), (Term, Term)], written: Boolean): Obligation =
    val (exact, met) = quotients(ob)
    val had = exact.vars.map(_._1).toSet
    val at = (if written then read.toList ++ met else Nil)
      .flatMap { case ((x, y), (q, r)) => List(q -> Term.Div(x, y), r -> Term.Mod(x, y)) }
      .collect { case (Term.Var(n), t) if had(n) && Obligation.names(t).subsetOf(had) => n -> t }.toMap
    val equal = at.toList.sortBy(_._1).map((n, t) => Formula.Cmp(CmpOp.Eq, Term.Var(n), t))
    exact.copy(
      hypotheses = exact.hypotheses.map(Laws.substituted(_, at)) ++ equal,
      goal = Laws.substituted(exact.goal, at)
    )

  /** `ob` with an unknown integer for each product of variables, and the instances of `lemmas` that relate
    * them; quotients and remainders first ([[undivided]]). A premise with a product this cannot read (of a division by a constant) is left
    * out; a goal with one is left as it is.
    */
  def linear(obligation: Obligation): Obligation =
    val ob = undivided(obligation)
    val names = definitions(ob, constants = false)
    val readable = ob.hypotheses.filter(h => terms(h).filter(multiplies).forall(poly(_, names).isDefined))
    val goal :: hyps = (ob.goal :: readable).map(replaced(
      _,
      t => if multiplies(t) then poly(t, names).fold(t)(sum) else t
    )): @unchecked
    val named = (ob.goal :: readable).flatMap(terms).flatMap(poly(_, names)).flatMap(_.keys.filter(_.size > 1)).distinct
    val known = definitions(ob, constants = true)
    val values =
      for m <- named; p <- poly(m.map(Term.Var(_)).reduce(Term.Mul(_, _)), known) if !p.contains(m) yield m -> p
    val found = (named ++ values.flatMap(_._2.keys.filter(_.size > 1))).distinct
    ob.copy(
      vars = ob.vars ++ found.map(product(_) -> Sort.Opaque("integer")),
      hypotheses = hyps ++ values.map((m, p) => Formula.Cmp(CmpOp.Eq, Term.Var(product(m)), sum(p))) ++
        instances(ob, found, names),
      goal = goal
    )

  /** The instances of `lemmas` for the products `found`, first those of products of two variables, and for these what
    * [[ordering]] says by each constant that a premise compares one of the two with, or that bounds its type: the product
    * is not above, or not below, that constant times the other variable, or times its opposite where it may be negative.
    * A constant compared with one of `names` is for the variables of its sum.
    */
  private def instances(ob: Obligation, found: List[Monomial], names: Map[String, Poly]): List[Formula] =
    val (two, more) = found.partition(_.size == 2)
    val (pairs, nonNegative) = (two.take(maxProducts), unsigned(ob))

    /** Over the unknowns that stand for products; one that speaks of another product says nothing the search can use. */
    def of(laws: List[Law], targets: List[Term]) = Laws.matching(laws, targets).map(_._2)
      .filter(f => terms(f).flatMap(poly(_, Map.empty)).flatMap(_.keys).forall(m => m.size < 2 || found.contains(m)))
      .flatMap(f => Laws.settled(replaced(f, t => poly(t, Map.empty).fold(t)(sum)), nonNegative))
      .distinctBy(Laws.alike).take(maxLemmas)
    def written(m: Monomial) = m.map(Term.Var(_)).reduce(Term.Mul(_, _))
    val typed = ob.vars.collect { case (n, t: VarType) if t.hi - t.lo <= narrow => List(n -> t.lo, n -> t.hi) }.flatten
    val limits = (typed ++ ob.hypotheses.flatMap(compared)).flatMap((n, k) =>
      names.get(n).fold(List(n))(_.keys.flatten.toList).map(_ -> k)
    ).distinct.groupMap(_._1)(_._2)
    val first = of(lemmas, pairs.map(written))
    val bounds =
      for
        case List(a, b) <- pairs
        (x, y) <- List(a -> b, b -> a).find((x, _) => limits.contains(x)).toList
        factor <- Term.Var(y) :: List(Term.Sub(Term.Const(0), Term.Var(y))).filterNot(_ => nonNegative(y))
        limit <- limits(x).takeRight(maxLimits)
        f <- of(ordering, List(Term.Mul(Term.Var(x), factor), Term.Mul(Term.Const(limit), factor)))
      yield f
    val others = if more.isEmpty then Nil else of(lemmas, (more ++ pairs).map(written)).filterNot(first.contains)
    first ++ bounds ++ others

  /** The variables that a premise equates with a sum without products (`n~1 == n`, `m == y + 1`), each with that sum over
    * the others: a product of one is read as a product of the sum, so that equal products have one name. Without
    * `constants` one equal to a constant (`z == 2`) has none, so that `z * h` is a product with its lemmas as with any
    * other `z`, and `row == z * h + y` stays a factor; [[linear]] states what such products are worth with them.
    */
  private def definitions(ob: Obligation, constants: Boolean): Map[String, Poly] =
    def define(known: Map[String, Poly], v: String, t: Term): Option[Map[String, Poly]] =
      poly(t, known).filter(p =>
        !known.contains(v) && p.keys.forall(m => m.size < 2 && !m.contains(v)) &&
          (constants || p.keys.exists(_.nonEmpty))
      ).map { p =>
        known.view.mapValues(substituted(_, Map(v -> p))).toMap.updated(v, p)
      }
    ob.hypotheses.foldLeft(Map.empty[String, Poly]) {
      case (known, Formula.Cmp(CmpOp.Eq, l, r)) =>
        val left = l match { case Term.Var(v) => define(known, v, r); case _ => None }
        lazy val right = r match { case Term.Var(v) => define(known, v, l); case _ => None }
        left.orElse(right).getOrElse(known)
      case (known, _) => known
    }

  /** `p` with the variables of `names` as their sums; `p` where that has too many summands. */
  private def substituted(p: Poly, names: Map[String, Poly]): Poly =
    p.toList.foldLeft(Option(Map.empty: Poly)) { case (done, (m, k)) =>
      done.zip(poly(m.map(Term.Var(_)).foldLeft[Term](Term.Const(k))(Term.Mul(_, _)), names)).map(plus)
    }.getOrElse(p)

  /** `t` as a sum of products, the variables of `names` as their sums; none where it is not one of `+`, `-` and `*`. */
  private def poly(t: Term, names: Map[String, Poly]): Option[Poly] =
    def both(l: Term, r: Term) = poly(l, names).zip(poly(r, names))
    t match
      case Term.Var(n)    => Some(names.getOrElse(n, Map(List(n) -> BigInt(1))))
      case Term.Const(k)  => Some(if k == 0 then Map.empty else Map(Nil -> k))
      case Term.Add(l, r) => both(l, r).map(plus)
      case Term.Sub(l, r) => both(l, r).map((a, b) => plus(a, b.view.mapValues(-_).toMap))
      case Term.Mul(l, r) => both(l, r).filter((a, b) => a.size * b.size <= maxTerms).flatMap(multiplied)
      case _              => None

  /** `a * b`: of two products by the order of their factors, and of a sum by the law `distributes`, read from the left
    * to the right: `(a + b) * c` is `a * c + b * c`, with the first summand for `a` and the others for `b`.
    */
  private def multiplied(a: Poly, b: Poly): Option[Poly] =
    if a.size > 1 then
      val first = a.minBy((m, _) => product(m))
      distributes.flatMap(law =>
        poly(law.right, Map(law.a -> Map(first), law.b -> (a - first._1), law.c -> b))
      )
    else if b.size > 1 then multiplied(b, a)
    else Some(for (m, j) <- a; (n, k) <- b yield (m ++ n).sorted -> j * k)

object Products:
  /** ponytail: products past these have no lemma, which leaves a goal open; raise them where a program needs it. */
  private val (maxProducts, maxLemmas, maxLimits) = (8, 24, 4)

  /** The greatest difference between two values of a type that bounds a product by itself, that of a `u32`. */
  private val narrow = (BigInt(1) << 32) - 1

  /** The most summands of a product read as a sum. */
  private val maxTerms = 64

  /** A product of variables, by name, sorted; empty for a constant. */
  private type Monomial = List[String]

  /** A sum of products, each with its coefficient, none zero. */
  private type Poly = Map[Monomial, BigInt]

  /** `t` with the outermost parts that `f` is defined on replaced. */
  private[fixed] def mapped(t: Term)(f: PartialFunction[Term, Term]): Term =
    def in(u: Term) = mapped(u)(f)
    f.applyOrElse(
      t,
      {
        case Term.Add(l, r)         => Term.Add(in(l), in(r))
        case Term.Sub(l, r)         => Term.Sub(in(l), in(r))
        case Term.Mul(l, r)         => Term.Mul(in(l), in(r))
        case Term.Div(l, r)         => Term.Div(in(l), in(r))
        case Term.Mod(l, r)         => Term.Mod(in(l), in(r))
        case Term.Ite(c, a, b)      => Term.Ite(replaced(c, in), in(a), in(b))
        case a: Term.App            => a.copy(args = a.args.map(in))
        case Term.Ctor(d, v, as)    => Term.Ctor(d, v, as.map(in))
        case Term.Field(d, v, n, a) => Term.Field(d, v, n, in(a))
        case other                  => other
      }
    )

  /** Whether `ob` multiplies two terms that both have variables, or divides by one that has. */
  def in(ob: Obligation): Boolean = (ob.goal :: ob.hypotheses).exists(f => terms(f).exists(multiplies))

  /** `ob` without the premises that multiply variables, unless its goal does: what the prover reads of it by itself. */
  def without(ob: Obligation): Obligation =
    if in(ob.copy(hypotheses = Nil)) then ob
    else ob.copy(hypotheses = ob.hypotheses.filterNot(h => terms(h).exists(multiplies)))

  /** The variables of `ob` whose type has no negative value. */
  def unsigned(ob: Obligation): Set[String] = ob.vars.collect { case (n, t: VarType) if t.lo >= 0 => n }.toSet

  private def product(m: Monomial): String = m.mkString("*")

  /** The variables that `f` compares with a constant, each with that constant. */
  private def compared(f: Formula): List[(String, BigInt)] = f match
    case Formula.Cmp(_, l, r) =>
      for case (Term.Var(x), t) <- List(l -> r, r -> l); k <- Obligation.constant(t) yield x -> k
    case Formula.Not(g) => compared(g)
    case other          => Obligation.operands(other).fold(Nil)((l, r) => compared(l) ++ compared(r))

  private def plus(a: Poly, b: Poly): Poly = (a.keySet ++ b.keySet).map(m =>
    m -> (a.getOrElse(m, BigInt(0)) + b.getOrElse(m, BigInt(0)))
  ).filter(_._2 != 0).toMap

  /** `f` with each operand `t` of its comparisons and tests, outside a premise's binders, as `term(t)`, and each `bool`
    * variable `n` as `bool(n)`.
    */
  private[fixed] def replaced(f: Formula, term: Term => Term, bool: String => Formula = Formula.BoolVar(_)): Formula =
    rewritten(f) {
      case Formula.BoolVar(n)    => bool(n)
      case Formula.Cmp(op, l, r) => Formula.Cmp(op, term(l), term(r))
      case Formula.Test(d, v, t) => Formula.Test(d, v, term(t))
    }

  /** `f` with each part that `at` is defined at as its value there, the outermost first; not inside a premise. */
  private[fixed] def rewritten(f: Formula)(at: PartialFunction[Formula, Formula]): Formula =
    def in(g: Formula) = rewritten(g)(at)
    at.applyOrElse(
      f,
      {
        case Formula.Not(g)        => Formula.Not(in(g))
        case Formula.And(l, r)     => Formula.And(in(l), in(r))
        case Formula.Or(l, r)      => Formula.Or(in(l), in(r))
        case Formula.Implies(l, r) => Formula.Implies(in(l), in(r))
        case Formula.Iff(l, r)     => Formula.Iff(in(l), in(r))
        case other                 => other
      }
    )

  private def sum(p: Poly): Term =
    p.toList.sortBy(_._1.mkString("*")).map {
      case (Nil, k) => Term.Const(k)
      case (m, k)   => Term.Mul(Term.Const(k), Term.Var(product(m)))
    }.reduceOption(Term.Add(_, _)).getOrElse(Term.Const(0))

  private def multiplies(t: Term): Boolean = t match
    case Term.Mul(l, r) if variable(l) && variable(r) => true
    case Term.Div(_, r) if variable(r)                => true
    case Term.Mod(_, r) if variable(r)                => true
    case other => Obligation.operands(other).exists((l, r) => multiplies(l) || multiplies(r))

  private def variable(t: Term): Boolean = Obligation.constant(t).isEmpty

  /** The operands of the comparisons in `f`, outside a premise's binders. */
  private[fixed] def terms(f: Formula): List[Term] = f match
    case Formula.Cmp(_, l, r)  => List(l, r)
    case Formula.Test(_, _, t) => List(t)
    case Formula.Not(g)        => terms(g)
    case other                 => Obligation.operands(other).fold(Nil)((l, r) => terms(l) ++ terms(r))
