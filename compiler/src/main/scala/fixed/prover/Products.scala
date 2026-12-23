package fixed.prover

/** Products of variables in range goals (`spec/effects.md` Rule E3.6.d, item 2). The prover decides linear arithmetic, so
  * each product of variables becomes one unknown integer, and what multiplication makes true of it is stated as
  * instances of a lemma ([[order]], [[sign]], [[square]]) for the products the obligation names, at most [[maxLemmas]].
  * A lemma is true of all integers, and the value stated of a product with a constant factor ([[linear]]) wherever the
  * premises are, so a proof of the result is a proof of the obligation; the search is the same linear one, with the
  * same budget. A counterexample of the result says nothing: an unknown need not be a product.
  */
object Products:
  /** ponytail: products past these have no lemma, which leaves a goal open; raise them where a program needs it. */
  private val (maxProducts, maxLemmas) = (8, 24)

  /** The most summands of a product read as a sum. */
  private val maxTerms = 64

  /** A product of variables, by name, sorted; empty for a constant. */
  private type Monomial = List[String]

  /** A sum of products, each with its coefficient, none zero. */
  private type Poly = Map[Monomial, BigInt]

  /** What is true of `x / y`, `q`, and of `x % y`, `r`, where `y != 0`: `x == q * y + r`, `r` nearer zero than `y` and of
    * `x`'s sign (truncating). Without `signed`, `r >= 0` and `y >= 0` are known.
    */
  def division(x: Term, y: Term, signed: Boolean)(q: Term, r: Term): List[Formula] =
    val (zero, minus) = (Term.Const(0), Term.Sub(Term.Const(0), y))
    val (lt, le) = (Formula.Cmp(CmpOp.Lt, _, _), Formula.Cmp(CmpOp.Le, _, _))
    val unsigned = List(
      Formula.Cmp(CmpOp.Eq, x, Term.Add(Term.Mul(q, y), r)),
      Formula.Implies(lt(zero, y), Formula.And(lt(r, y), lt(minus, r)))
    )
    if !signed then unsigned
    else
      unsigned ++ List(
        Formula.Implies(lt(y, zero), Formula.And(lt(y, r), lt(r, minus))),
        Formula.Implies(le(zero, x), le(zero, r)),
        Formula.Implies(le(x, zero), le(r, zero))
      )

  /** Whether `ob` multiplies two terms that both have variables, or divides by one that has. */
  def in(ob: Obligation): Boolean = (ob.goal :: ob.hypotheses).exists(f => terms(f).exists(multiplies))

  /** `ob` without the premises that multiply variables, unless its goal does: what the prover reads of it by itself. */
  def without(ob: Obligation): Obligation =
    if in(ob.copy(hypotheses = Nil)) then ob
    else ob.copy(hypotheses = ob.hypotheses.filterNot(h => terms(h).exists(multiplies)))

  /** `ob` with an unknown integer for each quotient and remainder by a term with variables, and what is true of them
    * where the divisor is not zero ([[division]]). Where it is zero the operation has no value and nothing is said of
    * its unknown: a premise that holds there does not depend on it, and a goal is proved for every value of it.
    */
  def undivided(ob: Obligation): Obligation =
    val met = scala.collection.mutable.LinkedHashMap.empty[(Term, Term), (Term, Term)]
    def divided(l: Term, r: Term) =
      met.getOrElseUpdate((l, r), (Term.Var(s"quotient~${met.size}"), Term.Var(s"remainder~${met.size}")))
    def term(t: Term): Term = t match
      case Term.Div(l, r) if variable(r) => divided(term(l), term(r))._1
      case Term.Mod(l, r) if variable(r) => divided(term(l), term(r))._2
      case Term.Add(l, r)                => Term.Add(term(l), term(r))
      case Term.Sub(l, r)                => Term.Sub(term(l), term(r))
      case Term.Mul(l, r)                => Term.Mul(term(l), term(r))
      case _                             => t
    val goal :: hyps = (ob.goal :: ob.hypotheses).map(replaced(_, term)): @unchecked
    val facts = met.toList.flatMap { case ((x, y), (q, r)) =>
      val nonzero = Formula.Cmp(CmpOp.Neq, y, Term.Const(0))
      division(x, y, signed = true)(q, r).map(Formula.Implies(nonzero, _))
    }
    val unknowns = met.values.toList.flatMap((q, r) => List(q, r)).collect { case Term.Var(n) =>
      n -> Sort.Opaque("integer")
    }
    ob.copy(vars = ob.vars ++ unknowns, hypotheses = hyps ++ facts, goal = goal)

  /** The variables of `ob` whose type has no negative value. */
  def unsigned(ob: Obligation): Set[String] = ob.vars.collect { case (n, t: VarType) if t.lo >= 0 => n }.toSet

  /** `ob` with an unknown integer for each product of variables, and the lemmas that relate them; quotients and
    * remainders first ([[undivided]]). A premise with a product this cannot read (of a division by a constant) is left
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
    val nonNegative = unsigned(ob)
    val positive = found.filter(m => m.size > 2 && m.forall(nonNegative)).map(m =>
      Formula.Cmp(CmpOp.Le, Term.Const(0), Term.Var(product(m)))
    )
    val pairs = found.collect { case m @ List(_, _) => m }.take(maxProducts)
    val lemmas = pairs.flatMap(sign) ++ pairs.combinations(2).flatMap { case List(p, q) => order(p, q); case _ => Nil }
    val kept = lemmas.distinctBy(_._2).take(maxLemmas).map { (factor, lemma) =>
      if nonNegative(factor) then lemma
      else Formula.Implies(Formula.Cmp(CmpOp.Ge, Term.Var(factor), Term.Const(0)), lemma)
    }
    ob.copy(
      vars = ob.vars ++ found.map(product(_) -> Sort.Opaque("integer")),
      hypotheses = hyps ++ values.map((m, p) => Formula.Cmp(CmpOp.Eq, Term.Var(product(m)), sum(p))) ++ positive ++
        kept,
      goal = goal
    )

  /** For `m = a * b`, with `b >= 0` and so for `a`: `m` is `0` where `a` is, at least `b` where `a` is positive, and at
    * most `-b` where it is negative.
    */
  private def sign(m: Monomial): List[(String, Formula)] = m match
    case List(a, b) =>
      List(compared(Side(Some(a), m), Side(None, Nil), b), compared(Side(Some(b), m), Side(None, Nil), a)) ++
        Option.when(a == b)(a -> square(a, m))
    case _ => Nil

  /** For `m = a * a`: `a < 2`, or `2 * a <= m`, so that where a square fits a type, what is near `a` does too. */
  private def square(a: String, m: Monomial): Formula = Formula.Or(
    Formula.Cmp(CmpOp.Lt, Term.Var(a), Term.Const(2)),
    Formula.Cmp(CmpOp.Le, Term.Mul(Term.Const(2), Term.Var(a)), Term.Var(product(m)))
  )

  /** For `a * c` and `b * c` with `c >= 0`: they are ordered as `a` and `b`, `c` apart at least where those differ. */
  private def order(p: Monomial, q: Monomial): List[(String, Formula)] =
    p.distinct.filter(q.contains).map(c =>
      compared(Side(p.diff(List(c)).headOption, p), Side(q.diff(List(c)).headOption, q), c)
    )

  /** One side of a comparison: the factor `by` (`0` for none) and the product `of` it and the common factor. */
  final private case class Side(by: Option[String], of: Monomial):
    def factor: Term = by.fold(Term.Const(0))(Term.Var(_))
    def value: Term = if of.isEmpty then Term.Const(0) else Term.Var(product(of))

  /** `a.factor < b.factor` and `a.value + c <= b.value`, or the other way round, or both equal: true where `c >= 0`. */
  private def compared(a: Side, b: Side, c: String): (String, Formula) =
    def below(x: Side, y: Side) = Formula.And(
      Formula.Cmp(CmpOp.Lt, x.factor, y.factor),
      Formula.Cmp(CmpOp.Le, Term.Add(x.value, Term.Var(c)), y.value)
    )
    val same = Formula.And(Formula.Cmp(CmpOp.Eq, a.factor, b.factor), Formula.Cmp(CmpOp.Eq, a.value, b.value))
    c -> Formula.Or(below(a, b), Formula.Or(same, below(b, a)))

  private def product(m: Monomial): String = m.mkString("*")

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

  private def substituted(p: Poly, names: Map[String, Poly]): Poly =
    p.toList.map { (m, k) =>
      m.map(v => names.getOrElse(v, Map(List(v) -> BigInt(1)))).foldLeft[Poly](Map(Nil -> k))(times)
    }.foldLeft[Poly](Map.empty)(plus)

  private def plus(a: Poly, b: Poly): Poly = (a.keySet ++ b.keySet).map(m =>
    m -> (a.getOrElse(m, BigInt(0)) + b.getOrElse(m, BigInt(0)))
  ).filter(_._2 != 0).toMap

  private def times(a: Poly, b: Poly): Poly =
    (for (m, j) <- a.toList; (n, k) <- b.toList yield Map((m ++ n).sorted -> j * k)).foldLeft[Poly](Map.empty)(plus)

  /** `t` as a sum of products, the variables of `names` as their sums; none where it is not one of `+`, `-` and `*`. */
  private def poly(t: Term, names: Map[String, Poly]): Option[Poly] =
    def both(l: Term, r: Term) = poly(l, names).zip(poly(r, names))
    t match
      case Term.Var(n)    => Some(names.getOrElse(n, Map(List(n) -> BigInt(1))))
      case Term.Const(k)  => Some(if k == 0 then Map.empty else Map(Nil -> k))
      case Term.Add(l, r) => both(l, r).map(plus)
      case Term.Sub(l, r) => both(l, r).map((a, b) => plus(a, b.view.mapValues(-_).toMap))
      case Term.Mul(l, r) => both(l, r).filter((a, b) => a.size * b.size <= maxTerms).map(times)
      case _              => None

  /** `f` with each operand `t` of its comparisons, outside a premise's binders, as `term(t)`. */
  private[prover] def replaced(f: Formula, term: Term => Term): Formula =
    f match
      case Formula.Cmp(op, l, r) => Formula.Cmp(op, term(l), term(r))
      case Formula.Not(g)        => Formula.Not(replaced(g, term))
      case Formula.And(l, r)     => Formula.And(replaced(l, term), replaced(r, term))
      case Formula.Or(l, r)      => Formula.Or(replaced(l, term), replaced(r, term))
      case Formula.Implies(l, r) => Formula.Implies(replaced(l, term), replaced(r, term))
      case Formula.Iff(l, r)     => Formula.Iff(replaced(l, term), replaced(r, term))
      case other                 => other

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
  private[prover] def terms(f: Formula): List[Term] = f match
    case Formula.Cmp(_, l, r) => List(l, r)
    case Formula.Not(g)       => terms(g)
    case other                => Obligation.operands(other).fold(Nil)((l, r) => terms(l) ++ terms(r))
