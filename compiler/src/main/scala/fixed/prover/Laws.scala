package fixed.prover

import fixed.CompilationUnit
import fixed.ast.Trees
import fixed.core.{Type, TypeF, render}
import fixed.typer.Members

/** A prop at the top level as a premise of any goal (`spec/properties.md` Rule P7.2.c): true of all integers its
  * `binders` admit. It has infinitely many instances, so the compiler gives the prover those that `patterns` finds in
  * the goal ([[Laws]]). `others`: the binders of a type the prover does not read, in a prop that a capability states of its
  * members, whose patterns are its calls of them.
  */
final case class Law(name: String, binders: List[(String, IntSort)], body: Formula, others: Set[String] = Set.empty):
  private val names = binders.map(_._1).toSet ++ others

  /** The operations of the body that together name every binder, those of its conclusion first; none where they do not,
    * so that the law has no instance.
    */
  val patterns: List[Term] =
    val read = Laws.operations(Laws.sides(body)).filter(t => others.isEmpty || Laws.isCall(t))
    val (kept, named) = read.foldLeft((List.empty[Term], Set.empty[String])) {
      case ((ps, had), t) =>
        val here = Obligation.names(t)
        if here.subsetOf(had) then (ps, had) else (t :: ps, had ++ here)
    }
    if named == names then kept.reverse else Nil

  /** Whether the instances of the law depend on a quotient or a remainder. */
  def divides: Boolean = Laws.divisors(body).nonEmpty

  /** The body where the binders are `at`: for a binder of a limited type only where its value is in the range, and for
    * `/` and `%` only where the divisor is not zero, since they have no value there.
    */
  def instance(at: Map[String, Term]): Formula =
    val ranges = binders.collect { case (n, t: VarType) =>
      Formula.And(Formula.Cmp(CmpOp.Le, Term.Const(t.lo), at(n)), Formula.Cmp(CmpOp.Le, at(n), Term.Const(t.hi)))
    }
    val conditions = body match
      case Formula.Implies(l, _) => Laws.conjuncts(l)
      case _                     => Nil
    val nonzero = Laws.divisors(body).map(Formula.Cmp(CmpOp.Neq, _, Term.Const(0))).filterNot(conditions.contains)
    val whole = (nonzero :+ body).reduceRight(Formula.Implies(_, _))
    (ranges :+ Laws.substituted(whole, at)).reduceRight(Formula.Implies(_, _))

/** The instances of laws a goal is given. A pattern is matched against the goal's operations and its premises', up to
  * the order of `+` and `*`; a binder stands for any part of a sum or a product, so `(z * h + y) * w + x` is a
  * `z * h + y` twice. The operations the instances bring in are matched once more. The order is that of the goal, its
  * premises and the laws, so every machine gives the same instances.
  */
object Laws:
  /** ponytail: the most instances of a round of matching, and factors of a product matched; the rest is left out. */
  private val (maxInstances, maxParts) = (12, 5)

  /** `ob` with the instances of `laws` it matches as premises, and the laws they are of; none without a match. */
  def applied(laws: List[Law], ob: Obligation): Option[(Obligation, List[String])] =
    val found = instances(laws, ob)
    Option.when(found.nonEmpty)(
      (ob.copy(hypotheses = ob.hypotheses ++ found.map(_._2)), found.map(_._1.name).distinct)
    )

  /** The props at the top level of `unit` that are laws, in their order: over integers alone, by a type or by bounds of
    * the prelude, and of `+`, `-`, `*`, `/`, `%` and comparisons. A capability of the program may have props that the integers
    * break, so a prop over one says nothing of them.
    */
  def declared(unit: CompilationUnit): List[(Trees.PropDecl, Law)] =
    val prelude = unit.symbols.prelude.values.toSet
    def known(t: Type): Boolean = !t.any {
      case TypeF.TypeRefF(id, _)                   => !Members.boundsOf(unit.symbols, id).forall(known)
      case TypeF.CapRefF(id, _, _) if !prelude(id) => true
    }
    Props.declaredIn(unit.items).flatMap { p =>
      val binders = Trees.subtrees(p.body).collect { case f: Trees.ForallExpr => f.binders }.flatten
      val typed = binders.flatMap(unit.typeOf).forall(known)
      val lowered = PropBody.lowered(unit, p.body, Ambient(None, None)).toOption.filter(_ => typed)
      lowered.flatMap(b => of(p.name, b.vars, b.value)).map(p -> _)
    }

  /** The props of the capability `d`, typed in `unit`, as laws at its `Self`, or at the type `at`. */
  def ofCap(unit: CompilationUnit, d: Trees.CapDecl, at: Option[Type] = None): List[Law] =
    val self = unit.symbols.prelude.get(d.name).map(Premises.capSelf(unit, _))
    Props.declaredIn(d.body).flatMap(p =>
      PropBody.lowered(unit, p.body, Ambient(self, at)).toOption
        .map(b => Law(p.name, b.vars.collect { case (n, t: IntSort) => n -> t }, b.value))
    )

  /** The prop `p` of a capability, typed in `unit` with `self` as its `Self`, as a law of the members it calls, each
    * named `Self.Cap.member`.
    */
  def ofMembers(unit: CompilationUnit, p: Trees.PropDecl, self: Type): Option[Law] =
    PropBody.lowered(unit, p.body, Ambient(Some(self), None)).toOption.map { b =>
      val own = unit.symbols.render(self) + "."
      val body = renamed(b.value, f => if f.startsWith(own) then s"Self.${f.drop(own.length)}" else f)
      over(p.name, b.vars, body)
    }.filter(l => l.others.nonEmpty && calls(l.body).nonEmpty)

  /** The laws that the prelude's `Integral` states of its members (`spec/stdlib.md` Rule S4.9.k), at each integer type
    * whose members `ob` calls.
    */
  def ofIntegers(ob: Obligation): List[Law] =
    val called = (ob.goal :: ob.hypotheses).flatMap(calls).map(_.fn.takeWhile(_ != '.')).distinct
    called.flatMap(fixed.typer.TyperPhase.memberLaws.getOrElse(_, Nil))

  /** The calls in `f`, each before those in its arguments. */
  def calls(f: Formula): List[Term.App] = operations(Products.terms(f)).collect { case a: Term.App => a }

  private[prover] def isCall(t: Term): Boolean = t match
    case _: Term.App => true
    case _           => false

  /** `f` with the functions its calls name renamed by `name`. */
  def renamed(f: Formula, name: String => String): Formula =
    def in(t: Term): Term = Products.mapped(t) {
      case Term.App(g, as, r) => Term.App(name(g), as.map(in), r)
    }
    Products.replaced(f, in)

  private def of(name: String, vars: List[(String, Sort)], body: Formula): Option[Law] =
    val binders = vars.collect { case (n, t: IntSort) if t != VarType.Bool => n -> t }
    val arithmetic = Obligation.theoryFree(Obligation(binders, Nil, Products.replaced(body, multiplied)))
    Option.when(binders.size == vars.size && binders.nonEmpty && arithmetic)(Law(name, binders, body))

  /** `t` with a product for each quotient and remainder, which the instances of a law give the prover as unknowns. */
  private def multiplied(t: Term): Term = Products.mapped(t) {
    case Term.Div(l, r) => Term.Mul(multiplied(l), multiplied(r))
    case Term.Mod(l, r) => Term.Mul(multiplied(l), multiplied(r))
  }

  /** What `f` divides by, but for constants other than 0. */
  private[prover] def divisors(f: Formula): List[Term] = operations(Products.terms(f)).collect {
    case Term.Div(_, r) => r
    case Term.Mod(_, r) => r
  }.filterNot(Obligation.constant(_).exists(_ != 0)).distinct

  private def instances(laws: List[Law], ob: Obligation): List[(Law, Formula)] =
    val known = ob.hypotheses.flatMap(conclusions)
    val values = known.collect { case Formula.Cmp(CmpOp.Eq, Term.Var(v), t) if operations(List(t)).nonEmpty => v -> t }
    val stated = (known ++ known.map(substituted(_, values.toMap))).map(shape).toSet
    val unsigned = Products.unsigned(ob)
    def holds(c: Formula): Boolean = byType(c, unsigned) || stated(shape(c))

    /** The conditions of an instance that no premise states: one with fewer is nearer to a proof. */
    def unstated(f: Formula): Int = f match
      case Formula.Implies(l, r) => conjuncts(l).count(!holds(_)) + unstated(r)
      case _                     => 0
    def round(formulas: List[Formula]) =
      val targets = operations(formulas.flatMap(Products.terms)).distinct
      matching(laws, targets).sortBy((_, f) => unstated(f)).take(maxInstances)
    val first = round(ob.goal :: ob.hypotheses)
    if first.isEmpty then Nil else (first ++ round(ob.goal :: ob.hypotheses ++ first.map(_._2))).distinct

  /** The instances of `laws` whose patterns are among `targets`. */
  def matching(laws: List[Law], targets: List[Term]): List[(Law, Formula)] =
    val found =
      for
        law <- laws
        at <- bindings(law, targets)
        instance = law.instance(at) if !trivial(instance)
      yield law -> instance
    found.distinct

  /** What the binders of `law` are where its patterns are among `targets`. */
  private[prover] def bindings(law: Law, targets: List[Term]): List[Map[String, Term]] =
    if law.patterns.isEmpty then Nil
    else
      law.patterns.foldLeft(List(Map.empty[String, Term])) { (found, p) =>
        found.flatMap(b => targets.flatMap(matched(p, _, b))).distinct
      }

  /** The premise `name` that states `f` as a law. */
  private[prover] def stated(name: String, f: Formula): Option[Law] = f match
    case Formula.All(binders, body) => Some(over(name, binders, body))
    case _                          => None

  /** `body` as a law of `vars`, whatever their sorts. */
  private[prover] def over(name: String, vars: List[(String, Sort)], body: Formula): Law =
    val integers = vars.collect { case (n, t: IntSort) if t != VarType.Bool => n -> t }
    Law(name, integers, body, vars.map(_._1).toSet -- integers.map(_._1))

  /** Whether `t` is not negative because the variables `unsigned` are not. */
  private def nonNegative(t: Term, unsigned: Set[String]): Boolean = t match
    case Term.Var(n)    => unsigned(n)
    case Term.Const(k)  => k >= 0
    case Term.Add(l, r) => nonNegative(l, unsigned) && nonNegative(r, unsigned)
    case Term.Mul(l, r) => nonNegative(l, unsigned) && nonNegative(r, unsigned)
    case _              => false

  /** Whether `c` says of a term that it is not negative, which its type says. */
  private def byType(c: Formula, unsigned: Set[String]): Boolean = c match
    case Formula.Cmp(CmpOp.Le, Term.Const(k), t) if k == 0 => nonNegative(t, unsigned)
    case _                                                 => false

  /** `f` without the conditions that are `known` or that the types of the variables `unsigned` give ([[byType]]); none
    * where those give the conclusion or exclude a condition.
    */
  def settled(f: Formula, unsigned: Set[String], known: Set[Formula] = Set.empty): Option[Formula] = f match
    case Formula.Implies(l, r) if !conjuncts(l).exists(excluded(_, unsigned)) =>
      val left = conjuncts(l).filterNot(c => known(c) || byType(c, unsigned)).reduceOption(Formula.And(_, _))
      settled(r, unsigned, known).map(g => left.fold(g)(Formula.Implies(_, g)))
    case _: Formula.Implies => None
    case Formula.And(l, r)  =>
      List(l, r).flatMap(settled(_, unsigned, known)).reduceOption(Formula.And(_, _))
    case _ => Option.when(!byType(f, unsigned))(f)

  private def excluded(c: Formula, unsigned: Set[String]): Boolean = c match
    case Formula.Cmp(CmpOp.Lt, t, Term.Const(k)) if k <= 0 => nonNegative(t, unsigned)
    case _                                                 => false

  /** The same text for formulas that differ in the order of `&&`, `||` and `==`. */
  def alike(f: Formula): String =
    def either(op: String, sides: String*) = sides.sorted.mkString("(", op, ")")
    f match
      case Formula.And(l, r)           => either("&&", alike(l), alike(r))
      case Formula.Or(l, r)            => (disjuncts(l) ++ disjuncts(r)).map(alike).sorted.mkString("(", "||", ")")
      case Formula.Implies(l, r)       => s"(${alike(l)} implies ${alike(r)})"
      case Formula.Cmp(CmpOp.Eq, l, r) => either("==", Obligation.show(l, identity), Obligation.show(r, identity))
      case _                           => Obligation.show(f)

  private def disjuncts(f: Formula): List[Formula] = f match
    case Formula.Or(l, r) => disjuncts(l) ++ disjuncts(r)
    case _                => List(f)

  private[prover] def conjuncts(f: Formula): List[Formula] = f match
    case Formula.And(l, r) => conjuncts(l) ++ conjuncts(r)
    case _                 => List(f)

  /** Whether `f` concludes only on two terms that are the same; one of several cases that do makes the others idle. */
  private def trivial(f: Formula): Boolean = conclusions(f).forall {
    case Formula.Cmp(_, l, r) => same(l, r)
    case Formula.Or(l, r)     => disjuncts(Formula.Or(l, r)).exists(c => conjuncts(c).forall(holding))
    case _                    => false
  }

  private def holding(f: Formula): Boolean = f match
    case Formula.Cmp(CmpOp.Eq | CmpOp.Le | CmpOp.Ge, l, r) => same(l, r)
    case _                                                 => false

  /** What `f` states, under conditions or not. */
  private def conclusions(f: Formula): List[Formula] = f match
    case Formula.Implies(_, r) => conclusions(r)
    case _                     => conjuncts(f).flatMap(g => if g == f then List(g) else conclusions(g))

  /** `f`, the same for a comparison whatever the order of its sums and products. */
  private def shape(f: Formula): Formula = Products.replaced(f, t => Term.Var(sorted(t)))

  /** The operands of the comparisons in `f`, those of a conclusion before its premises'. */
  private[prover] def sides(f: Formula): List[Term] = f match
    case Formula.Implies(l, r) => sides(r) ++ sides(l)
    case other                 => Products.terms(other)

  /** The sums, products, quotients, remainders and calls among `ts` and their parts, each before its parts. */
  private[prover] def operations(ts: List[Term]): List[Term] = ts.flatMap {
    case t @ Term.Div(l, r) => t :: operations(List(l, r))
    case t @ Term.Mod(l, r) => t :: operations(List(l, r))
    case t: Term.App        => t :: operations(t.args)
    case t: Term.Ctor       => operations(t.args)
    case t: Term.Field      => operations(List(t.arg))
    case Term.Ite(c, a, b)  => operations(Products.terms(c) ++ List(a, b))
    case t                  =>
      val parts = if summands(t).size > 1 then summands(t).map(_._2) else factors(t)
      if parts.size > 1 then t :: operations(parts) else Nil
  }

  /** `t` as a sum: each summand with whether it is added. */
  private def summands(t: Term): List[(Boolean, Term)] = t match
    case Term.Add(l, r) => summands(l) ++ summands(r)
    case Term.Sub(l, r) => summands(l) ++ summands(r).map((plus, x) => (!plus, x))
    case _              => List(true -> t)

  private def factors(t: Term): List[Term] = t match
    case Term.Mul(l, r) => factors(l) ++ factors(r)
    case _              => List(t)

  private def total(parts: List[(Boolean, Term)]): Term =
    val (added, taken) = parts.partition(_._1)
    val sum = added.map(_._2).reduceOption(Term.Add(_, _)).getOrElse(Term.Const(0))
    taken.foldLeft(sum)((s, p) => Term.Sub(s, p._2))

  /** Whether two terms are one sum of products, whatever the order. */
  private def same(a: Term, b: Term): Boolean = a == b || sorted(a) == sorted(b)

  private def sorted(t: Term): String = t match
    case Term.Add(_, _) | Term.Sub(_, _) =>
      summands(t).map((plus, x) => (if plus then "+" else "-") + sorted(x)).sorted.mkString("(", "", ")")
    case Term.Mul(_, _) => factors(t).map(sorted).sorted.mkString("*")
    case Term.Div(l, r) => s"(${sorted(l)}/${sorted(r)})"
    case Term.Mod(l, r) => s"(${sorted(l)}%${sorted(r)})"
    case _              => Obligation.show(t, identity)

  private type Binding = Map[String, Term]

  /** The bindings that extend `b` with which the pattern `p` is `t`. */
  private def matched(p: Term, t: Term, b: Binding): List[Binding] = (p, t) match
    case (Term.Var(n), _) => b.get(n) match
        case Some(had) => if same(had, t) then List(b) else Nil
        case None      => List(b.updated(n, t))
    case (Term.Add(_, _) | Term.Sub(_, _), _) => parts(summands(p), summands(t), b)
    case (Term.Mul(_, _), Term.Mul(_, _))     =>
      val (ps, ts) = (factors(p), factors(t))
      if ts.size > maxParts then Nil else products(ps, ts, b)
    case (_: Term.Div, _: Term.Div) | (_: Term.Mod, _: Term.Mod) =>
      Obligation.operands(p).zip(Obligation.operands(t)).toList.flatMap { case ((p1, p2), (t1, t2)) =>
        matched(p1, t1, b).flatMap(matched(p2, t2, _))
      }
    case (Term.App(f, ps, _), Term.App(g, ts, _)) if f == g && ps.sizeCompare(ts) == 0 =>
      ps.zip(ts).foldLeft(List(b)) { case (found, (q, u)) => found.flatMap(matched(q, u, _)) }
    case _ => if p == t then List(b) else Nil

  /** The summands `ps` against `ts`: each is one summand, but a last variable takes all that are left, or 0:
    * `z * h` is `z * h + y` where `y` is 0.
    */
  private def parts(ps: List[(Boolean, Term)], ts: List[(Boolean, Term)], b: Binding): List[Binding] =
    ps.sortBy(p => simple(p._2)) match
      case Nil                                                         => if ts.isEmpty then List(b) else Nil
      case (true, v: Term.Var) :: Nil if ts.isEmpty || ts.exists(_._1) => matched(v, total(ts), b)
      case (plus, p) :: rest                                           =>
        ts.indices.toList.filter(ts(_)._1 == plus).flatMap(i =>
          matched(p, ts(i)._2, b).flatMap(parts(rest, ts.patch(i, Nil, 1), _))
        )

  /** The factors `ps` against `ts`: a variable takes any of them, the others one each. */
  private def products(ps: List[Term], ts: List[Term], b: Binding): List[Binding] = ps.sortBy(simple) match
    case Nil                   => if ts.isEmpty then List(b) else Nil
    case (v: Term.Var) :: rest =>
      val sizes = if rest.isEmpty then List(ts.size) else (1 to ts.size - rest.size).toList
      sizes.flatMap(ts.indices.toList.combinations(_)).flatMap { chosen =>
        val left = ts.indices.filterNot(chosen.contains).map(ts).toList
        if chosen.isEmpty then Nil
        else matched(v, chosen.map(ts).reduce(Term.Mul(_, _)), b).flatMap(products(rest, left, _))
      }
    case p :: rest =>
      ts.indices.toList.flatMap(i => matched(p, ts(i), b).flatMap(products(rest, ts.patch(i, Nil, 1), _)))

  /** Whether `p` is a variable, matched after the operations, which leave it less choice. */
  private def simple(p: Term): Boolean = p match
    case _: Term.Var => true
    case _           => false

  private[prover] def substituted(t: Term, at: Binding): Term = Products.mapped(t) {
    case Term.Var(n) if at.contains(n) => at(n)
    case Term.Ite(c, l, r)             => Term.Ite(substituted(c, at), substituted(l, at), substituted(r, at))
  }

  /** `f` with the variables that `at` names as its terms; a `bool` is one that is 1. */
  private[prover] def substituted(f: Formula, at: Binding): Formula = Products.replaced(
    f,
    substituted(_, at),
    n =>
      at.get(n) match
        case None              => Formula.BoolVar(n)
        case Some(Term.Var(m)) => Formula.BoolVar(m)
        case Some(t)           => Formula.Cmp(CmpOp.Eq, t, Term.Const(1))
  )
