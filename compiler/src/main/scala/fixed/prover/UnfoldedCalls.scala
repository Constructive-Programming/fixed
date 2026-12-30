package fixed.prover

import fixed.prover.Witness.Definition

/** The value of terms and formulas with variables, as far as the definitions `defs` and the constructors in them give
  * it (`spec/properties.md` Rule P7.2.d): a field of a constructor, a test of one, a comparison of two, and a call by
  * its body. A call of a function that calls itself is its body only where an argument is a constructor of a recursive
  * type and the body then asks nothing more of its arguments' variants, so that each step takes a value apart.
  * `inlines`: whether a call of any other function is its body.
  */
final private[fixed] case class UnfoldedCalls(
    defs: Map[(String, Int), Definition],
    shapes: Obligation,
    inlines: Boolean = true
):
  import UnfoldedCalls.*

  private type Name = (String, Int)

  private val called: Map[Name, Set[Name]] =
    defs.view.mapValues(_.body.fold(t => callsOf(List(t)), f => callsOf(Products.terms(f))).map(name).toSet).toMap

  /** This without the bodies of functions that do not call themselves: their calls stay, for a lemma that names one. */
  lazy val calling: UnfoldedCalls = copy(inlines = false)

  /** The functions that the calls of `from` reach. */
  @annotation.tailrec
  private def reached(from: Set[Name]): Set[Name] =
    val all = from ++ from.flatMap(called.getOrElse(_, Set.empty))
    if all == from then all else reached(all)

  private val recursive: Set[Name] = called.keySet.filter(n => reached(called(n))(n))

  /** Whether `a` calls a function that calls itself. */
  def recurs(a: Term.App): Boolean = recursive(name(a))

  /** Whether an argument of `a` is a constructor of a recursive type that holds a call, so that what `a` asks of it
    * may be what no case says.
    */
  def waits(a: Term.App): Boolean = a.args.exists(t => built(t) && Laws.operations(List(t)).exists(Laws.isCall))

  /** Whether the calls in `f` reach a function that calls itself. */
  def reaches(f: Formula): Boolean = reached(Laws.calls(f).map(name).toSet).exists(recursive)

  /** The functions with a definition that the calls in `f` reach. */
  def uses(f: Formula): Set[String] = reached(Laws.calls(f).map(name).toSet).filter(defs.contains).map(_._1)

  /** `f`, evaluated. */
  def formula(f: Formula): Formula = formula(f, depth)

  /** What `a`, a call, is by its definition, whatever its arguments. */
  def defined(a: Term.App): Option[Formula] = body(a).map(
    _.fold(t => compared(CmpOp.Eq, a, term(t, depth)), g => Formula.Iff(holds(a), formula(g)))
  )

  /** The body of `a`'s function at its arguments. */
  private def body(a: Term.App): Option[Either[Term, Formula]] = defs.get(name(a)).map { d =>
    val at = d.binders.zip(a.args).toMap
    d.body.left.map(Laws.substituted(_, at)).map(Laws.substituted(_, at))
  }

  /** The body of `a`'s function, where it may be read in place of the call. */
  private def read(a: Term.App, fuel: Int): Option[Either[Term, Formula]] =
    if fuel > 0 && (if recurs(a) then a.args.exists(built) else inlines) then body(a) else None

  private def formula(f: Formula, fuel: Int): Formula = Obligation.folded(Products.rewritten(f) {
    case Formula.Cmp(CmpOp.Eq, a: Term.App, Term.Const(k)) if k == 1 =>
      called(a, fuel)(_.toOption)(formula, holds)(Formula.choice)
    case Formula.Cmp(op, l, r) => compared(op, term(l, fuel), term(r, fuel))
    case Formula.Test(d, v, t) => tested(d, v, term(t, fuel))
  })

  private def term(t: Term, fuel: Int): Term = Products.mapped(t) {
    case Term.Ite(c, a, b)      => either(formula(c, fuel), term(a, fuel), term(b, fuel))
    case Term.Field(d, v, f, a) => field(d, v, f, term(a, fuel))
    case a: Term.App            => called(a, fuel)(_.left.toOption)(term, identity)(either)
  }

  /** The call `a` for each value that its arguments may be, joined by `join`: the body that `pick` takes, evaluated by
    * `in`, where it may be read in place of the call, else the call as `stands` has it.
    */
  private def called[A <: Term | Formula](a: Term.App, fuel: Int)(pick: Either[Term, Formula] => Option[A])(
      in: (A, Int) => A,
      stands: Term.App => A
  )(join: (Formula, A, A) => A): A =
    split(a.copy(args = a.args.map(term(_, fuel))))(c =>
      read(c, fuel).flatMap(pick).map(in(_, fuel - 1)).filter(!recurs(c) || decided(_)).getOrElse(stands(c))
    )(join)

  /** Whether `t` is a constructor of a type that holds itself, in a field or in what a field holds. */
  private def built(t: Term): Boolean = t match
    case Term.Ctor(d, _, _) => holding(held(d))(d)
    case _                  => false

  /** The data types of the fields of `d`. */
  private def held(d: String): Set[String] =
    shapes.data.filter(_.name == d).flatMap(_.variants).flatMap(_.fields).collect { case (_, Sort.Data(e)) => e }.toSet

  /** The data types `from` and those that they hold. */
  @annotation.tailrec
  private def holding(from: Set[String]): Set[String] =
    val all = from ++ from.flatMap(held)
    if all == from then all else holding(all)

  /** `x.f` of a value that may be one of several. */
  private def field(d: String, v: String, f: String, x: Term): Term = x match
    case Term.Ctor(_, `v`, args) =>
      shapes.variant(d, v).flatMap(s => args.lift(s.fields.indexWhere(_._1 == f))).getOrElse(Term.Field(d, v, f, x))
    case Term.Ite(c, a, b) => either(c, field(d, v, f, a), field(d, v, f, b))
    case _                 => Term.Field(d, v, f, x)

private[fixed] object UnfoldedCalls:
  /** ponytail: how deep the bodies in a body are read; a function of an integer beside a list may take the list whole
    * again each time.
    */
  private val depth = 8

  private def name(a: Term.App): (String, Int) = (a.fn, a.args.size)

  private def callsOf(ts: List[Term]): List[Term.App] = Laws.operations(ts).collect { case a: Term.App => a }

  private def holds(a: Term): Formula = Formula.Cmp(CmpOp.Eq, a, Term.Const(1))

  private def either(c: Formula, a: Term, b: Term): Term = c match
    case Formula.Lit(v) => if v then a else b
    case _              => if a == b then a else Term.Ite(c, a, b)

  /** Whether `x` tests no variant. */
  private def decided(x: Term | Formula): Boolean = dev.constructive.eo.optics.Plated
    .universe(x)(using Obligation.parts).forall {
      case _: Formula.Test => false
      case _               => true
    }

  private def tested(d: String, v: String, x: Term): Formula = x match
    case Term.Ctor(_, w, _) => Formula.Lit(v == w)
    case Term.Ite(c, a, b)  => Obligation.folded(Formula.choice(c, tested(d, v, a), tested(d, v, b)))
    case _                  => Formula.Test(d, v, x)

  /** `a` for each value that an argument of a data type may be. */
  private def split[A](a: Term.App)(f: Term.App => A)(join: (Formula, A, A) => A): A =
    a.args.zipWithIndex.collectFirst { case (Term.Ite(c, x, y), i) if known(x) || known(y) => (c, x, y, i) } match
      case Some((c, x, y, i)) =>
        val at = (t: Term) => split(a.copy(args = a.args.updated(i, t)))(f)(join)
        join(c, at(x), at(y))
      case None => f(a)

  /** Whether some value of `t` is a constructor, or what a call returns that gives a data value. */
  private def known(t: Term): Boolean = t match
    case _: Term.Ctor      => true
    case Term.Ite(_, a, b) => known(a) || known(b)
    case _                 => Obligation.returnsData(t)

  /** `l op r`: of two constructors by their fields, and of a value that may be one of several for each. */
  private def compared(op: CmpOp, l: Term, r: Term): Formula = (op, l, r) match
    case (CmpOp.Neq, _, _)                                    => Formula.Not(compared(CmpOp.Eq, l, r))
    case (_, Term.Const(a), Term.Const(b))                    => Formula.Lit(op.holds(a.compare(b)))
    case (CmpOp.Eq, _, _) if l == r                           => Formula.Lit(true)
    case (CmpOp.Eq, Term.Ctor(_, v, as), Term.Ctor(_, w, bs)) =>
      if v != w then Formula.Lit(false)
      else as.zip(bs).map(compared(CmpOp.Eq, _, _)).foldLeft[Formula](Formula.Lit(true))(Formula.And(_, _))
    case (_, Term.Ite(c, a, b), _) if fixed(a) || fixed(b) || known(r) =>
      Formula.choice(c, compared(op, a, r), compared(op, b, r))
    case (_, _, Term.Ite(c, a, b)) if fixed(a) || fixed(b) || known(l) =>
      Formula.choice(c, compared(op, l, a), compared(op, l, b))
    case _ => Formula.Cmp(op, l, r)

  /** Whether `t` is a constant, or a data value ([[known]]). */
  private def fixed(t: Term): Boolean = t match
    case _: Term.Const => true
    case _             => known(t)
