package fixed.prover

import java.util.concurrent.atomic.AtomicLong

import scala.util.control.NonFatal

import ap.Signature
import ap.basetypes.IdealInt
import ap.parameters.{GoalSettings, Param, PreprocessingSettings}
import ap.parser.{
  FunctionCollector,
  FunctionEncoder,
  IBoolLit,
  IConstant,
  IExpression,
  IFormula,
  IFunApp,
  IFunction,
  IIntLit,
  INamedPart,
  ITerm,
  ITermITE,
  ITimes,
  InputAbsy2Internal,
  PartName,
  Preprocessing
}
import ap.proof.theoryPlugins.PluginSequence
import ap.proof.{ConstraintSimplifier, ModelSearchProver, SimpleSimplifier}
import ap.terfor.conjunctions.Conjunction
import ap.terfor.linearcombination.LinearCombination
import ap.terfor.{ConstantTerm, TermOrder}
import ap.theories.nia.GroebnerMultiplication
import ap.theories.{Theory, TheoryCollector}
import ap.util.{Debug, LRUCache, Timeout}

/** The static prover (`spec/properties.md` Rule P7.1), over Princess's lower interface, on the calling thread.
  *
  * The budget counts steps (Rule P7.1.a): a step is one call of Princess's check point (`Timeout.check`), counted by the
  * checker this object installs. The count depends only on the obligation and the library's version, never on the
  * machine, the clock or what was proved before. Three things keep it so: each call gets a new `ModelSearchProver` (the
  * shared one keeps a cache of results), the global simplifier's cache is emptied before each call, and the static data
  * Princess computes in class initialisers is computed at start-up (the `locally` block below). Princess's convenience
  * interface (`SimpleAPI`) proves on another thread, which the checker does not reach, so it is not used.
  *
  * An obligation in linear integer arithmetic takes the plain pipeline. One that divides, takes a remainder, branches on
  * a condition, calls an uninterpreted function or binds an opaque value takes the theory pipeline of `TheoriesProbeSuite`
  * (the function encoder, `GroebnerMultiplication` and the theories' axioms), with division truncated toward zero.
  * An obligation whose product of finite domains is small enough is also decided by compile-time enumeration (Rule
  * P7.3) when the solver leaves it open.
  */
object Prover:
  /** The library's version and this translation's (`+3`; raise it when the translation changes); part of the key of a
    * recorded status (Rule P7.1.b).
    */
  val version: String = "princess-2025-06-25+3"

  /** The default budget in steps (Rule P7.1.a). */
  val defaultBudget: Long = 100000

  /** The reason of an `Open` result whose budget ran out. */
  val exhausted: String = "budget exhausted"

  private type FunctionTable = Map[(String, Int), IFunction]

  /** The constants and uninterpreted functions of one translation. */
  final private case class Translation(env: Map[String, ConstantTerm], functions: FunctionTable)

  /** Proves `ob` within `budget` steps. A budget that runs out, an obligation outside the fragment (a product of two
    * variables, a variable not declared or declared twice) and a failure of the library are all `Open`, never an
    * exception. One call at a time: Princess's simplifier cache is global.
    */
  def prove(ob: Obligation, budget: Long): Result = synchronized {
    val consts = ob.vars.map((n, _) => n -> new ConstantTerm(n))
    val env = consts.toMap
    val undeclared = Obligation.mentioned(ob) -- env.keySet
    val safe = budget max 0
    if undeclared.nonEmpty then Result.Open(s"undeclared variable ${undeclared.toList.sorted.mkString(", ")}", 0)
    else if env.size < consts.size then Result.Open("a variable declared twice", 0)
    else
      val result =
        if Obligation.theoryFree(ob) then solve(ob, consts, env, safe, Map.empty, theory = false)
        else solve(ob, consts, env, safe, functionTable(ob), theory = true)
      result match
        case Result.Open(_, 0) if budget > 0 => enumerate(ob).getOrElse(result)
        case other                           => other
  }

  /** Decides `ob` by evaluating every combination of its binders, when their product is at most `maxCases` (Rule
    * P7.3). The combinations are visited in declaration order; `Proved` carries the number of combinations checked and
    * `Refuted` the first counterexample, with the number checked up to and including it. `None` when the obligation
    * mentions an uninterpreted function or an opaque value, or its domain is too large.
    */
  def enumerate(ob: Obligation, maxCases: Long = 1024L): Option[Result] =
    val finite = ob.vars.map {
      case (n, t: VarType)     => Some((n, t))
      case (_, Sort.Opaque(_)) => None
    }
    if finite.exists(_.isEmpty) || Obligation.hasUninterpreted(ob) then None
    else
      val pairs = finite.flatten
      val total = pairs.foldLeft(BigInt(1)) { case (n, (_, t)) => n * (t.hi - t.lo + 1) }
      if total > maxCases then None
      else
        val (count, stop) = each(ob, pairs.map((n, t) => (n, valuesOf(t))), Map.empty, 0L)
        Some(stop.getOrElse(Result.Proved(count)))

  /** One pass over the domains: the number of combinations checked, and the counterexample that stopped it. */
  private def each(
      ob: Obligation,
      domains: List[(String, List[BigInt])],
      values: Map[String, BigInt],
      checked: Long
  ): (Long, Option[Result]) =
    domains match
      case Nil =>
        val count = checked + 1
        if fails(ob, values) then (count, Some(Result.Refuted(values, count))) else (count, None)
      case (n, domain) :: rest =>
        domain.foldLeft((checked, Option.empty[Result])) { (acc, v) =>
          acc match
            case (count, Some(result)) => (count, Some(result))
            case (count, None)         => each(ob, rest, values.updated(n, v), count)
        }

  /** Whether `values` violates `ob`: its hypotheses hold and its goal is false or undefined. */
  private def fails(ob: Obligation, values: Map[String, BigInt]): Boolean =
    Obligation.holds(ob.hypotheses, values) && !Obligation.evalFormula(ob.goal, values).contains(true)

  /** Every value of a finite sort, from `lo` to `hi`. */
  private def valuesOf(t: VarType): List[BigInt] =
    val span = (t.hi - t.lo).toLong
    (0L to span).map(offset => t.lo + offset).toList

  /** The obligation as a claim, then the search, plain or after the theory translation. */
  private def solve(
      ob: Obligation,
      consts: List[(String, ConstantTerm)],
      env: Map[String, ConstantTerm],
      budget: Long,
      functions: FunctionTable,
      theory: Boolean
  ): Result =
    claim(ob, Translation(env, functions)) match
      case Left(reason) => Result.Open(reason, 0)
      case Right(c)     =>
        search(ob, c, TermOrder.EMPTY.extend(consts.map(_._2)), consts, budget, theory)

  /** The obligation as a claim: the ranges of its variables, then its hypotheses, implying its goal. */
  private def claim(ob: Obligation, tr: Translation): Either[String, IFormula] =
    val ranges = ob.vars.collect { case (n, t: VarType) =>
      IConstant(tr.env(n)) >= lit(t.lo) & IConstant(tr.env(n)) <= lit(t.hi)
    }
    for
      hyps <- all(ob.hypotheses.map(formula(_, tr)))
      goal <- formula(ob.goal, tr)
    yield (ranges ++ hyps).foldLeft[IFormula](IBoolLit(true))(_ & _) ==> goal

  /** Searches a countermodel of `claim` within `budget` steps, in linear integer arithmetic or after the theory
    * translation. Only the search counts; the translation does not.
    */
  private def search(
      ob: Obligation,
      claim: IFormula,
      order: TermOrder,
      consts: List[(String, ConstantTerm)],
      budget: Long,
      theory: Boolean
  ): Result =
    val steps = new AtomicLong(0)
    guarded(ob, consts, budget, steps) {
      if theory then
        val (full, newOrder, settings) = theoryClaim(claim, order)
        clearCaches()
        counted(steps, budget)(new ModelSearchProver(settings)(full, newOrder))
      else
        clearCaches()
        counted(steps, budget)(new ModelSearchProver(GoalSettings.DEFAULT)(InputAbsy2Internal(claim, order), order))
    }

  private def guarded(
      ob: Obligation,
      consts: List[(String, ConstantTerm)],
      budget: Long,
      steps: AtomicLong
  )(body: => Conjunction): Result =
    try finish(ob, body, consts, steps, budget)
    catch
      case _: Timeout            => Result.Open(exhausted, used(steps, budget))
      case _: StackOverflowError => Result.Open("prover stack overflow", used(steps, budget))
      case NonFatal(e)           => Result.Open(s"prover failure: ${e.getMessage}", used(steps, budget))

  private def counted[A](steps: AtomicLong, budget: Long)(body: => A): A =
    Debug.enabledAssertions.withValue((_, _) => false) {
      Timeout.withChecker { () =>
        if steps.incrementAndGet() > budget && !initialising then Timeout.raise
      }(body)
    }

  private def used(steps: AtomicLong, budget: Long): Long = math.min(steps.get, budget)

  private def finish(
      ob: Obligation,
      model: Conjunction,
      consts: List[(String, ConstantTerm)],
      steps: AtomicLong,
      budget: Long
  ): Result =
    val spent = used(steps, budget)
    if steps.get > budget then Result.Open(exhausted, spent)
    else if model.isFalse then Result.Proved(spent)
    else if Obligation.hasUninterpreted(ob) then Result.Open("countermodel has uninterpreted symbols", spent)
    else
      val values = completed(ob, countermodel(model, consts))
      if ob.refutedBy(values) then Result.Refuted(values, spent)
      else Result.Open("the countermodel did not check", spent)

  /** `values` with a default for every variable the model left free, so an unconstrained countermodel can still be
    * checked by evaluation; a wrong default fails the check and leaves the result open.
    */
  private def completed(ob: Obligation, values: Map[String, BigInt]): Map[String, BigInt] =
    ob.vars.foldLeft(values) {
      case (acc, (n, t: VarType))     => if acc.contains(n) then acc else acc.updated(n, t.lo)
      case (acc, (n, Sort.Opaque(_))) => if acc.contains(n) then acc else acc.updated(n, BigInt(0))
    }

  /** The model's value for each constant that it solves, by name. */
  private def countermodel(model: Conjunction, consts: List[(String, ConstantTerm)]): Map[String, BigInt] =
    val eqs = model.arithConj.positiveEqs.toMap
    consts.flatMap { (n, c) =>
      eqs.get(c).filter(solved(c, _)).map(lc => n -> -BigInt(lc.constant.bigIntValue))
    }.toMap

  /** Whether the equation `lc = 0` reads `c + k = 0`, giving `c` the value `-k`. */
  private def solved(c: ConstantTerm, lc: LinearCombination): Boolean =
    lc.leadingTerm == c && lc.leadingCoeff.isOne && lc.size == (if lc.constant.isZero then 1 else 2)

  /** Empties the result cache of Princess's global constraint simplifier, which would otherwise carry work from one
    * obligation to the next and make the step count depend on what was proved before.
    */
  private def clearCaches(): Unit =
    val cache = classOf[SimpleSimplifier].getDeclaredField("cache")
    cache.setAccessible(true)
    val backend = classOf[LRUCache[?, ?]].getDeclaredField("backend")
    backend.setAccessible(true)
    val map = backend.get(cache.get(ConstraintSimplifier.FAIR_SIMPLIFIER))
    val _ = map.getClass.getMethod("clear").invoke(map)

  private val walker = StackWalker.getInstance()

  /** Whether one of Princess's class initialisers is running on this thread. The budget is not enforced there: a
    * `Timeout` raised in an initialiser would leave its class unusable for the rest of the process. The steps still
    * count, so the result is open all the same.
    */
  private def initialising: Boolean =
    walker.walk(_.anyMatch(f => f.getMethodName == "<clinit>" && f.getClassName.startsWith("ap.")))

  def all[A](xs: List[Either[String, A]]): Either[String, List[A]] =
    xs.foldRight[Either[String, List[A]]](Right(Nil))((x, acc) => x.flatMap(a => acc.map(a :: _)))

  private def lit(v: BigInt): ITerm = IIntLit(IdealInt(v.bigInteger))

  /** Every uninterpreted function `ob` mentions, as the partial functions the encoder handles. */
  private def functionTable(ob: Obligation): FunctionTable =
    def term(t: Term, acc: FunctionTable): FunctionTable = t match
      case Term.App(fn, args) =>
        val key = (fn, args.size)
        val withFunction =
          if acc.contains(key) then acc else acc.updated(key, new IFunction(fn, args.size, true, false))
        args.foldLeft(withFunction)((acc, arg) => term(arg, acc))
      case Term.Ite(c, a, b)           => term(b, term(a, addFormula(c)(acc)))
      case Term.Var(_) | Term.Const(_) => acc
      case other                       => Obligation.operands(other).fold(acc) { case (l, r) => term(r, term(l, acc)) }
    def addFormula(f: Formula)(acc: FunctionTable): FunctionTable = f match
      case Formula.Lit(_) | Formula.BoolVar(_) => acc
      case Formula.Cmp(_, l, r)                => term(r, term(l, acc))
      case Formula.Not(g)                      => addFormula(g)(acc)
      case other => Obligation.operands(other).fold(acc) { case (l, r) => addFormula(r)(addFormula(l)(acc)) }
    (ob.goal :: ob.hypotheses).foldLeft(Map.empty[(String, Int), IFunction])((acc, f) => addFormula(f)(acc))

  /** `t` in Princess's terms; `Left` with the reason when `t` is outside the fragment. */
  private def term(t: Term, tr: Translation): Either[String, ITerm] = t match
    case Term.Var(n)    => Right(IConstant(tr.env(n)))
    case Term.Const(v)  => Right(lit(v))
    case Term.Add(l, r) => pairWith(l, r, tr)(_ + _)
    case Term.Sub(l, r) => pairWith(l, r, tr)(_ - _)
    case Term.Mul(l, r) =>
      (Obligation.constant(l), Obligation.constant(r)) match
        case (Some(k), _) => term(r, tr).map(ITimes(IdealInt(k.bigInteger), _))
        case (_, Some(k)) => term(l, tr).map(ITimes(IdealInt(k.bigInteger), _))
        case _            => Left("product of two variables")
    case Term.Div(l, r)    => pairWith(l, r, tr)(GroebnerMultiplication.tDiv)
    case Term.Mod(l, r)    => pairWith(l, r, tr)(GroebnerMultiplication.tMod)
    case Term.Ite(c, a, b) =>
      for
        p <- formula(c, tr)
        x <- term(a, tr)
        y <- term(b, tr)
      yield ITermITE(p, x, y)
    case Term.App(fn, args) =>
      for xs <- all(args.map(term(_, tr)))
      yield IFunApp(tr.functions.getOrElse((fn, args.size), new IFunction(fn, args.size, true, false)), xs)

  private def both[A, B](l: Either[String, A], r: Either[String, A])(f: (A, A) => B): Either[String, B] =
    for a <- l; b <- r yield f(a, b)

  /** `l` and `r` in Princess's terms, combined by `f` when both are in the fragment. */
  private def pairWith[A](l: Term, r: Term, tr: Translation)(f: (ITerm, ITerm) => A): Either[String, A] =
    both(term(l, tr), term(r, tr))(f)

  /** `l` and `r` in Princess's formulas, combined by `f` when both are in the fragment. */
  private def formulaPair(
      l: Formula,
      r: Formula,
      tr: Translation
  )(f: (IFormula, IFormula) => IFormula): Either[String, IFormula] =
    both(formula(l, tr), formula(r, tr))(f)

  private def formula(form: Formula, tr: Translation): Either[String, IFormula] = form match
    case Formula.Lit(b)        => Right(IBoolLit(b))
    case Formula.BoolVar(n)    => Right(IConstant(tr.env(n)) === lit(1))
    case Formula.Cmp(op, l, r) =>
      pairWith(l, r, tr) { (a, b) =>
        op match
          case CmpOp.Eq  => a === b
          case CmpOp.Neq => a =/= b
          case CmpOp.Lt  => a < b
          case CmpOp.Le  => a <= b
          case CmpOp.Gt  => a > b
          case CmpOp.Ge  => a >= b
      }
    case Formula.Not(g)        => formula(g, tr).map(!_)
    case Formula.And(l, r)     => formulaPair(l, r, tr)(_ & _)
    case Formula.Or(l, r)      => formulaPair(l, r, tr)(_ | _)
    case Formula.Implies(l, r) => formulaPair(l, r, tr)(_ ==> _)
    case Formula.Iff(l, r)     => formulaPair(l, r, tr)((a, b) => (a ==> b) & (b ==> a))

  /** The theory translation of `claim`: the theories it mentions, the function encoder's predicates, the preprocessing
    * and the theories' axioms in the antecedent. `ModelSearchProver` disproves its input, so the axioms are assumed.
    */
  private def theoryClaim(claim: IFormula, baseOrder: TermOrder): (Conjunction, TermOrder, GoalSettings) =
    val collector = new TheoryCollector
    collector(claim)
    val theories = collector.theories.toList
    val functions = FunctionCollector(claim).toList
    val encoder = new FunctionEncoder(true, true)
    theories.foreach(t => encoder.addTheory(t))
    val relations = functions.map(fun => encoder.addFunction(fun))
    val theoryOrder = theories.foldLeft(baseOrder)((o, t) => t.extend(o))
    val order = relations.foldLeft(theoryOrder) { (o, p) =>
      if o.orderedPredicates.contains(p) then o else o.extendPred(p)
    }
    val signature =
      Signature(Set.empty[ConstantTerm], Set.empty[ConstantTerm], order.orderedConstants, Map.empty, order, theories)
    val (parts, _, newSignature) =
      Preprocessing(INamedPart(PartName.NO_NAME, claim), Nil, signature, PreprocessingSettings.DEFAULT, encoder)
    val joined = IExpression.or(parts.map(_.subformula))
    val internal = Conjunction.conj(InputAbsy2Internal(joined, newSignature.order), newSignature.order)
    val preprocessed = Theory.preprocess(internal, newSignature.theories, newSignature.order)
    val axioms = newSignature.theories
      .flatMap(t => if t.axioms.isTrue then Nil else List(Conjunction.conj(t.axioms, newSignature.order)))
      .toList
    val assumptions = Conjunction.conj(axioms, newSignature.order)
    val full = Conjunction.implies(assumptions, preprocessed, newSignature.order)
    val functional = encoder.predTranslation.keySet.toSet ++ newSignature.theories.flatMap(_.functionalPredicates)
    val matchConfig: Signature.PredicateMatchConfig = newSignature.theories.flatMap(_.predicateMatchConfig).toMap
    val single = newSignature.theories.flatMap(_.singleInstantiationPredicates).toSet
    val plugin = PluginSequence(newSignature.theories.flatMap(_.plugin))
    val settings = Param.THEORY_PLUGIN.set(
      Param.SINGLE_INSTANTIATION_PREDICATES.set(
        Param.PREDICATE_MATCH_CONFIG.set(
          Param.FUNCTIONAL_PREDICATES.set(GoalSettings.DEFAULT, functional),
          matchConfig
        ),
        single
      ),
      plugin
    )
    (full, newSignature.order, settings)

  /** Princess computes static data in class initialisers, once per process, on the thread that first needs it; those
    * steps would count against that obligation alone. Proving these at start-up, with no budget, keeps them out of every
    * count, the theories' initialisers included.
    */
  locally {
    val (x, b) = (Term.Var("x"), Formula.BoolVar("b"))
    val vars = List("x" -> VarType.I64, "b" -> VarType.Bool)
    val small = Formula.Cmp(CmpOp.Lt, Term.Mul(Term.Const(2), x), Term.Const(5))
    val half = Formula.Cmp(CmpOp.Lt, Term.Div(x, Term.Const(2)), x)
    val abs = Term.Ite(Formula.Cmp(CmpOp.Ge, x, Term.Const(0)), x, Term.Sub(Term.Const(0), x))
    val choose = Formula.Cmp(CmpOp.Eq, abs, abs)
    val call = Formula.Cmp(CmpOp.Eq, Term.App("f", List(x)), Term.App("f", List(x)))
    List(Formula.Or(b, Formula.Not(b)), Formula.Or(b, small), half, choose, call).foreach(g =>
      prove(Obligation(vars, Nil, g), Long.MaxValue)
    )
  }
