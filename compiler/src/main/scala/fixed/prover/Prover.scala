package fixed.prover

import java.nio.charset.StandardCharsets.UTF_8
import java.security.MessageDigest
import java.util.HexFormat
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.atomic.AtomicLong

import scala.collection.mutable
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
  ISortedQuantified,
  ISortedVariable,
  ITerm,
  ITermITE,
  ITimes,
  InputAbsy2Internal,
  PartName,
  Preprocessing
}
import ap.proof.theoryPlugins.PluginSequence
import ap.proof.{ConstraintSimplifier, ModelSearchProver, SimpleSimplifier}
import ap.terfor.conjunctions.{Conjunction, Quantifier}
import ap.terfor.linearcombination.LinearCombination
import ap.terfor.{ConstantTerm, TermOrder}
import ap.theories.nia.GroebnerMultiplication
import ap.theories.{ADT, Theory, TheoryCollector}
import ap.types.Sort as PrincessSort
import ap.util.{Debug, LRUCache, Timeout}
import dev.constructive.eo.optics.Plated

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
  * a condition, calls an uninterpreted function, binds an opaque or data value or carries a premise takes the theory
  * pipeline of `TheoriesProbeSuite` (the function encoder, `GroebnerMultiplication`, the data types' `ADT` and the
  * theories' axioms), with division truncated toward zero. An obligation whose product of finite domains is small
  * enough is also decided by compile-time enumeration (Rule P7.3) when the solver leaves it open.
  *
  * A data type's `ADT` is built from its [[DataSort]] shapes alone, before the search and outside its count, and is
  * cached by the shapes, so the same shapes give the same instance whatever was proved first; its sorts and
  * constructors are named after a hash of the shapes, so two shape sets never share a name in Princess's registry.
  * A premise is instantiated at the goal's ground terms ([[premise]]).
  */
object Prover:
  /** The library's version and this translation's (the number after `+`; raise it when the translation, the forms in which
    * a range goal is asked ([[Products]], [[Laws]], `GoalProof`) or what a status means changes); part of the key of a
    * recorded status (Rule P7.1.b).
    */
  val version: String = "princess-2026-05-20+33"

  /** The default budget in steps (Rule P7.1.a). */
  val defaultBudget: Long = 100000

  /** The reason of an `Open` result whose budget ran out. */
  val exhausted: String = "budget exhausted"

  /** The reason of an open result whose search ended, with a countermodel that no value of the variables checks. */
  val unchecked: String = "countermodel has uninterpreted symbols"

  private type FunctionTable = Map[(String, Int), IFunction]

  /** The terms of the variables by name (a constant, or a bound variable for a data value), the constants, the
    * uninterpreted functions and the data types of one translation.
    */
  final private case class Translation(
      env: Map[String, ITerm],
      functions: FunctionTable,
      data: DataTable
  )

  /** Princess's ADT for one shape set: the sort of each data spelling, and its constructors, selectors and testers. */
  final private case class DataTable(
      adt: Option[ADT],
      sorts: Map[String, PrincessSort],
      ctors: Map[(String, String), IFunction],
      selectors: Map[(String, String, String), IFunction],
      ctorIds: Map[(String, String), Int]
  )

  /** The largest finite domain that enumeration tries, in cases (Rule P7.3). */
  val cutoff: Long = 1024

  /** One obligation to decide: its constants by name, its translation and its budget in steps. */
  final private case class Goal(ob: Obligation, consts: List[(String, ConstantTerm)], tr: Translation, budget: Long)

  /** Proves `ob` within `budget` steps. A budget that runs out, an obligation outside the fragment (a product of two
    * variables, a variable not declared or declared twice, a data type without a representable shape) and a failure of
    * the library are all `Open`, never an exception. A goal that is a hypothesis takes no step
    * ([[Obligation.assumed]]). A counterexample of data values is searched for first
    * ([[witness]]). What the solver leaves open over a small finite domain,
    * enumeration decides within the rest of the budget, or leaves open as out of budget, never as outside the
    * fragment, so that `props.lock` does not keep it (Rule P7.3). One call at a time: Princess's simplifier cache is
    * global.
    */
  def prove(ob: Obligation, budget: Long): Result = synchronized { primed; decided(ob, budget) }

  private def decided(ob: Obligation, budget: Long): Result =
    val safe = budget max 0
    failSafe(prepare(ob, safe)) {
      case Left(reason) =>
        witness(ob, safe).fold(Result.Open(reason, 0)) {
          case Result.Open(_, spent) => Result.Open(reason, spent)
          case found                 => found
        }
      case Right(_) if Obligation.assumed(ob) => Result.Proved(0)
      case Right(g)                           =>
        witness(ob, safe) match
          case Some(refuted: Result.Refuted) => refuted
          case tried                         =>
            val first = tried.fold(0L)(_.steps)
            after(first)(solve(g.copy(budget = safe - first), theory = !Obligation.theoryFree(ob)) match
              case open @ Result.Open(_, spent) => enumerate(ob, safe - first - spent).fold(open)(after(spent))
              case other                        => other)
    }

  /** `f(a)`, or `Open` with no step if the translation throws: the prover never fails the compile. */
  private def failSafe[A](a: => A)(f: A => Result): Result =
    try f(a)
    catch case NonFatal(e) => Result.Open(s"prover failure: ${e.getMessage}", 0)

  /** Whether `ob` is in the fragment: its translation succeeds, without a search. `Props` uses it to skip a premise
    * that could not be translated, rather than leave the whole prop open.
    */
  def translates(ob: Obligation): Either[String, Unit] = synchronized {
    primed
    try prepare(ob, 0).flatMap(g => claim(ob, g.tr).map(_ => ()))
    catch case NonFatal(e) => Left(s"prover failure: ${e.getMessage}")
  }

  /** The constants of `ob` and its translation, or the reason it is outside the fragment. The data values are the
    * variables `0`, `1`, … in their order in `ob.vars`, bound by the claim's universal quantifier.
    */
  private def prepare(ob: Obligation, budget: Long): Either[String, Goal] =
    val named = ob.vars.map(_._1)
    val undeclared = (Obligation.mentioned(ob) -- named).toList.sorted
    val refused = (ob.goal :: ob.hypotheses).flatMap(formulaTerms).collectFirst {
      case a: Term.App if Obligation.returnsData(a) => s"`${a.fn}` calls itself"
    }.orElse(Option.when(undeclared.nonEmpty)(s"undeclared variable ${undeclared.mkString(", ")}"))
      .orElse(Option.when(named.distinct.size < named.size)("a variable declared twice"))
    refused.toLeft(()).flatMap { _ =>
      val consts = ob.vars.collect { case (n, s) if !isData(s) => n -> new ConstantTerm(n) }
      val data = ob.vars.collect { case (n, Sort.Data(name)) => (n, name) }
      dataTable(ob.data).flatMap { table =>
        all(data.zipWithIndex.map { case ((n, name), i) =>
          table.sorts.get(name).toRight(s"data type $name is not declared").map(x => n -> ISortedVariable(i, x))
        }).map { bound =>
          val env = consts.map((n, c) => n -> IConstant(c)) ++ bound
          Goal(ob, consts, Translation(env.toMap, functionTable(ob), table), budget)
        }
      }
    }

  private def isData(s: Sort): Boolean = s match
    case Sort.Data(_) => true
    case _            => false

  private def isPremise(f: Formula): Boolean = f match
    case Formula.All(_, _) => true
    case _                 => false

  /** A counterexample with data values or calls that the solver's countermodel cannot show ([[Witness]]), tried
    * before the solver, whose search may spend the budget: its cases count against the budget either way.
    */
  private def witness(ob: Obligation, budget: Long): Option[Result] =
    if ob.free && Obligation.hasUninterpreted(ob) then Witness.search(ob, budget) else None

  /** `r` with `spent` steps more. */
  private[fixed] def after(spent: Long)(r: Result): Result = r match
    case Result.Proved(n)       => Result.Proved(spent + n)
    case r: Result.Refuted      => r.copy(steps = spent + r.steps)
    case Result.Open(reason, n) => Result.Open(reason, spent + n)

  /** Decides `ob` by evaluating every combination of its binders, when their product is at most `maxCases` (Rule
    * P7.3), each case one step of `budget`. The combinations are visited in declaration order: `Proved` when every one
    * holds, with the number checked; `Refuted` at the first whose hypotheses hold and whose goal is false, with the
    * number checked up to it; `Open` at the first whose goal has no value (an uninterpreted call), or when the cases
    * would exceed the budget, with the budget's steps. `None` when the obligation binds an opaque value or calls an
    * uninterpreted function, or its domain is too large.
    */
  def enumerate(ob: Obligation, budget: Long, maxCases: Long = cutoff): Option[Result] =
    val finite = ob.vars.collect { case (n, t: VarType) => (n, t) }
    val total = finite.foldLeft(BigInt(1)) { case (n, (_, t)) => n * (t.hi - t.lo + 1) }
    Option.when(finite.size == ob.vars.size && !Obligation.hasUninterpreted(ob) && total <= maxCases) {
      val cases = combinations(finite).map(values => (values, verdict(ob, values))).zipWithIndex
      cases.find { case ((_, holds), i) => i >= budget || !holds.contains(true) } match
        case None                             => Result.Proved(total.toLong)
        case Some((_, i)) if i >= budget      => Result.Open(exhausted, budget)
        case Some(((values, Some(false)), i)) => Result.Refuted(values, i + 1)
        case Some((_, i))                     => Result.Open("an operation without a value", i + 1)
    }

  /** Whether `ob` holds of `values`: true where a hypothesis fails, else the goal's value. */
  private def verdict(ob: Obligation, values: Map[String, BigInt]): Option[Boolean] =
    if Obligation.holds(ob.hypotheses, values) then Obligation.evalFormula(ob.goal, values) else Some(true)

  /** Every combination of the domains' values, the first variable varying slowest. */
  private def combinations(domains: List[(String, VarType)]): Iterator[Map[String, BigInt]] =
    domains.foldLeft(Iterator(Map.empty[String, BigInt])) { case (acc, (n, t)) =>
      acc.flatMap(m => Iterator.iterate(t.lo)(_ + 1).take((t.hi - t.lo + 1).toInt).map(m.updated(n, _)))
    }

  /** The obligation as a claim, then the search, plain or after the theory translation. */
  private def solve(g: Goal, theory: Boolean): Result =
    claim(g.ob, g.tr) match
      case Left(reason) => Result.Open(reason, 0)
      case Right(c)     => search(g, c, theory)

  /** The obligation as a claim: the ranges of its finite variables and of the integer fields of its data values, then
    * its hypotheses with the ranges of its calls ([[withCallRanges]]), implying its goal, under a universal quantifier
    * over its data values. A field of a constructor applied in the prop gets no range (author's choice): the prover does
    * not check that the constructor's arguments fit the fields' types.
    */
  private def claim(ob: Obligation, tr: Translation): Either[String, IFormula] =
    val ranges = ob.vars.collect { case (n, t: VarType) => inRange(tr.env(n), t) }
    val fields = ground(ob).collect { case f: Term.Field => f }.flatMap { f =>
      sortOf(ob, f).collect { case v: VarType => term(f, tr).map(inRange(_, v)) }
    }
    for
      fieldRanges <- all(fields)
      hyps <- all(withCallRanges(ob).map(hypothesis(_, ob, tr))).map(fieldRanges ++ _)
      goal <- formula(ob.goal, tr)
      body = (ranges ++ hyps).foldLeft[IFormula](IBoolLit(true))(_ & _) ==> goal
      data = ob.vars.collect { case (n, Sort.Data(_)) => tr.env(n) }.collect { case v: ISortedVariable => v }
    yield data.foldLeft(body)((f, v) => ISortedQuantified(Quantifier.ALL, v.sort, f))

  private def inRange(c: ITerm, t: VarType): IFormula = c >= lit(t.lo) & c <= lit(t.hi)

  /** `ob`'s hypotheses with the range of every call with a declared integer result type (owner's decision of
    * 2026-11-26): beside the goal and the other hypotheses for the calls they name, and inside a premise for the calls
    * its body names, so that each instance carries them. A function whose calls disagree on the range gets none.
    */
  private def withCallRanges(ob: Obligation): List[Formula] =
    val agreed = (ob.goal :: ob.hypotheses).flatMap(formulaTerms).collect { case a: Term.App =>
      (a.fn, a.args.size) -> a.result.collect { case t: VarType => t }
    }.groupMapReduce(_._1)(_._2)((x, y) => if x == y then x else None)
    def ranges(f: Formula): List[Formula] =
      for
        case a: Term.App <- formulaTerms(f).distinct
        t <- agreed((a.fn, a.args.size))
      yield Formula.And(Formula.Cmp(CmpOp.Ge, a, Term.Const(t.lo)), Formula.Cmp(CmpOp.Le, a, Term.Const(t.hi)))
    val inPremises = ob.hypotheses.map {
      case Formula.All(binders, body) => Formula.All(binders, ranges(body).foldRight(body)(Formula.And(_, _)))
      case other                      => other
    }
    inPremises ++ (ob.goal :: ob.hypotheses.filterNot(isPremise)).flatMap(ranges)

  /** A hypothesis: a premise over its own binders, anything else as it stands. */
  private def hypothesis(f: Formula, ob: Obligation, tr: Translation): Either[String, IFormula] =
    f match
      case Formula.All(binders, body) => premise(binders, body, ob, tr)
      case other                      => formula(other, tr)

  /** A premise (Rule P7.2), instantiated: each binder at every ground term of its sort that the goal and the other
    * hypotheses name, at most [[maxInstances]] combinations in a fixed order. An instance of a universal statement is
    * implied by it where the values are there ([[Obligation.present]]), so this only weakens the hypothesis; and the
    * claim stays free of quantifiers, so that the search for a countermodel ends and its steps stay cheap (a quantified
    * premise made each step slower than the last). A premise whose binder has no ground term contributes nothing; one
    * that names a variable besides its binders leaves the obligation outside the fragment (`prepare`).
    */
  private def premise(
      binders: List[(String, Sort)],
      body: Formula,
      ob: Obligation,
      tr: Translation
  ): Either[String, IFormula] =
    val defines = ob.definitions.contains(Formula.All(binders, body))
    val combos = instances(binders, if defines then built(ob) else ground(ob), ob).take(maxInstances)
    all(combos.map { combo =>
      for
        env <- all(combo.map((n, t) => term(t, tr).map(n -> _)))
        there <- all((if defines then Nil else Obligation.present(combo.map(_._2))).map(formula(_, tr)))
        says <- formula(body, tr.copy(env = tr.env ++ env))
      yield there.foldRight(says)(_ ==> _)
    }).map(_.foldLeft[IFormula](IBoolLit(true))(_ & _))

  /** The most instances of one premise. */
  private val maxInstances: Int = 64

  /** Every combination of the ground terms of the obligation at each binder's sort, the first binder varying slowest;
    * none when a binder has no ground term.
    */
  private def instances(binders: List[(String, Sort)], terms: List[Term], ob: Obligation): List[List[(String, Term)]] =
    binders.foldLeft(List(List.empty[(String, Term)])) { case (combos, (n, sort)) =>
      val values = terms.filter(sortOf(ob, _).contains(sort)).take(maxTerms)
      for combo <- combos; v <- values yield combo :+ (n -> v)
    }

  /** The most terms a binder of a premise stands for, the first in order of appearance. */
  private val maxTerms = 8

  /** The [[ground]] terms, then every other data value that a constructor builds: a definition gives its function a
    * value at each, whether the constructor's arguments fit or not, and says nothing of any other function.
    */
  private def built(ob: Obligation): List[Term] =
    (ground(ob) ++ (ob.goal :: ob.hypotheses.filterNot(isPremise)).flatMap(formulaTerms).collect {
      case c: Term.Ctor => c
    }).distinct

  /** The values the goal and the hypotheses that are not premises name: the variables, the fields read from a value,
    * and a constructor applied to values that fit its fields. A constructor applied to an integer that is not known to fit its
    * field's type (`R.R(a + 1)`) builds no value of the type, nor does one of a type with an invariant: the invariant
    * may hold only under a condition the term stands under (`if x > 0: Pos.Pos(x).k …`), which an instance does not
    * have.
    */
  private def ground(ob: Obligation)
      : List[Term] = (ob.goal :: ob.hypotheses.filterNot(isPremise)).flatMap(formulaTerms).distinct.filter(isValue(
    ob,
    _
  ))

  private def isValue(ob: Obligation, t: Term): Boolean = t match
    case Term.Var(_)                 => true
    case Term.Field(_, _, _, inside) => isValue(ob, inside)
    case Term.Ctor(d, v, args)       =>
      val fields = ob.variant(d, v).fold(Nil)(_.fields.map(_._2))
      !ob.data.exists(s => s.name == d && s.guarded) && fields.size == args.size &&
      args.zip(fields).forall((a, f) => fits(ob, a, f))
    case _ => false

  /** Whether `a` is a value of the field sort `f`: a constant in its range, or a value whose sort lies within it. */
  private def fits(ob: Obligation, a: Term, f: Sort): Boolean = (a, f) match
    case (Term.Const(k), ft: VarType)                    => ft.contains(k)
    case (Term.App(_, _, Some(t: VarType)), ft: VarType) => ft.holds(t)
    case (_, ft: VarType)                                =>
      isValue(ob, a) && sortOf(ob, a).exists { case vt: VarType => ft.lo <= vt.lo && vt.hi <= ft.hi; case _ => false }
    case _ => isValue(ob, a) && sortOf(ob, a).contains(f)

  /** Every term `f` mentions, outermost first; a `bool` variable as a term. */
  private[fixed] def formulaTerms(f: Formula): List[Term] =
    Plated.universe(f: Term | Formula)(using Obligation.parts).collect {
      case t: Term            => t
      case Formula.BoolVar(n) => Term.Var(n)
    }

  /** The sort of a term, when the obligation determines it: a variable's, a constructor's data type, a field's. */
  private def sortOf(ob: Obligation, t: Term): Option[Sort] = t match
    case Term.Var(n)                   => ob.vars.collectFirst { case (`n`, s) => s }
    case Term.Ctor(data, _, _)         => Some(Sort.Data(data))
    case Term.Field(data, v, field, _) =>
      ob.variant(data, v).flatMap(_.fields.collectFirst {
        case (`field`, s) => s
      })
    case _ => None

  /** Searches a countermodel of `claim` within `budget` steps, in linear integer arithmetic or after the theory
    * translation. Only the search counts; the translation does not.
    */
  private def search(g: Goal, claim: IFormula, theory: Boolean): Result =
    val (steps, budget) = (new AtomicLong(0), g.budget)
    val order = TermOrder.EMPTY.extend(g.consts.map(_._2))
    guarded(g, steps) {
      if theory then
        val (full, newOrder, settings) = theoryClaim(claim, order)
        clearCaches()
        counted(steps, budget)(new ModelSearchProver(settings)(full, newOrder))
      else
        clearCaches()
        counted(steps, budget)(new ModelSearchProver(GoalSettings.DEFAULT)(InputAbsy2Internal(claim, order), order))
    }

  private def guarded(g: Goal, steps: AtomicLong)(body: => Conjunction): Result =
    try finish(g, body, steps)
    catch
      case _: Timeout            => Result.Open(exhausted, used(steps, g.budget))
      case _: StackOverflowError => Result.Open("prover stack overflow", used(steps, g.budget))
      case NonFatal(e)           => Result.Open(s"prover failure: ${e.getMessage}", used(steps, g.budget))

  private def counted[A](steps: AtomicLong, budget: Long)(body: => A): A =
    Debug.enabledAssertions.withValue((_, _) => false) {
      Timeout.withChecker { () =>
        if steps.incrementAndGet() > budget && !initialising then Timeout.raise
      }(body)
    }

  private def used(steps: AtomicLong, budget: Long): Long = math.min(steps.get, budget)

  private def finish(g: Goal, model: Conjunction, steps: AtomicLong): Result =
    val spent = used(steps, g.budget)
    if steps.get > g.budget then Result.Open(exhausted, spent)
    else if model.isFalse then Result.Proved(spent)
    else if Obligation.hasUninterpreted(g.ob) then Result.Open(unchecked, spent)
    else
      val values = completed(g.ob, countermodel(model, g.consts))
      if g.ob.refutedBy(values) then Result.Refuted(values, spent)
      else Result.Open("the countermodel did not check", spent)

  /** `values` with a default for every variable the model left free, so an unconstrained countermodel can still be
    * checked by evaluation; a wrong default fails the check and leaves the result open.
    */
  private def completed(ob: Obligation, values: Map[String, BigInt]): Map[String, BigInt] =
    ob.vars.foldLeft(values) {
      case (acc, (n, t: VarType))   => if acc.contains(n) then acc else acc.updated(n, t.lo)
      case (acc, (_, Sort.Data(_))) => acc
      case (acc, (n, _))            => if acc.contains(n) then acc else acc.updated(n, BigInt(0))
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
    backend.get(cache.get(ConstraintSimplifier.FAIR_SIMPLIFIER)) match
      case map: mutable.Map[?, ?] => map.clear()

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
  private def functionTable(ob: Obligation)
      : FunctionTable = (ob.goal :: ob.hypotheses).flatMap(formulaTerms).foldLeft(Map.empty[(String, Int), IFunction]) {
    case (acc, Term.App(fn, args, _)) if !acc.contains((fn, args.size)) =>
      acc.updated((fn, args.size), new IFunction(fn, args.size, true, false))
    case (acc, _) => acc
  }

  /** `t` in Princess's terms; `Left` with the reason when `t` is outside the fragment. */
  private def term(t: Term, tr: Translation): Either[String, ITerm] = t match
    case Term.Var(n)    => Right(tr.env(n))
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
    case Term.App(fn, args, _)  => applied(tr.functions.get((fn, args.size)), s"function $fn", args, tr)
    case Term.Ctor(d, v, args)  => applied(tr.data.ctors.get((d, v)), s"constructor $v of $d", args, tr)
    case Term.Field(d, v, f, a) => applied(tr.data.selectors.get((d, v, f)), s"field $f of $v", List(a), tr)

  /** `f` applied to `args`, when the translation declares it. */
  private def applied(f: Option[IFunction], what: String, args: List[Term], tr: Translation): Either[String, ITerm] =
    f.toRight(s"$what is not declared").flatMap(fn => all(args.map(term(_, tr))).map(IFunApp(fn, _)))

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
    case Formula.BoolVar(n)    => Right(tr.env(n) === lit(1))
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
    case Formula.All(_, _)     => Left("a premise inside a formula")
    case Formula.Test(d, v, a) =>
      (tr.data.adt, tr.data.ctorIds.get((d, v))) match
        case (Some(adt), Some(id)) => term(a, tr).map(adt.hasCtor(_, id))
        case _                     => Left(s"variant $v of $d is not declared")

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
    val preprocessed = Theory.preprocess(internal, newSignature.theories, newSignature)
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

  /** The ADT of each shape set, built once: `ADT` registers its theory globally, and it is a function of the shapes. */
  private val adts = new ConcurrentHashMap[List[DataSort], Either[String, DataTable]]

  private val noData = DataTable(None, Map.empty, Map.empty, Map.empty, Map.empty)

  private def dataTable(data: List[DataSort]): Either[String, DataTable] =
    if data.isEmpty then Right(noData) else adts.computeIfAbsent(data, buildDataTable)

  /** Princess's ADT for `data`: one sort per spelling, its variants as constructors, their fields as selectors, and a
    * tester per variant. `Left` when a data type has no variant or a field's sort cannot be one of the ADT's.
    */
  private def buildDataTable(data: List[DataSort]): Either[String, DataTable] =
    val index = data.map(_.name).zipWithIndex.toMap
    val tag = dataTag(data)
    val rows = for (d, i) <- data.zipWithIndex; v <- d.variants yield (d, i, v)
    def ctorName(i: Int, v: String) = s"c${tag}_${i}_${sanitised(v)}"
    def fieldName(i: Int, v: String, f: String) = s"f${tag}_${i}_${sanitised(v)}_${sanitised(f)}"
    def argSort(s: Sort): Either[String, ADT.CtorArgSort] = s match
      case _: (VarType | Sort.Opaque) => Right(ADT.OtherSort(PrincessSort.Integer))
      case Sort.Data(n)               => index.get(n).toRight(s"data type $n is not declared").map(ADT.ADTSort(_))
      case other                      => Left(s"a field of type ${other.spelling} is outside the fragment")
    val signatures = rows.map { (_, i, v) =>
      all(v.fields.map((f, s) => argSort(s).map(fieldName(i, v.name, f) -> _)))
        .map(ctorName(i, v.name) -> ADT.CtorSignature(_, ADT.ADTSort(i)))
    }
    data.find(_.variants.isEmpty) match
      case Some(d) => Left(s"data type ${d.name} has no variants")
      case None    =>
        all(signatures).map { sigs =>
          val adt = new ADT(data.indices.map(i => s"s${tag}_$i"), sigs, ADT.TermMeasure.RelDepth)
          val ctors = adt.constructors.map(c => c.name -> c).toMap
          val selectors = adt.selectors.flatten.map(f => f.name -> f).toMap
          DataTable(
            Some(adt),
            data.zipWithIndex.map((d, i) => d.name -> adt.sorts(i)).toMap,
            rows.map((d, i, v) => (d.name, v.name) -> ctors(ctorName(i, v.name))).toMap,
            rows.flatMap((d, i, v) => v.fields.map((f, _) => (d.name, v.name, f) -> selectors(fieldName(i, v.name, f))))
              .toMap,
            rows.zipWithIndex.map { case ((d, _, v), id) => (d.name, v.name) -> id }.toMap
          )
        }

  private def sanitised(s: String): String = s.map(c => if c.isLetterOrDigit then c else '_')

  /** A short, stable name for a shape set, so two sets never share a sort or constructor name in Princess. */
  private def dataTag(data: List[DataSort]): String =
    HexFormat.of.formatHex(
      MessageDigest.getInstance("SHA-256").digest(data.mkString("\u0000").getBytes(UTF_8))
    ).take(12)

  /** Princess computes static data in class initialisers, once per process, on the thread that first needs it; those
    * steps would count against that obligation alone. Proving these before the first obligation, with no budget, keeps them out
    * of every count, the theories' initialisers included. A compile that asks the prover nothing does without them.
    */
  private lazy val primed: Unit = {
    val (x, b) = (Term.Var("x"), Formula.BoolVar("b"))
    val vars = List("x" -> VarType.I64, "b" -> VarType.Bool)
    val small = Formula.Cmp(CmpOp.Lt, Term.Mul(Term.Const(2), x), Term.Const(5))
    val half = Formula.Cmp(CmpOp.Lt, Term.Div(x, Term.Const(2)), x)
    val abs = Term.Ite(Formula.Cmp(CmpOp.Ge, x, Term.Const(0)), x, Term.Sub(Term.Const(0), x))
    val choose = Formula.Cmp(CmpOp.Eq, abs, abs)
    val call = Formula.Cmp(CmpOp.Eq, Term.App("f", List(x)), Term.App("f", List(x)))
    List(Formula.Or(b, Formula.Not(b)), Formula.Or(b, small), half, choose, call).foreach(g =>
      decided(Obligation(vars, Nil, g), Long.MaxValue)
    )
    val shape = DataSort(
      "primed",
      List(DataVariant("Nil", Nil), DataVariant("Cons", List("head" -> VarType.I64, "tail" -> Sort.Data("primed"))))
    )
    val cons = Term.Ctor("primed", "Cons", List(x, Term.Ctor("primed", "Nil", Nil)))
    val field = Formula.Cmp(CmpOp.Eq, Term.Field("primed", "Cons", "head", cons), x)
    val _ = decided(Obligation(List("x" -> VarType.I64), Nil, field, List(shape)), Long.MaxValue)
  }
