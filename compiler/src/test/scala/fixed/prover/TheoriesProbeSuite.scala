package fixed.prover

import java.util.concurrent.atomic.AtomicLong

import scala.util.control.NonFatal

import ap.Signature
import ap.parameters.{GoalSettings, Param, PreprocessingSettings}
import ap.parser.{
  FunctionCollector,
  FunctionEncoder,
  IConstant,
  IExpression,
  IFormula,
  IFunApp,
  IFunction,
  INamedPart,
  ITerm,
  InputAbsy2Internal,
  PartName,
  Preprocessing
}
import ap.proof.theoryPlugins.PluginSequence
import ap.proof.{ConstraintSimplifier, ModelSearchProver, SimpleSimplifier}
import ap.terfor.conjunctions.Conjunction
import ap.terfor.{ConstantTerm, TermOrder}
import ap.theories.nia.GroebnerMultiplication
import ap.theories.{ADT, Theory, TheoryCollector}
import ap.types.Sort
import ap.util.{Debug, LRUCache, Timeout}

/** Princess's lower interface with theories, on the calling thread: the same step-counted search that `Prover` runs,
  * extended with the function encoder (EUF), `ADT` and `GroebnerMultiplication`'s Euclidean division.
  *
  * The translation follows `SimpleAPI`'s pipeline without its proving thread: collect the theories mentioned by the
  * claim, extend the term order, encode uninterpreted functions as functional predicates, preprocess (which expands
  * epsilon terms from `eDiv`/`eMod` and applies the theory preprocessors), assume the theories' axioms, and search.
  * The axioms go in the antecedent of the claim, because `ModelSearchProver` disproves its input. Only the search is
  * counted; the translation is not. The result and the step count must be the same on a second run; `check` clears the
  * global simplifier cache and the prover is fresh for each run, so the count depends only on the claim.
  */
class TheoriesProbeSuite extends munit.FunSuite:

  /** What the search made of a theory claim, with the steps it took. */
  private enum Outcome:
    case Proved(steps: Long)
    case Countermodel(steps: Long)
    case Open(reason: String, steps: Long)

  private val defaultBudget: Long = 100000
  private val primeBudget: Long = 10000000

  /** `f` is partial: with the totality axiom of a total function, Princess's model search for the non-congruence
    * countermodel overflows its task stack. `push` and `size` stay total, which the quantified premise needs.
    */
  private val f = new IFunction("f", 1, true, false)
  private val push = new IFunction("push", 2, false, false)
  private val size = new IFunction("size", 1, false, false)

  private val listAdt = ADT.createListType("TheoriesProbeList", Sort.Integer)
  private val nil = listAdt._2
  private val cons = listAdt._3
  private val head = listAdt._4

  private def const(name: String): ConstantTerm = new ConstantTerm(name)

  private def at(c: ConstantTerm): ITerm = IConstant(c)

  private def zero: ITerm = IExpression.i(0)

  private def one: ITerm = IExpression.i(1)

  private def two: ITerm = IExpression.i(2)

  /** `claim` proved twice within `defaultBudget`; the two outcomes must agree. The first call primes Princess's class
    * initialisers and the second and third are measured.
    */
  private def check(consts: List[ConstantTerm], claim: IFormula): Outcome =
    val _ = search(consts, claim, primeBudget)
    val first = search(consts, claim, defaultBudget)
    val second = search(consts, claim, defaultBudget)
    assertEquals(second, first)
    first

  private def proved(consts: List[ConstantTerm], claim: IFormula): Long =
    check(consts, claim) match
      case Outcome.Proved(steps) => steps
      case other                 => fail(s"expected proved, got $other")

  private def countermodel(consts: List[ConstantTerm], claim: IFormula): Long =
    check(consts, claim) match
      case Outcome.Countermodel(steps) => steps
      case other                       => fail(s"expected a countermodel, got $other")

  /** The whole lower-interface translation, then a fresh `ModelSearchProver` with a step counter installed. Only the
    * search is counted, as in `Prover`; the translation is not.
    */
  private def search(consts: List[ConstantTerm], claim: IFormula, budget: Long): Outcome =
    try
      clearCaches()
      val baseOrder = TermOrder.EMPTY.extend(consts)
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
      val theoryAxioms = newSignature.theories.flatMap { t =>
        if t.axioms.isTrue then Nil else List(Conjunction.conj(t.axioms, newSignature.order))
      }.toList
      val assumptions = Conjunction.conj(theoryAxioms, newSignature.order)
      val full = Conjunction.implies(assumptions, preprocessed, newSignature.order)
      val functional = encoder.predTranslation.keySet.toSet ++ newSignature.theories.flatMap(_.functionalPredicates)
      val matchConfig: Signature.PredicateMatchConfig = newSignature.theories.flatMap(_.predicateMatchConfig).toMap
      val single = newSignature.theories.flatMap(_.singleInstantiationPredicates).toSet
      val plugin = PluginSequence(newSignature.theories.flatMap(_.plugin))
      val functionalSettings = Param.FUNCTIONAL_PREDICATES.set(GoalSettings.DEFAULT, functional)
      val matchSettings = Param.PREDICATE_MATCH_CONFIG.set(functionalSettings, matchConfig)
      val singleSettings = Param.SINGLE_INSTANTIATION_PREDICATES.set(matchSettings, single)
      val settings = Param.THEORY_PLUGIN.set(singleSettings, plugin)
      clearCaches()
      val steps = new AtomicLong(0)
      def used = math.min(steps.get, budget)
      val searched =
        try
          Right(
            Debug.enabledAssertions.withValue((_, _) => false) {
              Timeout.withChecker { () =>
                if steps.incrementAndGet() > budget then Timeout.raise
              }(new ModelSearchProver(settings)(full, newSignature.order))
            }
          )
        catch
          case _: Timeout  => Left("budget exhausted")
          case NonFatal(e) => Left(s"prover failure: ${e.getMessage}")
      searched match
        case Left(reason) => Outcome.Open(reason, used)
        case Right(model) =>
          if model.isFalse then Outcome.Proved(used)
          else Outcome.Countermodel(used)
    catch
      case NonFatal(e) => Outcome.Open(s"translation failure: ${e.getMessage}", 0)

  /** Empties Princess's global simplifier cache, so the count does not depend on what was proved before. */
  private def clearCaches(): Unit =
    val cache = classOf[SimpleSimplifier].getDeclaredField("cache")
    cache.setAccessible(true)
    val backend = classOf[LRUCache[?, ?]].getDeclaredField("backend")
    backend.setAccessible(true)
    val map = backend.get(cache.get(ConstraintSimplifier.FAIR_SIMPLIFIER))
    val _ = map.getClass.getMethod("clear").invoke(map)

  test("EUF congruence: a == b gives f(a) == f(b); a != b does not; a quantified size/push premise is instantiated"):
    val a = const("a")
    val b = const("b")
    val congruence = (at(a) === at(b)) ==> (IFunApp(f, List(at(a))) === IFunApp(f, List(at(b))))
    val provedSteps = proved(List(a, b), congruence)
    println(s"EUF congruence: $provedSteps steps")
    val nonCongruence = (at(a) =/= at(b)) ==> (IFunApp(f, List(at(a))) === IFunApp(f, List(at(b))))
    val refutedSteps = countermodel(List(a, b), nonCongruence)
    println(s"EUF non-congruence: $refutedSteps steps")

  test("EUF with a quantified premise: forall s. size(push(s, x)) == size(s) + 1 gives the instance at s0"):
    val s0 = const("s0")
    val x = const("x")
    val premise =
      IExpression.all { (s: ITerm) =>
        IFunApp(size, List(IFunApp(push, List(s, at(x))))) === (IFunApp(size, List(s)) + one)
      }
    val goal =
      IFunApp(size, List(IFunApp(push, List(at(s0), at(x))))) === (IFunApp(size, List(at(s0))) + one)
    val steps = proved(List(s0, x), premise ==> goal)
    println(s"EUF quantified premise: $steps steps")

  test("ADT list: constructors are injective and disjoint, and head recovers the selected argument"):
    val h1 = const("h1")
    val t1 = const("t1")
    val h2 = const("h2")
    val t2 = const("t2")
    val h = const("h")
    val t = const("t")
    val c1 = IFunApp(cons, List(at(h1), at(t1)))
    val c2 = IFunApp(cons, List(at(h2), at(t2)))
    val injective = (c1 === c2) ==> (at(h1) === at(h2))
    val injectiveSteps = proved(List(h1, t1, h2, t2), injective)
    println(s"ADT injectivity: $injectiveSteps steps")
    val disjoint = IFunApp(nil, Nil) =/= IFunApp(cons, List(at(h), at(t)))
    val disjointSteps = proved(List(h, t), disjoint)
    println(s"ADT disjointness: $disjointSteps steps")
    val recovery = IFunApp(head, List(IFunApp(cons, List(at(h), at(t))))) === at(h)
    val recoverySteps = proved(List(h, t), recovery)
    println(s"ADT selector recovery: $recoverySteps steps")

  test("integer division by two: a positive value divided by two is smaller"):
    val x = const("x")
    val half = GroebnerMultiplication.eDiv(at(x), two)
    val claim = (at(x) > zero) ==> (half < at(x))
    val steps = proved(List(x), claim)
    println(s"division by two: $steps steps")

  test(
    "general Euclidean division and modulo with a positive divisor: " +
      "the remainder is in 0 until d, the quotient is at most x"
  ):
    val x = const("x")
    val d = const("d")
    val remainder = GroebnerMultiplication.eMod(at(x), at(d))
    val claim = ((at(d) >= one) & (at(x) >= zero)) ==> ((remainder >= zero) & (remainder < at(d)))
    val steps = proved(List(x, d), claim)
    println(s"general modulo: $steps steps")
    val quotient = GroebnerMultiplication.eDiv(at(x), at(d))
    val divisionClaim = ((at(d) >= one) & (at(x) >= zero)) ==> (quotient <= at(x))
    val divisionSteps = proved(List(x, d), divisionClaim)
    println(s"general division: $divisionSteps steps")
