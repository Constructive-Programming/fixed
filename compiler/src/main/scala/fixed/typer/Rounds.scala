package fixed.typer

import scala.collection.mutable

import fixed.ast.Tree
import fixed.core.SymbolId
import fixed.diagnostics.{DiagCode, Diagnostic}
import fixed.prover.{Formula, Obligation, PropsLock, Prover, Result, VarType}
import fixed.source.Span

/** What a builder's elements satisfy, stated over its parameters (decision 9 of the round of 2026-11-24: the facts of
  * a result): every element is a value of the variable `elem` for which the `hyps` hold, where the variable `params(p)`
  * is parameter `p`. `vars` types every variable.
  */
final case class Summary(
    params: Map[SymbolId, String],
    vars: List[(String, VarType)],
    elem: String,
    hyps: List[Formula]
)

/** What a round of typing learnt about builders ([[TyperPhase.typeBodies]]): the summary of each builder a body calls,
  * each call of a `fn` by name, caller first, the effect summary table of each `fn`, and each `fold` whose steps keep
  * the size of what they pass on, with the calls that rests on ([[Folds]]), the size each data type gives itself ([[OwnSizes]]),
  * the props of the program's capabilities with the types that uphold them ([[MemberLaws]]), those of the `==` that
  * the program writes ([[DataEquality]]), what each step of an `unfold` keeps of its seed ([[UnfoldBounds]]), and the calls of each
  * local function in which a goal needs them ([[LocalCalls]]).
  */
final case class BuilderFacts(
    summaries: Map[SymbolId, Summary],
    calls: Set[(SymbolId, SymbolId)],
    tables: Map[SymbolId, EffectTable],
    steady: Map[Span, List[Tree]] = Map.empty,
    ownSizes: OwnSizes.Table = Map.empty,
    laws: List[MemberLaw] = Nil,
    equalities: List[DataEquality.Written] = Nil,
    unfoldBounds: Map[Span, List[UnfoldBounds.SeedBound]] = Map.empty,
    locals: Map[Span, List[LocalCall]] = Map.empty
):
  private lazy val callees = calls.groupMap(_._1)(_._2)

  /** Whether `from` calls `to`, directly or through other calls: a call of `to` in `from` is then within a cycle. */
  def reaches(from: SymbolId, to: SymbolId): Boolean =
    @scala.annotation.tailrec
    def go(seen: Set[SymbolId], todo: List[SymbolId]): Boolean = todo match
      case Nil       => false
      case h :: rest =>
        val next = callees.getOrElse(h, Set.empty)
        next.contains(to) || go(seen ++ next, next.filterNot(seen).toList ++ rest)
    go(Set(from), List(from))

object BuilderFacts:
  val empty: BuilderFacts = BuilderFacts(Map.empty, Set.empty, Map.empty)

/** The range goals of one compile (`spec/effects.md` Rule E3.6.e): each decided once, from the results `props.lock`
  * records (`recorded`, by key) or by `prove` within `budget`, and remembered across the rounds of
  * [[TyperPhase.typeBodies]]. The prelude's goals are not among them ([[TyperPhase.prelude]]). The goals of the last
  * round are what the lock records; `locked` is the budget the lock recorded before this compile.
  */
final class RangeGoals(
    prove: (Obligation, Long) => Result = Prover.prove,
    val budget: Long = Prover.defaultBudget,
    recorded: Map[String, Result] = Map.empty,
    locked: Option[Long] = None
):
  private val known = mutable.HashMap.from(recorded)
  private val round = mutable.TreeMap.empty[String, Result]
  private val exhausted = mutable.Set.empty[(Span, String)]

  /** The local functions with a goal of this round that their own premises do not prove ([[LocalCalls]]). */
  private[typer] val inside = mutable.Set.empty[Span]
  private val answers = mutable.HashMap.empty[Obligation, Result]

  /** Each goal asked and the `way` of it: the goal with its variables numbered, their new names, and its key. Each round
    * asks for most goals again.
    */
  private val named = mutable.HashMap.empty[(Obligation, String), (Obligation, Map[String, String], String)]

  /** The proofs of this round that hold only once earlier code has returned ([[Reliance]]). */
  private[fixed] val relied = mutable.ListBuffer.empty[Relied]

  /** The sites of [[relied]]: what such code gives holds no sooner than its own proof. */
  private[typer] val relying = mutable.Set.empty[Span]
  private val stops = java.util.IdentityHashMap[Tree, List[Span]]()

  /** `found`, the code in `t` that may stop, once in a round. */
  private[typer] def stopping(t: Tree)(found: => List[Span]): List[Span] = stops.computeIfAbsent(t, _ => found)
  private val asides = scala.util.DynamicVariable(false)

  /** `ask`, whose goals are none of the round: they decide what may run in lanes, not what the program means. */
  private[typer] def aside[A](ask: => A): A = asides.withValue(true)(ask)

  /** How often a round asked for a goal, known or not: how often the unit's bodies were typed. */
  private[fixed] val asked = java.util.concurrent.atomic.AtomicInteger()

  /** What the prover finds of the goal `ob` of the operation at `at`, which removes `effect` (or establishes a
    * refinement, Rule E3.6.e); recorded under `ob` as it is stated, its variables named by their order
    * ([[Obligation.numbered]]), so that a result is found without `search`, and an edit elsewhere renames no goal.
    * `search` asks the prover for `ob`, so named, in one or more forms; `way` names all it reads besides `ob`.
    */
  def decide(ob: Obligation, at: Span, effect: String, way: String = "")(
      search: (Obligation, Obligation => Result) => Result = (goal, asks) => asks(goal)
  ): Result =
    val _ = asked.incrementAndGet()
    val (goal, names, key) = named.getOrElseUpdate(
      (ob, way), {
        val (goal, names) = Obligation.numbered(ob)
        (goal, names, PropsLock.hash(s"$way\n$goal"))
      }
    )
    val result = known.get(key).filter(holds).getOrElse {
      val r = searched(goal, search)
      known(key) = r
      r
    }
    if !asides.value then round(key) = result
    result match
      case Result.Open(Prover.exhausted, _) if !asides.value => exhausted += at -> effect
      case _                                                 => ()
    result match
      case Result.Refuted(values, n, data) =>
        val old = names.map(_.swap)
        def back[A](found: Map[String, A]) = found.map((v, a) => old.getOrElse(v, v) -> a)
        Result.Refuted(back(values), n, back(data))
      case other => other

  /** The result of `search`. An open one is worth its weakest answer, and took the steps of its longest: another budget
    * may change it where it changes one of them.
    */
  private def searched(goal: Obligation, search: (Obligation, Obligation => Result) => Result): Result =
    val had = mutable.ListBuffer.empty[Result]
    search(
      goal,
      o =>
        val r = answers.getOrElseUpdate(o, prove(o, budget))
        had += r
        r
    ) match
      case Result.Open(why, n) =>
        had.find(!PropsLock.settled(_)).getOrElse(Result.Open(why, had.map(_.steps).maxOption.getOrElse(n)))
      case decided => decided

  /** Whether `found`, which the lock may record from a larger budget, is what the prover gives within this one. */
  private def holds(found: Result): Boolean = found match
    case Result.Proved(n)        => n <= budget
    case Result.Refuted(_, n, _) => n <= budget
    case Result.Open(reason, n)  => reason != Prover.unchecked || n <= budget

  /** A new round: the goals met so far are not its goals. */
  def start(): Unit =
    round.clear()
    exhausted.clear()
    inside.clear()
    relied.clear()
    relying.clear()
    stops.clear()

  /** The goals of every round and those `recorded`, by key. */
  private[fixed] def all: List[(String, Result)] = known.toList

  /** The goals of the round, by key. */
  def decided: List[(String, Result)] = round.toList

  /** `diags` with a note, where the lock recorded a larger budget, on the undeclared effect a goal that ran out of
    * budget leads to: the innermost one of its effect whose span holds the operation (the operation itself, or a lambda
    * around it, whose row the body performs).
    */
  def noted(diags: List[Diagnostic]): List[Diagnostic] =
    locked.filter(_ > budget).fold(diags) { n =>
      val hint = s"the range goal was not proved within the budget of $budget steps; props.lock recorded a budget of $n"
      val undeclared = diags.filter(_.code == DiagCode.E080)
      val hinted = exhausted.flatMap { (op, e) =>
        undeclared.filter(d => d.span.encloses(op) && d.message.startsWith(s"effect $e ")).minByOption(_.span.length)
      }
      diags.map(d => if hinted(d) then d.copy(suggestion = Some(hint)) else d)
    }
