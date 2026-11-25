package fixed.typer

import scala.collection.mutable

import fixed.core.SymbolId
import fixed.prover.{Formula, Obligation, PropsLock, Prover, Result, VarType}
import fixed.util.{DiagCode, Diagnostic, Span}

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

/** An entry of an [[EffectTable]]: the obligation whose proof shows that the site at `at` performs nothing. */
final case class Entry(at: Span, ob: Obligation)

/** A call of `callee` in `caller` that may take a premise: the summary and the table it took. */
final case class Took(caller: SymbolId, callee: SymbolId, summary: Option[Summary], table: Option[EffectTable]):
  private def outside(learnt: BuilderFacts) = !learnt.reaches(callee, caller)

  /** Whether the call took the table `learnt` holds for its callee, none within a cycle. */
  def tableHeld(learnt: BuilderFacts): Boolean = table == learnt.tables.get(callee).filter(_ => outside(learnt))

  /** Whether the call took the summary and the table `learnt` holds for its callee, none within a cycle. */
  def held(learnt: BuilderFacts): Boolean =
    summary == learnt.summaries.get(callee).filter(_ => outside(learnt)) && tableHeld(learnt)

  /** Whether the call took a premise from within a cycle. */
  def cyclic(learnt: BuilderFacts): Boolean = (summary.isDefined || table.isDefined) && !outside(learnt)

/** The effect summary table of a `fn` ([[EffectTables]]): per arithmetic effect its entries, or `None`: never
  * removable. `params` names the parameters' variables.
  */
final case class EffectTable(params: Map[SymbolId, String], entries: Map[SymbolId, Option[List[Entry]]])

/** What a round of typing learnt about builders ([[TyperPhase.typeBodies]]): the summary of each builder a body calls,
  * each call of a `fn` by name, caller first, and the effect summary table of each `fn`. The next round reads them.
  */
final case class BuilderFacts(
    summaries: Map[SymbolId, Summary],
    calls: Set[(SymbolId, SymbolId)],
    tables: Map[SymbolId, EffectTable]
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
  * [[TyperPhase.typeBodies]]. The prelude's goals have the default budget: the budget is the package's, and the
  * prelude's rows must not depend on it. The goals of the last round are what the lock records; `locked` is the budget
  * the lock recorded before this compile.
  */
final class RangeGoals(
    prove: (Obligation, Long) => Result = Prover.prove,
    val budget: Long = Prover.defaultBudget,
    recorded: Map[String, Result] = Map.empty,
    locked: Option[Long] = None
):
  private val known = mutable.HashMap.from(recorded.view.mapValues(_ -> budget))
  private val round = mutable.TreeMap.empty[String, Result]
  private val exhausted = mutable.Set.empty[(Span, String)]

  /** What the prover finds of the goal `ob` of the operation at `at`, which removes `effect` (or establishes a
    * refinement, Rule E3.6.e), in the prelude or not; recorded.
    */
  def decide(ob: Obligation, at: Span, effect: String, prelude: Boolean): Result =
    val key = PropsLock.key(ob)
    val steps = if prelude then Prover.defaultBudget else budget
    val result = known.get(key).filter(holds(_, steps)).fold {
      val r = prove(ob, steps)
      known(key) = r -> steps
      r
    }(_._1)
    round(key) = result
    result match
      case Result.Open(Prover.exhausted, _) => exhausted += at -> effect
      case _                                => ()
    result

  /** Whether `found`, a result within a budget, is the one the prover gives within `steps`: a proof or a refutation
    * within its steps, an obligation outside the fragment (no step) always, any other open result within its budget.
    */
  private def holds(found: (Result, Long), steps: Long): Boolean = found match
    case (Result.Proved(n), _)     => n <= steps
    case (Result.Refuted(_, n), _) => n <= steps
    case (Result.Open(_, n), b)    => n == 0 || b == steps

  /** A new round: the goals met so far are not its goals. */
  def start(): Unit =
    round.clear()
    exhausted.clear()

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
