package fixed.props

import fixed.diagnostics.{DiagCode, Diagnostic, Severity}
import fixed.prover.{Induction, Obligation, PropVerdict, Prover, Result, Term}

/** What is said of an open prop (`spec/properties.md` Rule P7.6.a): `W121`, with whether the budget ran out and, of
  * the induction that showed the most cases, the first case that it did not show and what that case was given. The
  * text is what the prover did, not what would prove the prop; `props.lock` keeps it, so that a compile that reads the
  * result there says the same.
  */
private[props] object PropExplain:
  /** An induction that did not show a prop: the attempt, the steps it could use, how many of its cases were shown, and
    * the result of the first that was not.
    */
  final case class Tried(attempt: Induction.Attempt, share: Long, shown: Int, result: Result)

  /** ponytail: the most characters of a goal that is printed, and the most calls that nothing is said of. */
  private val (width, most) = (600, 4)

  /** `W121` at `v` where it is open: the first line of what was said of it, and the others as the hint. */
  def diagnostic(v: PropVerdict): Option[Diagnostic] = v.explained.map { told =>
    val (why, rest) = told.span(_ != '\n')
    Diagnostic(
      Severity.Warning,
      DiagCode.W121,
      v.span,
      s"prop ${v.name} is open: $why",
      Option.when(rest.nonEmpty)(rest.drop(1))
    )
  }

  /** What is said of a prop left open with `result`, decided within `budget`: `inFragment`, whether the prover reads
    * it; `recurs`, whether it has a call of a function that calls itself; `tooMany`, its data variables where they
    * have too many cases for an induction; `tries`, the inductions of the last round that tried any. The first line
    * is why it is open.
    */
  def text(
      result: Result,
      budget: Long,
      inFragment: Boolean,
      recurs: Boolean,
      tooMany: Option[List[(String, Int)]],
      tries: List[Tried]
  ): String =
    val (reason, steps) = result match
      case Result.Open(why, n) => why -> n
      case other               => "" -> other.steps
    val ranOut = reason == Prover.exhausted || steps >= budget || tries.exists(t => exhausted(t.result))
    val why =
      if !inFragment then s"the prover does not read it: $reason"
      else if ranOut then s"the budget ran out ($steps of $budget steps)"
      else s"the search ended without a proof ($steps of $budget steps)"
    val alone = Option.when(inFragment && reason.nonEmpty && reason != Prover.exhausted)(s"without induction: $reason")
    val induction =
      if !inFragment then Nil
      else if !recurs then List("no induction: the prop has no call of a function that calls itself")
      else
        tooMany.fold(tries.maxByOption(_.shown).toList.flatMap(tried(_, tries.size)))(sizes =>
          val total = sizes.map(_._2.toLong).product
          val each = sizes.map((n, k) => s"$n: $k").mkString(", ")
          List(s"no induction: the data variables have $total cases together, more than ${Induction.caseLimit} ($each)")
        )
    (why :: alone.toList ++ induction).mkString("\n")

  /** Whether `r` is the result of a budget that ran out. */
  private def exhausted(r: Result): Boolean = r match
    case Result.Open(why, _) => why == Prover.exhausted
    case _                   => false

  /** The lines for `t`, the induction among `of` that showed the most cases. */
  private def tried(t: Tried, of: Int): List[String] =
    val a = t.attempt
    val on = if a.order.isEmpty then "induction" else s"induction on ${a.order.mkString(", ")}"
    val best = if of > 1 then s"; the best of $of inductions, with ${t.share} steps for it" else ""
    val head = s"$on: ${t.shown} of ${a.cases.size} cases shown$best"
    val stopped = t.result match
      case Result.Open(why, n) => s"${if why.isEmpty then "open" else why} after $n steps"
      case other               => s"not shown after ${other.steps} steps"
    val open = a.told.lift(t.shown).toList.flatMap { told =>
      val at = told.at.map((n, value) => s"$n = ${show(value)}")
      val facts = told.lemmas.map((n, k) => s"$n ×$k") ++ Option.when(told.supposed > 0)(
        s"the hypothesis ×${told.supposed}"
      )
      val silent = told.silent.take(most).flatMap { (c, near) =>
        s"  nothing is given of: ${show(c)}" :: Option.when(near.nonEmpty)(
          s"    a call of this form, but with no instance for it: ${near.mkString(", ")}"
        ).toList
      } ++ Option.when(told.silent.sizeIs > most)(s"  and of ${told.silent.size - most} more calls")
      List(
        s"open case: ${if at.isEmpty then "the only one" else at.mkString(", ")}",
        s"  goal: ${cut(Obligation.show(told.goal))}",
        s"  given: ${if facts.isEmpty then "no instance of a lemma or of the hypothesis" else facts.mkString(", ")}"
      ) ++ Option.when(told.cut)("  more instances of a lemma were found than a case is given") ++ silent ++
        List(s"  the prover: $stopped")
    }
    val blind = a.idle.filter(n => a.blind(n) && !n.contains('['))
    head :: open ++ Option.when(blind.nonEmpty)(
      s"lemmas with no instance anywhere, since no call or operation in them names some binder: ${blind.mkString(", ")}"
    )

  private def show(t: Term): String = cut(Obligation.show(t, identity))

  private def cut(s: String): String = if s.length > width then s.take(width) + "…" else s
