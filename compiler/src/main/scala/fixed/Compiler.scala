package fixed

import fixed.backend.{EffectfulConstants, StagedConstants}
import fixed.core.Phase
import fixed.parsing.ParserPhase
import fixed.prover.Props
import fixed.qtt.{CloneNotice, DroppedNotice, QuantityPhase}
import fixed.typer.TyperPhase

/** The phase plan. A unit stops at the first phase that leaves it with errors. */
object Compiler:
  val phases: List[Phase] =
    List(
      ParserPhase,
      StagedConstants,
      TyperPhase,
      Props,
      QuantityPhase,
      CloneNotice,
      DroppedNotice,
      EffectfulConstants
    )

  def compile(unit: CompilationUnit): CompilationUnit = fixed.util.Deep.run {
    phases.foldLeft(unit)((u, phase) => if u.hasErrors then u else phase.run(u))
  }
