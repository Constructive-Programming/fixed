package fixed.driver

import fixed.ast.Trees
import fixed.parsing.Parser
import fixed.props.Props
import fixed.prover.PropsLock
import fixed.qtt.{CloneNotice, DroppedNotice, Ownership, Quantified, QuantityPhase}
import fixed.source.SourceFile
import fixed.specificity.{ParameterSpecificity, SpecificityMode, Trials}
import fixed.stack.Deep
import fixed.typer.{Later, OwnerReads, TyperPhase}

/** The plan of the phases. A unit stops at the first phase that leaves it with errors. */
object Compiler:
  /** A unit with the results of one phase added. */
  type Phase = CompilationUnit => CompilationUnit

  private val parsed: Phase = unit =>
    val result = Parser.parse(unit.source)
    unit.copy(tree = Some(result.tree)).report(result.diagnostics)

  private[driver] val typed: Phase = unit =>
    val read = unit.copy(lock = unit.lock.orElse(Some(PropsLock.read(unit.source))))
    unit.tree.fold(unit) { written =>
      val found = TyperPhase.run(read, written, Later(Props, Ownership.cleanups))
      read.copy(tree = Some(found.tree), typing = Some(found.state), goals = found.goals).report(found.diagnostics)
    }

  private val proved: Phase = unit =>
    val (verdicts, found) = Props.run(unit)
    unit.copy(props = verdicts).report(found)

  val quantified: Phase = unit =>
    unit.typing.fold(unit) { state =>
      val (table, found) = QuantityPhase.run(unit, state)
      unit.copy(quantities = Some(table), typing = Some(OwnerReads.erased(state))).report(found)
    }

  private val noticed: Phase = unit => unit.report(CloneNotice(unit) ++ DroppedNotice(unit))

  private val specific: Phase = unit =>
    unit.report(ParameterSpecificity(unit, unit.parameterSpecificity, Recompiled(unit)))

  /** What is run of a unit whose tree is there. */
  val checks: List[Phase] =
    List(StagedConstants.run, typed, proved, quantified, noticed, EffectfulConstants.run, specific)

  val phases: List[Phase] = parsed :: checks

  def compile(unit: CompilationUnit): CompilationUnit = Deep.run(run(phases, unit))

  /** Whether an empty program compiles, which prepares what every compile reads. */
  def prepared: Boolean = !compile(CompilationUnit(SourceFile.fromString("empty.fixed", ""))).hasErrors

  /** `unit`, its results written to the lock beside its source, unless a phase before the prover failed. */
  def recorded(unit: CompilationUnit): CompilationUnit =
    if !unit.hasErrors || unit.props.nonEmpty then
      PropsLock.record(unit.source, unit.lock, unit.proverSteps)(unit.props, unit.goals)
    unit

  /** The checks of a `unit` whose tree is there: a package's, whose files are parsed one by one. */
  def check(unit: CompilationUnit): CompilationUnit = Deep.run(run(checks, unit))

  private def run(phases: List[Phase], unit: CompilationUnit): CompilationUnit =
    phases.foldLeft(unit)((u, phase) => if u.hasErrors then u else phase(u))

  /** Copies of `unit` compiled with another tree, with nothing written and nothing given back to it. */
  final private class Recompiled(unit: CompilationUnit) extends Trials:
    val settings: String = s"${unit.proverSteps}|${unit.constantSteps}|${unit.requireProved}"

    def compiled(source: SourceFile, tree: Trees.CompilationUnit): Quantified =
      val goals = unit.goals.toMap
      Compiler.run(
        List(StagedConstants.run, typed, proved, quantified, EffectfulConstants.run),
        unit.copy(
          source = source,
          tree = Some(tree),
          diagnostics = Nil,
          typing = None,
          quantities = None,
          noPropCache = true,
          lock = None,
          props = Nil,
          prover = (ob, budget) =>
            goals.get(PropsLock.key(ob)).filter(_.steps <= budget).getOrElse(unit.prover(ob, budget)),
          goals = Nil,
          computed = Map.empty,
          parameterSpecificity = SpecificityMode.Off
        )
      )
