package fixed.driver

import fixed.ast.Tree
import fixed.backend.{Checked, Constants}
import fixed.diagnostics.Diagnostic
import fixed.prover.{Obligation, PropVerdict, PropsLock, Prover, Result}
import fixed.qtt.QuantityTable
import fixed.source.SourceFile
import fixed.specificity.SpecificityMode
import fixed.typer.TyperState

/** A source with the settings of its compile, the `props.lock` once read, the result of each phase that ran, and the
  * diagnostics in the order they were found. The driver alone knows all of it: a phase takes the part that it reads
  * ([[Program]], [[fixed.qtt.Quantified]], [[Checked]]) and returns what it found.
  */
final case class CompilationUnit(
    source: SourceFile,
    tree: Option[Tree] = None,
    diagnostics: List[Diagnostic] = Nil,
    typing: Option[TyperState] = None,
    quantities: Option[QuantityTable] = None,
    proverSteps: Long = Prover.defaultBudget,
    constantSteps: Int = Constants.defaultSteps,
    requireProved: Boolean = false,
    noPropCache: Boolean = false,
    lock: Option[PropsLock.Snapshot] = None,
    props: List[PropVerdict] = Nil,
    prover: (Obligation, Long) => Result = Prover.prove,
    goals: List[(String, Result)] = Nil,
    externalModules: Map[String, List[Tree]] = Map.empty,
    computed: Map[String, Tree] = Map.empty,
    packageName: Option[String] = None,
    externalNeeds: Map[String, List[(Int, Int)]] = Map.empty,
    parameterSpecificity: SpecificityMode = SpecificityMode.Default
) extends Checked:
  def written(tree: Tree): CompilationUnit = copy(tree = Some(tree))

  def typed(state: TyperState): CompilationUnit = copy(typing = Some(state))

  def asking(prover: (Obligation, Long) => Result): CompilationUnit = copy(prover = prover)

  /** This unit with `more` appended to its diagnostics. */
  def report(more: List[Diagnostic]): CompilationUnit = copy(diagnostics = diagnostics ++ more)
