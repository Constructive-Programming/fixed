package fixed

import fixed.ast.Tree
import fixed.core.{SymbolTable, Type}
import fixed.typer.TyperState
import fixed.util.{Diagnostic, SourceFile}

/** One source file moving through the phase pipeline: its tree (absent until `ParserPhase` runs),
  * the typer's finished state (absent until `TyperPhase` runs; the backend reads types and symbols from it), the static prover's budget
  * in steps, whether an assumed or open prop is an error (`--require-proved`) and its verdicts on the unit's props, the prover itself (`Prover.prove`; a test may count its calls), the
  * results of the unit's range goals by key, and the diagnostics every phase so far has emitted, in emission order.
  */
final case class CompilationUnit(
    source: SourceFile,
    tree: Option[Tree] = None,
    diagnostics: List[Diagnostic] = Nil,
    typing: Option[TyperState] = None,
    quantities: Option[fixed.qtt.QuantityTable] = None,
    proverSteps: Long = fixed.prover.Prover.defaultBudget,
    requireProved: Boolean = false,
    props: List[fixed.prover.PropVerdict] = Nil,
    prover: (fixed.prover.Obligation, Long) => fixed.prover.Result = fixed.prover.Prover.prove,
    goals: List[(String, fixed.prover.Result)] = Nil
):
  def hasErrors: Boolean = diagnostics.exists(_.isError)

  def items: List[Tree] = tree.collect { case fixed.ast.Trees.CompilationUnit(ds, _) => ds }.getOrElse(Nil)

  /** The symbols the typer finished with; empty before `TyperPhase`. */
  def symbols: SymbolTable = typing.fold(SymbolTable.empty)(_.symbols)

  /** The type the typer recorded for `tree`, solved variables substituted. */
  def typeOf(tree: Tree): Option[Type] = typing.flatMap(_.typeOf(tree))

  def resolutionOf(tree: Tree): Option[fixed.typer.Resolution] = typing.flatMap(_.types.resolution(tree))

  /** The member call a qualified call stands for (`Stack.push(x, v)` is `x.push(v)`, Rule 6.2.e). */
  def qualified(call: Tree): Option[fixed.ast.Trees.MethodCall] = typing.flatMap(_.types.qualified(call))

  /** The member `member` is: the one it restates, or itself (`spec/type_system.md` Rule 6.2.c). */
  def identity(member: fixed.core.SymbolId): fixed.core.SymbolId = typing.fold(member)(_.members.identity(member))

  /** This unit with `more` appended to its diagnostics. */
  def report(more: List[Diagnostic]): CompilationUnit = copy(diagnostics = diagnostics ++ more)
