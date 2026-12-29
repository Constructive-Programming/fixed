package fixed

import fixed.ast.Tree
import fixed.core.{SymbolTable, Type}
import fixed.typer.TyperState
import fixed.util.{Diagnostic, SourceFile}

/** Per-source phase results, prover settings, the `props.lock` once read, and diagnostics in emission order. */
final case class CompilationUnit(
    source: SourceFile,
    tree: Option[Tree] = None,
    diagnostics: List[Diagnostic] = Nil,
    typing: Option[TyperState] = None,
    quantities: Option[fixed.qtt.QuantityTable] = None,
    proverSteps: Long = fixed.prover.Prover.defaultBudget,
    constantSteps: Int = fixed.backend.Constants.defaultSteps,
    requireProved: Boolean = false,
    noPropCache: Boolean = false,
    lock: Option[fixed.prover.PropsLock.Snapshot] = None,
    props: List[fixed.prover.PropVerdict] = Nil,
    prover: (fixed.prover.Obligation, Long) => fixed.prover.Result = fixed.prover.Prover.prove,
    goals: List[(String, fixed.prover.Result)] = Nil,
    externalModules: Map[String, List[Tree]] = Map.empty,
    /** The literal that each constant is whose code the compiler ran before the types were checked. */
    computed: Map[String, Tree] = Map.empty,
    /** The package being compiled, if it is one: it qualifies its own names where modules compiled apart must agree
      * on them (`fixed.backend.InstanceIds`).
      */
    packageName: Option[String] = None,
    /** For function `f` of dependency package `p`, as `p.f`: the entries its code may call of the capability tables it
      * is passed, each with the place of the table among its parameters.
      */
    externalNeeds: Map[String, List[(Int, Int)]] = Map.empty,
    parameterSpecificity: fixed.typer.SpecificityMode = fixed.typer.SpecificityMode.Default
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
