package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{SymbolId, SymbolTable, Type}
import fixed.diagnostics.Diagnostic
import fixed.prover.{Obligation, PropsLock, Result}
import fixed.source.SourceFile

/** A program as the typer and the phases after it read it: what is compiled, what the typer found, and how a proof is
  * asked for. The driver's unit is one; no phase knows more of it than it reads. `externalModules`: the declarations of
  * each package that it builds on. `computed`: the literal that each constant is whose code the compiler ran before the
  * types were checked. `packageName`: the package being compiled, which qualifies its own names where modules compiled
  * apart must agree on them (`fixed.backend.InstanceIds`). `requireProved`: whether an open prop is an error.
  */
trait Program:
  def source: SourceFile
  def tree: Option[Tree]
  def typing: Option[TyperState]
  def externalModules: Map[String, List[Tree]]
  def computed: Map[String, Tree]
  def packageName: Option[String]
  def prover: (Obligation, Long) => Result
  def proverSteps: Long
  def noPropCache: Boolean
  def requireProved: Boolean
  def diagnostics: List[Diagnostic]

  /** This program with `tree` for its code, with `state` for what the typer found, or with its proofs asked of `prover`. */
  def written(tree: Tree): Program
  def typed(state: TyperState): Program
  def asking(prover: (Obligation, Long) => Result): Program

  /** The lock beside the source, if it was read; [[recorded]] reads it now. */
  def lock: Option[PropsLock.Snapshot]
  def recorded: PropsLock.Snapshot = lock.getOrElse(PropsLock.read(source))

  /** The lock whose results a compile may take: none under `--no-prop-cache`. */
  def reusable: PropsLock.Snapshot = if noPropCache then PropsLock.none else recorded

  def hasErrors: Boolean = diagnostics.exists(_.isError)
  def items: List[Tree] = tree.collect { case Trees.CompilationUnit(ds, _) => ds }.getOrElse(Nil)
  def symbols: SymbolTable = typing.fold(SymbolTable.empty)(_.symbols)
  def typeOf(tree: Tree): Option[Type] = typing.flatMap(_.typeOf(tree))
  def resolutionOf(tree: Tree): Option[Resolution] = typing.flatMap(_.types.resolution(tree))

  /** The member call a qualified call stands for (`Stack.push(x, v)` is `x.push(v)`, Rule 6.2.e). */
  def qualified(call: Tree): Option[Trees.MethodCall] = typing.flatMap(_.types.qualified(call))

  /** The member `member` is: the one it restates, or itself (`spec/type_system.md` Rule 6.2.c). */
  def identity(member: SymbolId): SymbolId = typing.fold(member)(_.members.identity(member))
