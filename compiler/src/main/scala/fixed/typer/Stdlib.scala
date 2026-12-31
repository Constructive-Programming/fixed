package fixed.typer

import scala.io.Source

import fixed.ast.{Tree, Trees}
import fixed.core.{SymbolId, SymbolTable}
import fixed.parsing.Parser
import fixed.prover.{PropsLock, Result}
import fixed.source.SourceFile

/** The standard library under `resources/stdlib/`, parsed once. The names of `prelude` are in scope everywhere, but for
  * those of its modules ([[compiled]]); each module is reachable through `use <module>.<Name>`.
  */
object Stdlib:
  lazy val prelude: List[Tree] = written.flatMap {
    case d: Trees.CapDecl =>
      val (cap, fns, _) = FieldFolds.lifted(d, written)
      cap :: fns
    case other => List(other)
  } ++ compiled.values.flatten

  /** The members that the prelude derives from the fields of a value, by capability and member. */
  lazy val derivations: Map[(String, String), FieldFolds.Lifted] =
    written.collect { case d: Trees.CapDecl => FieldFolds.lifted(d, written)._3.map((m, l) => (d.name, m) -> l) }
      .flatten.toMap

  private lazy val written: List[Tree] = load("prelude")

  lazy val modules: Map[String, List[Tree]] = Map("std.io" -> load("io"))

  /** The modules written in Fixed. They are code of the prelude, compiled with it, whose names a program has only by a
    * `use`: so no two of them, nor the prelude, declare one name.
    */
  lazy val compiled: Map[String, List[Tree]] =
    Map("std.stream" -> load("stream")).transform((_, items) =>
      val symbols = Namer.declared(items)
      items.map(Unfolding(_, symbols))
    )

  /** Top-level functions with bodies, by symbol: the prelude's, each found in the prelude's scope,
    * and `unit`'s, found in the program's.
    */
  def functions(unit: Option[Tree], symbols: SymbolTable): Map[SymbolId, Trees.FnDecl] =
    val own = unit.toList.flatMap { case Trees.CompilationUnit(items, _) => items; case _ => Nil }
    def bodies(items: List[Tree], scope: Map[String, SymbolId]) =
      items.collect { case f: Trees.FnDecl if f.body.isDefined => scope.get(f.name).map(_ -> f) }.flatten
    (bodies(prelude, symbols.prelude) ++ bodies(own, symbols.scope)).toMap

  /** The results of the prelude's range goals, `resources/stdlib/prelude.goals`, which `ProductsSuite` writes and checks.
    * One that is missing, as after a change of the prelude or of the prover, is decided again.
    */
  private[typer] lazy val goals: Map[String, Result] = PropsLock.goalsIn(text("stdlib/prelude.goals"))

  private def text(path: String): String =
    val source = Source.fromResource(path)(using scala.io.Codec.UTF8)
    try source.mkString
    finally source.close()

  private def load(name: String): List[Tree] =
    val path = s"stdlib/$name.fixed"
    val result = Parser.parse(new SourceFile(path, text(path), library = true))
    require(!result.hasErrors, s"$path does not parse: ${result.diagnostics}")
    result.tree match
      case Trees.CompilationUnit(items, _) => items
      case other                           => List(other)
