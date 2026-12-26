package fixed.packages

import fixed.CompilationUnit
import fixed.ast.Trees
import fixed.backend.Cleanups
import fixed.core.{SymKind, SymbolId}
import fixed.typer.{Imports, MemberTables, Merges, Resources}

/** A satisfaction that the interface lists, with the bodies the object code exports for it. */
final private[packages] case class ExportedBodies(
    decl: Trees.SatisfiesDecl,
    capName: String,
    capArgs: List[String],
    visible: Boolean,
    members: List[(String, String)],
    release: Option[String]
):
  def roots: List[String] = members.map(_._1) ++ release

private[packages] object ExportedBodies:

  /** The `pub` satisfactions of the package, and of each other that is one of `Resource` or `AffineResource` for a
    * `pub data` that capability alone, not `visible`: who owns a value has to clean it, whoever wrote the type
    * (`spec/compilation_model.md` Rule CM7.1).
    */
  def of(unit: CompilationUnit): List[ExportedBodies] =
    unit.items.collect { case s: Trees.SatisfiesDecl => s }.flatMap(s =>
      if s.isPublic then public(unit, s) else hidden(unit, s)
    )

  private def public(unit: CompilationUnit, s: Trees.SatisfiesDecl): Option[ExportedBodies] =
    val symbols = unit.symbols
    val cap = unit.typing.flatMap(Merges.capOf(_, s))
    val (name, args) = s.capRef match
      case Trees.CapRef(n, arg, _) => (n, arg.toList.map(PackageAnalysis.renderTree))
      case other                   => (PackageAnalysis.renderTree(other), Nil)
    val releases = (cap zip Resources.resourceCap(symbols)).exists(Resources.reaches(symbols, _, _))
    val release = Option.when(releases)(Cleanups.releasePrefix + s.typeName)
    Some(ExportedBodies(s, name, args, visible = true, cap.toList.flatMap(members(unit, s, _)), release))

  private def members(unit: CompilationUnit, s: Trees.SatisfiesDecl, cap: SymbolId): List[(String, String)] =
    val symbols = unit.symbols
    val named = symbols.dataNamed(s.typeName).forall(d =>
      symbols.isPublic(d) || symbols.scope(s.typeName) != d || isForeign(unit, d)
    )
    val release = symbols.preludeMember("Resource", "release").map(_.id)
    if !named then Nil
    else
      MemberTables.givenBodies(symbols, MemberTables(symbols))(cap, s).map(_._1).filterNot(m =>
        release.contains(m.id)
      ).map { m =>
        val static = if m.kind == SymKind.StaticMethod then "Self." else ""
        Imports.exportName(symbols, s.typeName, m) -> s"${static}fn ${m.name}"
      }

  private def isForeign(unit: CompilationUnit, d: SymbolId): Boolean =
    unit.symbols.ownerPackage(d).isDefined || unit.symbols.prelude.values.exists(_ == d)

  private def hidden(unit: CompilationUnit, s: Trees.SatisfiesDecl): Option[ExportedBodies] =
    val symbols = unit.symbols
    for
      data <- symbols.dataNamed(s.typeName).filter(symbols.isPublic)
      cap <- unit.typing.flatMap(Merges.capOf(_, s))
      name <- List("Resource", "AffineResource").find(n =>
        symbols.prelude.get(n).exists(Resources.reaches(symbols, cap, _))
      )
      args <- Resources.satisfied(symbols, data, symbols.prelude(name))
    yield
      val rows = args.map(Resources.rowEntries(symbols, _).map(PackageAnalysis.renderEffectBound(symbols, _)))
      val release = Option.when(name == "Resource")(Cleanups.releasePrefix + s.typeName)
      ExportedBodies(s, name, rows.map(_.mkString("(", " + ", ")")), visible = false, Nil, release)
