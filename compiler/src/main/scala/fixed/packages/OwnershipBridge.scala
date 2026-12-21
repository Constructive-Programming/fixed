package fixed.packages

import fixed.CompilationUnit
import fixed.ast.Trees
import fixed.core.{SymKind, SymbolId, Type, render}
import fixed.qtt.{ImportedContract, Ownership, OwnershipTable, ParamMode, PortableType}

/** The one place packages meet the ownership analysis (`fixed.qtt.Ownership`). */
private[packages] object OwnershipBridge:

  /** The analysis summary of `fn` of package `pkg`, in portable form (`cleanupTypeParams` by name, effects rendered,
    * suppressed payloads with their defining modules). A suppressed payload that cannot cross the boundary is left
    * out here: [[unportable]] reports it, and a package with errors writes no interface.
    */
  def summary(unit: CompilationUnit, pkg: String, fn: SymbolId): Option[OwnershipContract] =
    OwnershipTable.of(unit).summaryOf(fn).map { s =>
      OwnershipContract(
        s.params.map(p => OwnershipParam(p.name, p.mode.label, p.consume, p.affineOnly)),
        s.returnsOwned,
        s.cleanupTypeParamNames(unit.symbols),
        s.cleanupEffects.map(PackageAnalysis.renderEffectBound(unit.symbols, _)),
        s.projects.map(unit.symbols(_).name),
        suppressions(unit, pkg, fn).flatMap(_.toOption)
      )
    }

  /** Each suppressed payload of `fn`, or why it cannot be written in the interface. */
  private def suppressions(unit: CompilationUnit, pkg: String, fn: SymbolId): List[Either[String, SuppressedPayload]] =
    val symbols = unit.symbols
    val tparams = symbols.typeParamsOf(fn)
    val ownPublic = unit.items.collect {
      case d: Trees.DataDecl if d.isPublic   => d.name
      case e: Trees.EffectDecl if e.isPublic => e.name
    }.toSet

    /** A public type whose release satisfaction is private: the interface would show the type without its obligation. */
    val obligations = List("Resource", "AffineResource").flatMap(symbols.prelude.get)
    def hiddenRelease(name: String): Boolean = unit.items.exists {
      case sat: Trees.SatisfiesDecl if !sat.isPublic && sat.typeName == name =>
        PackageOwnership.capName(sat).flatMap(symbols.scope.get).flatMap(symbols.capability).exists { c =>
          obligations.contains(c) ||
          fixed.typer.MemberTables.reached(symbols, c, None, scala.collection.immutable.BitSet.empty)
            .exists((r, _) => obligations.contains(r))
        }
      case _ => false
    }
    def module(id: SymbolId): Either[String, String] =
      val name = symbols(id).name
      symbols.ownerPackage(id).map(Right(_))
        .orElse(symbols.prelude.collectFirst { case (_, `id`) => Right("") })
        .orElse(symbols.modules.collectFirst { case (m, ns) if ns.values.exists(_ == id) => Right(m) })
        .getOrElse(
          if !symbols.scope.get(name).contains(id) || !ownPublic(name) then
            Left(s"`$name` is not public in `$pkg`, so a dependent package cannot release it")
          else if hiddenRelease(name) then
            Left(
              s"the `Resource` satisfaction of `$name` is not public in `$pkg`, so a dependent package cannot release it"
            )
          else Right(pkg)
        )
    def ref(id: SymbolId, args: List[Type]): Either[String, PortableType.Ref] =
      for
        m <- module(id)
        as <- all(args)
      yield PortableType.Ref(m, symbols.prelude.collectFirst { case (n, `id`) => n }.getOrElse(symbols(id).name), as)
    def all(ts: List[Type]): Either[String, List[PortableType]] =
      ts.foldRight[Either[String, List[PortableType]]](Right(Nil))((t, acc) =>
        go(t).flatMap(head => acc.map(head :: _))
      )
    def go(t: Type): Either[String, PortableType] = t match
      case Type.TypeRef(p, Nil) if tparams.contains(p)            => Right(PortableType.Param(symbols(p).name))
      case Type.TypeRef(d, as) if symbols(d).kind == SymKind.Data => ref(d, as)
      case Type.PrimType(n)                                       => Right(PortableType.Prim(n))
      case Type.UnitType                                          => Right(PortableType.Unit)
      case Type.TupleType(ts)                                     => all(ts).map(PortableType.Tuple(_))
      case other => Left(s"`${symbols.render(other)}` has no portable form in a package interface")
    OwnershipTable.of(unit).summaryOf(fn).toList.flatMap(_.suppresses).map { (e, p) =>
      for
        eff <- if symbols(e.sym).kind == SymKind.Effect then ref(e.sym, e.args) else Left("not an effect instance")
        pay <- go(p)
      yield SuppressedPayload(eff, pay)
    }

  /** The suppressed payloads of exported function `fn` that cannot be written in the interface, with the reason. */
  def unportable(unit: CompilationUnit, pkg: String, fn: SymbolId): List[String] =
    suppressions(unit, pkg, fn).collect { case Left(why) => why }

  /** Make imported contracts visible to the analysis while `body` runs the dependent package's phases. */
  def withImported[A](contracts: Map[(String, String), OwnershipContract])(body: => A): A =
    val imported = contracts.map { (key, c) =>
      val modes = c.params.map { p =>
        (p.name, ParamMode.values.find(_.label == p.mode).getOrElse(ParamMode.Duplicate), p.affineOnly)
      }
      key -> ImportedContract(modes, c.cleanupTypeParams, c.projects, c.suppresses.map(sp => sp.effect -> sp.payload))
    }
    Ownership.withImported(imported)(body)
