package fixed.packages

import java.nio.file.Path

import dev.constructive.eo.edit.*
import fixed.ast.{Tree, Trees}
import fixed.core.{SymKind, SymbolId, render}
import fixed.diagnostics.*
import fixed.qtt.{PortableType, Quantified}
import fixed.typer.Stdlib

/** Ownership contracts in package interfaces (`docs/plans/resource-ownership.md`, item 52): export of inferred
  * per-parameter requirements and cleanup rows, validation and conservative normalization on import, and the
  * downstream check that keeps a dependent package from adding a `singular` satisfaction to a type it does not define.
  */
object PackageOwnership:

  /** The ownership contract of exported function `fn` of package `pkg`, from the analysis summary when there is one. */
  def contract(unit: Quantified, pkg: String, fn: SymbolId, params: List[ParamSpec]): Option[OwnershipContract] =
    OwnershipBridge.summary(unit, pkg, fn).map { s =>
      val byName = s.params.map(p => p.name -> p).toMap
      OwnershipContract(
        params.map { p =>
          byName.get(p.name).fold(OwnershipParam(p.name, "borrow", p.consume, affineOnly = false))(q =>
            OwnershipParam(p.name, q.mode, p.consume || q.consume, q.affineOnly)
          )
        },
        s.returnsOwned,
        s.cleanupTypeParams,
        s.cleanupEffects,
        s.projects,
        s.suppresses,
        s.nonMultishotRowVars,
        s.memberUses
      )
    }

  /** The exported effect row: the declared row plus the structural cleanup row the contract requires. Suppressed
    * payloads stay out of it: they are not failures a caller catches.
    */
  def exportedEffects(declared: List[String], c: Option[OwnershipContract]): List[String] =
    val cleanup = c.toList.flatMap(k => k.cleanupTypeParams.map(t => s"Cleanup of $t") ++ k.cleanupEffects)
    (declared ++ cleanup).distinct

  /** The producer boundary (Rule CM4.3): an exported function whose suppressed payload names a type its interface
    * cannot carry (a private type of the package, a type of no portable form) is `E085`, not a contract without it.
    */
  def checkPortableSuppressions(unit: Quantified, pkg: String): List[Diagnostic] =
    unit.items.collect { case f: Trees.FnDecl if f.isPublic => f }.flatMap { f =>
      unit.symbols.scope.get(f.name).filter(unit.symbols(_).kind == SymKind.Fn).toList
        .flatMap(OwnershipBridge.unportable(unit, pkg, _)).distinct.map { why =>
          Diagnostic(
            Severity.Error,
            DiagCode.E085,
            f.span,
            s"`${f.name}` may let a failure out with a suppressed payload its package interface cannot carry: $why"
          )
        }
    }

  /** `E107` for each refinement of a parameter of an exported function or of a member of an exported capability: its
    * interface has the type without it, so a caller in another package would not establish what the body takes as true
    * (`spec/effects.md` Rule E3.6.e). A refinement of a function's result is only not known there; that of a member's is one
    * that a satisfaction in another package would not establish, and that a bound in this one takes as true; so is that of
    * a parameter of a function that a member takes, which a body calls.
    */
  def checkRefinedParameters(unit: Quantified): List[Diagnostic] =
    def named(name: String) = unit.symbols.scope.get(name).toList
    val exported = unit.items.flatMap {
      case f: Trees.FnDecl if f.isPublic  => named(f.name).map(_ -> f.span)
      case c: Trees.CapDecl if c.isPublic => named(c.name).flatMap(unit.symbols.membersOf(_)).map(m => m.id -> m.span)
      case _                              => Nil
    }
    for
      (id, span) <- exported
      params = unit.symbols.membersOf(id).toList
      taken = params.flatMap(f =>
        unit.symbols.membersOf(f.id).map(p => (p.id, s"parameter ${p.name} of ${f.name}", "a body"))
      )
      own = if unit.symbols(id).kind == SymKind.Fn then Nil else (id, "the result", "a body") :: taken
      (p, on, other) <- params.map(p => (p.id, s"parameter ${p.name}", "a caller")) ++ own
      r <- unit.symbols.refinementsOf(p).headOption
    yield
      val message =
        s"refinement ${unit.symbols.render(r)} on $on of ${unit.symbols(id).name} is not in the " +
          s"interface of its package: $other in another package would not establish it"
      val hint = "test the value in the body of a `pub fn`, and call a private `fn` with the refinement"
      Diagnostic(Severity.Error, DiagCode.E107, span, message, Some(hint))

  /** Check an imported function's contract against its own signature, and normalize it so that it can never
    * weaken a requirement: a disposing parameter of bare type parameter `T` without `Cleanup of T` is affine-only.
    * Suppressed payloads are checked against the declarations they name in [[validateSuppressions]].
    */
  def validate(at: Path, pkg: String, f: ExportedFn): Either[PackageError, ExportedFn] =
    f.ownership match
      case None    => Right(f)
      case Some(c) =>
        def bad(msg: String) = Left(PackageError.InvalidArtifact(at, s"ownership contract of `$pkg::${f.name}`: $msg"))
        val missingRow = c.cleanupTypeParams.find(t => !f.effects.contains(s"Cleanup of $t"))
        if c.params.map(_.name) != f.params.map(_.name) then bad("parameters do not match the signature")
        else if c.params.zip(f.params).exists((o, p) => o.consume != p.consume) then
          bad("`consume` flags do not match the signature")
        else if c.params.exists(p => !OwnershipContract.Modes(p.mode)) then bad("unknown parameter mode")
        else if c.params.exists(p => p.consume && (p.mode == "borrow" || p.mode == "duplicate")) then
          bad("a `consume` parameter must transfer or dispose")
        else if !c.cleanupTypeParams.forall(f.typeParams.contains) then bad("cleanup of an undeclared type parameter")
        else if missingRow.nonEmpty then bad(s"`Cleanup of ${missingRow.get}` is missing from the effect row")
        else if !c.cleanupEffects.forall(f.effects.contains) then bad("a cleanup effect is missing from the effect row")
        else if !c.projects.forall(f.typeParams.contains) then bad("projection at an undeclared type parameter")
        else if !c.nonMultishotRowVars.flatMap(_._2).forall(f.typeParams.contains) then
          bad("an owner of an undeclared type parameter is held across a row variable")
        else if !c.memberUses.forall((p, _, hs) => (p :: hs.filter(_.nonEmpty)).forall(f.typeParams.contains)) then
          bad("a member is called on an undeclared type parameter")
        else
          val types = f.params.map(p => p.name -> p.tpe).toMap
          val normalized = c.params.map { p =>
            val tpe = types(p.name)
            val unguarded =
              f.typeParams.exists(t => (tpe == t || tpe.startsWith(s"$t is ")) && !c.cleanupTypeParams.contains(t))
            if p.mode == "dispose" && unguarded then p.copy(affineOnly = true) else p
          }
          Right(f.copy(ownership = Some(c.copy(params = normalized))))

  /** Validate every function contract of a loaded interface. */
  def validateInterface(at: Path, iface: InterfaceTier): Either[PackageError, InterfaceTier] =
    iface.exports.fns
      .foldLeft[Either[PackageError, List[ExportedFn]]](Right(Nil))((acc, f) =>
        acc.flatMap(fs => validate(at, iface.name, f).map(fs :+ _))
      )
      .map(fns => iface.edit(_.exports.fns := fns))

  /** What validation needs of a declaration a suppressed payload names. */
  private enum Decl:
    case Data(arity: Int)

    /** An effect: its type parameters and the parameter types of its abortive operations, written in its module. */
    case Effect(params: List[String], abortive: List[List[Option[Tree]]])

  /** The declarations of one module, by name. */
  private type View = Map[String, Decl]

  private def paramName(t: Tree): Option[String] = t match
    case Trees.TypeRef(n, None, _) => Some(n)
    case a: Trees.NamedAlias       => Some(a.name)
    case Trees.Ident(n, _)         => Some(n)
    case _                         => None

  private def treeView(items: List[Tree]): View = items.collect {
    case d: Trees.DataDecl   => d.name -> Decl.Data(d.ofParams.size)
    case e: Trees.EffectDecl =>
      val ops = e.members.collect {
        case m: Trees.FnLike if m.returnType.exists { case Trees.NeverType(_) => true; case _ => false } =>
          m.params.map(p => Some(p.typeAnn))
      }
      e.name -> Decl.Effect(e.ofParams.flatMap(paramName), ops)
  }.toMap

  private lazy val preludeView: View =
    treeView(Stdlib.prelude) ++
      List("String" -> 0, "Array" -> 1, "SuppressedFailure" -> 0).map((n, arity) => n -> Decl.Data(arity))

  private def packageView(iface: InterfaceTier): View =
    iface.exports.dataTypes.map(d => d.name -> Decl.Data(d.typeParams.size)).toMap ++
      iface.exports.effects.map { e =>
        val ops = e.operations.filter(_.returnType == "!").map(_.params.map(p => parseType(p.tpe)))
        e.name -> Decl.Effect(e.typeParams, ops)
      }

  /** Parse a type written in an interface (`T`, `Box of (u64, T)`); `None` unless it is one whole type. */
  private def parseType(src: String): Option[Tree] =
    val r = fixed.parsing.Parser.parse(fixed.source.SourceFile("<interface type>", s"fn f(x: $src)\n", library = true))
    if r.hasErrors then None
    else
      r.tree match
        case Trees.CompilationUnit(List(f: Trees.FnDecl), _) if f.params.size == 1 => Some(f.params.head.typeAnn)
        case _                                                                     => None

  /** Check every suppressed payload of the loaded interfaces against the exact declarations it names (Rule CM4.3):
    * each reference's module is the prelude, a stdlib module or one of `ifaces` (a package that is not a dependency
    * is reported, never guessed at), each name is a data type (the instance: an effect) of that module with as many
    * arguments as it declares, type parameters are the function's, and the payload is the parameter type of the
    * instance's abortive operation. Any mismatch rejects the interface.
    */
  def validateSuppressions(ifaces: Map[String, InterfaceTier], at: String => Path): Either[PackageError, Unit] =
    val views: Map[String, View] =
      Map("" -> preludeView) ++ Stdlib.modules.map((m, ts) => m -> treeView(ts)) ++
        ifaces.map((n, i) => n -> packageView(i))
    def problem(f: ExportedFn, sp: SuppressedPayload): Option[String] =
      def decl(r: PortableType.Ref): Either[String, Decl] =
        views.get(r.module) match
          case None    => Left(s"`${r.show}` is from package `${r.module}`, which is not a dependency here: add it")
          case Some(v) => v.get(r.name).toRight(s"`${r.module}` declares no `${r.name}`")
      def data(t: PortableType): Either[String, Unit] =
        t.refs.foldLeft[Either[String, Unit]](Right(())) { (acc, r) =>
          acc.flatMap(_ => decl(r)).flatMap {
            case Decl.Data(n) if n == r.args.size => Right(())
            case Decl.Data(n)                     => Left(s"`${r.show}` takes $n type arguments")
            case _: Decl.Effect                   => Left(s"`${r.show}` is an effect, not a type")
          }
        }

      /** The operation's parameter type in the instance's module, its type parameters replaced by the arguments. */
      def written(module: String, by: Map[String, PortableType], t: Tree): Option[PortableType] =
        def named(n: String, args: List[PortableType]): Option[PortableType] =
          List(module, "").distinct.collectFirst(Function.unlift(m =>
            views(m).get(n).collect { case Decl.Data(k) if k == args.size => PortableType.Ref(m, n, args) }
          ))
        def args(n: String, a: Option[Tree]): Option[List[PortableType]] = a match
          case None => Some(Nil)
          case Some(Trees.TupleArrowLhs(ts, _))
              if views(module).get(n).orElse(views("").get(n)) != Some(Decl.Data(1)) =>
            all(ts)
          case Some(one) => go(one).map(List(_))
        def all(ts: List[Tree]): Option[List[PortableType]] =
          ts.foldRight(Option(List.empty[PortableType]))((x, acc) => acc.flatMap(r => go(x).map(_ :: r)))
        def go(t: Tree): Option[PortableType] = t match
          case Trees.TypeRef(n, None, _) if by.contains(n) => by.get(n)
          case Trees.TypeRef(n, a, _)                      => args(n, a).flatMap(named(n, _))
          case Trees.PrimitiveType(n, _)                   => Some(PortableType.Prim(n))
          case Trees.UnitType(_)                           => Some(PortableType.Unit)
          case Trees.TupleArrowLhs(ts, _)                  => all(ts).map(PortableType.Tuple(_))
          case _                                           => None
        go(t)
      val e = sp.effect
      val checked =
        for
          d <- decl(e)
          effect <- d match
            case x: Decl.Effect if x.params.size == e.args.size => Right(x)
            case x: Decl.Effect => Left(s"`${e.show}` takes ${x.params.size} type arguments")
            case _              => Left(s"`${e.show}` is not an effect")
          _ <- e.args.foldLeft[Either[String, Unit]](Right(()))((acc, a) => acc.flatMap(_ => data(a)))
          _ <- data(sp.payload)
          _ <- (e.params ++ sp.payload.params).find(!f.typeParams.contains(_))
            .toLeft(()).left.map(p => s"`$p` is not a type parameter of `${f.name}`")
          param <- effect.abortive.headOption.toRight(s"`${e.show}` has no abortive operation")
          expected <- param match
            case List(Some(t)) =>
              written(
                e.module,
                effect.params.zip(e.args).toMap,
                t
              ).toRight(s"the payload of `${e.show}` cannot be checked")
            case _ => Left(s"the abortive operation of `${e.show}` does not take exactly one payload")
          _ <- if expected == sp.payload then Right(())
          else Left(s"`${e.show}` carries a `${expected.show}` payload, not `${sp.payload.show}`")
        yield ()
      checked.left.toOption
    ifaces.toList.sortBy(_._1).flatMap { (n, i) =>
      i.exports.fns.flatMap(f => f.ownership.toList.flatMap(_.suppresses).flatMap(sp => problem(f, sp).map(f -> _)))
        .map((f, why) => PackageError.InvalidArtifact(at(n), s"suppressed payload of `$n::${f.name}`: $why"))
    }.headOption.toLeft(())

  /** Imported summaries keyed by `(package, function)`, for the ownership analysis of a dependent package. */
  def imported(deps: List[InterfaceTier]): Map[(String, String), OwnershipContract] =
    deps.flatMap(d => d.exports.fns.flatMap(f => f.ownership.map(c => (d.name, f.name) -> c))).toMap

  /** Run `body` (the dependent package's phases) with the dependencies' contracts visible to the analysis. */
  def withImports[A](deps: List[InterfaceTier])(body: => A): A = OwnershipBridge.withImported(imported(deps))(body)

  /** The `singular` capabilities visible to a package: the prelude's, its dependencies' and its own. */
  private def singularCaps(unit: Quantified, deps: List[InterfaceTier]): Set[SymbolId] =
    fixed.typer.Resources.singular(unit.symbols, unit.items) ++
      deps.flatMap(_.exports.caps.filter(_.singular)).flatMap(c => unit.symbols.scope.get(c.name))

  /** A `singular` capability is satisfied only by the package that defines the data type (plan, "Singular
    * capabilities"): reject a package's own satisfaction of one for a type it imports or a builtin.
    */
  def checkSingularSatisfactions(unit: Quantified, deps: List[InterfaceTier]): List[Diagnostic] =
    val singular = singularCaps(unit, deps)
    val ownData = unit.items.collect { case d: Trees.DataDecl => d.name }.toSet

    /** A capability that extends a singular one reaches it: satisfying it is satisfying the singular one (Rule 8.4.e). */
    def reached(name: String): List[SymbolId] =
      unit.symbols.scope.get(name).flatMap(unit.symbols.capability).toList.flatMap(c =>
        c :: fixed.typer.MemberTables.reached(unit.symbols, c, None, scala.collection.immutable.BitSet.empty).map(_._1)
      )
    unit.items.collect(Function.unlift {
      case s: Trees.SatisfiesDecl if !ownData(s.typeName) =>
        capName(s).flatMap(n =>
          reached(n).find(singular).map(c => n -> unit.symbols(c).name.stripPrefix("prelude."))
        ).map { (written, cap) =>
          val definer =
            deps.find(_.exports.dataTypes.exists(_.name == s.typeName)).fold("the prelude")(d => s"`${d.name}`")
          val through = if written == cap then "" else s" (through `$written`)"
          Diagnostic(
            Severity.Error,
            DiagCode.E066,
            s.span,
            s"singular capability `$cap`$through may only be satisfied for `${s.typeName}` by its defining package ($definer)"
          )
        }
      case _ => None
    })

  /** `T001` for each call of `release` on a type whose package keeps its satisfaction private: such a value is released
    * where it ends, and by no name (`spec/compilation_model.md` Rule CM7.1).
    */
  def checkPrivateReleases(unit: Quantified, deps: List[InterfaceTier]): List[Diagnostic] =
    val hidden = deps.flatMap(d => d.exports.satisfies.filterNot(_.visible).map(s => (d.name, s.typeName))).toSet
    val release = unit.symbols.preludeMember("Resource", "release").map(_.id)
    def calls(t: fixed.ast.Tree): List[Trees.MethodCall] =
      List(t).collect { case m: Trees.MethodCall => m } ++ Trees.children(t).flatMap(calls)
    if hidden.isEmpty then Nil
    else
      for
        m <- unit.items.flatMap(calls)
        case fixed.typer.Resolution.CapMember(_, member) <- unit.resolutionOf(m)
        if release.contains(unit.identity(member))
        case fixed.core.Type.TypeRef(data, _) <- unit.typeOf(m.receiver)
        name = unit.symbols(data).name
        pkg <- unit.symbols.ownerPackage(data) if hidden((pkg, name))
      yield Diagnostic(
        Severity.Error,
        DiagCode.T001,
        m.span,
        s"not found: member release of $name",
        Some(s"its `Resource` satisfaction is private in `$pkg`; the value is released where its owner ends")
      )

  def capName(s: Trees.SatisfiesDecl): Option[String] = s.capRef match
    case Trees.CapRef(n, _, _) => Some(n)
    case r: Trees.NamedRef     => Some(r.name)
    case _                     => None
