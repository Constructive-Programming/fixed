package fixed.packages

import java.nio.file.Path

import fixed.ast.{Tree, Trees}
import fixed.parsing.Parser
import fixed.source.SourceFile

/** Loads compiled dependency interfaces, checks cycles and transitive staleness,
  * and materializes each `InterfaceTier` into stub declarations for `Namer.index`.
  */
object InterfaceLoader:

  /** Load all direct dependencies of `manifest`, validate names/cycles/staleness, and order topologically. The result has
    * only what an importer may read of each ([[InterfaceTier.forImporters]]).
    */
  def loadDependencies(manifest: PackageManifest): Either[PackageError, List[InterfaceTier]] =
    type Loaded = Map[String, (Map[String, Map[String, String]], InterfaceTier)]
    val pathOf = (n: String) => manifest.dependencies.getOrElse(n, manifest.manifestPath)
    val loaded = manifest.dependencies.toList.sortBy(_._1).foldLeft[Either[PackageError, Loaded]](Right(Map.empty)) {
      case (acc, (depKey, depPath)) =>
        for
          m <- acc
          iface <- PackageCodec.readInterface(depPath)
          _ <-
            if iface.name != depKey then
              Left(
                PackageError.StaleArtifact(
                  depPath,
                  s"dependency `$depKey` points to interface for `${iface.name}`"
                )
              )
            else if iface.dependencyHashes.contains(manifest.name) then
              Left(PackageError.CyclicDependency(List(manifest.name, depKey, manifest.name)))
            else Right(())
          read <- PackageOwnership.validateInterface(depPath, iface.forImporters)
        yield m.updated(depKey, (iface.dependencyHashes, read))
    }
    for
      all <- loaded
      byName = all.view.mapValues(_._2).toMap
      _ <- validateTransitiveHashes(manifest.manifestPath, all.view.mapValues(_._1).toMap, byName)
      _ <- PackageOwnership.validateSuppressions(byName, pathOf)
      ordered <- topoOrder(byName)
    yield ordered

  /** Detect stale dependency graphs: if dep B was compiled against an older hash of dep A (or two deps
    * disagree on a shared transitive dependency's hash), fail deterministically with `StaleArtifact`. `recorded` has,
    * for each dependency, the hashes of its own dependencies when it was compiled.
    */
  private def validateTransitiveHashes(
      at: Path,
      recorded: Map[String, Map[String, Map[String, String]]],
      byName: Map[String, InterfaceTier]
  ): Either[PackageError, Unit] =
    val entries = recorded.toList.sortBy(_._1).flatMap((owner, all) =>
      all.toList.sortBy(_._1).map((name, hashes) => (name, hashes, owner))
    )
    val stale = entries.flatMap { (name, hashes, owner) =>
      byName.get(name).flatMap(now => InterfaceTier.changed(hashes, now.declarations)).map(d =>
        s"dependency `$owner` was compiled against stale `$name`: `$d` has changed"
      )
    }
    val conflicts =
      for
        (name, one, a) <- entries
        (other, two, b) <- entries if name == other && a < b
        d <- InterfaceTier.changed(one.filter((d, _) => two.contains(d)), two)
      yield s"`$a` and `$b` were compiled against different versions of `$d` of `$name`"
    (stale ++ conflicts).headOption.map(PackageError.StaleArtifact(at, _)).toLeft(())

  /** Topological sort of direct dependencies based on `dependencyHashes` edges among them. */
  private def topoOrder(byName: Map[String, InterfaceTier]): Either[PackageError, List[InterfaceTier]] =
    final case class State(visiting: Set[String], visited: Set[String], out: List[InterfaceTier])
    def dfs(n: String, stack: List[String], st: State): Either[PackageError, State] =
      if st.visited(n) then Right(st)
      else if st.visiting(n) then
        Left(PackageError.CyclicDependency((n :: stack.takeWhile(_ != n)).reverse :+ n))
      else
        val iface = byName(n)
        val deps = iface.dependencyHashes.keys.toList.sorted.filter(byName.contains)
        val st1 = st.copy(visiting = st.visiting + n)
        deps
          .foldLeft[Either[PackageError, State]](Right(st1))((acc, d) => acc.flatMap(dfs(d, n :: stack, _)))
          .map(st2 => st2.copy(visiting = st2.visiting - n, visited = st2.visited + n, out = iface :: st2.out))

    byName.keys.toList.sorted
      .foldLeft[Either[PackageError, State]](Right(State(Set.empty, Set.empty, Nil)))((acc, n) =>
        acc.flatMap(dfs(n, Nil, _))
      )
      .map(_.out.reverse)

  /** Materialize an `InterfaceTier` into parsed Fixed stub declarations (`isPublic = true`, no fn bodies). */
  def materialize(iface: InterfaceTier): Either[PackageError, List[Tree]] =
    val src = renderStubs(iface)
    val result = Parser.parse(new SourceFile(s"<interface:${iface.name}>", src, library = true))
    if result.hasErrors then
      Left(
        PackageError.InvalidArtifact(
          Path.of(iface.name),
          s"failed to materialize interface `${iface.name}`: ${result.diagnostics.map(_.message).mkString("; ")}"
        )
      )
    else
      result.tree match
        case Trees.CompilationUnit(items, span) =>
          /** Resolve imported effects in the defining package's scope. Without the use, an effect such as Console in Resource of Console would be introduced as a fresh type parameter. */
          val imports = iface.effectImports.toList.sorted.map { (name, module) =>
            Trees.UseDecl(module.split('.').toList :+ name, Nil, None, span)
          }
          Right(imports ++ items)
        case other => Right(List(other))

  /** The names that the declarations of `iface` use. */
  private[packages] def names(iface: InterfaceTier): Set[String] = "(?U)\\w+".r.findAllIn(renderStubs(iface)).toSet

  /** The words of each public declaration, by its name, and of a satisfaction with those of its type and its capability. */
  private def wordsOf(iface: InterfaceTier): Map[String, Set[String]] =
    val none = PackageExports(Nil, Nil, Nil, Nil, Nil, Nil)
    val each = iface.exports.fns.map(f => f.name -> none.copy(fns = List(f))) ++
      iface.exports.dataTypes.map(d => d.name -> none.copy(dataTypes = List(d))) ++
      iface.exports.caps.map(c => c.name -> none.copy(caps = List(c))) ++
      iface.exports.effects.map(e => e.name -> none.copy(effects = List(e))) ++
      iface.exports.typeAliases.map(a => a.name -> none.copy(typeAliases = List(a))) ++
      iface.exports.satisfies.flatMap(s => List(s.typeName, s.capName).map(_ -> none.copy(satisfies = List(s))))
    each.groupMapReduce(_._1)((_, one) => names(iface.copy(exports = one)))(_ ++ _)
      .withDefaultValue(Set.empty)

  /** An error if the sources `items` import a declaration that names one of a package that `manifest` does not list
    * (`spec/compilation_model.md` Rule CM7.1): nothing would say what that name is, and it would be a type parameter.
    */
  def unlisted(manifest: PackageManifest, deps: List[InterfaceTier], items: List[Tree]): Either[PackageError, Unit] =
    val used = items.collect { case Trees.UseDecl(path, names, _, _) =>
      if names.isEmpty then path.init.mkString(".") -> path.takeRight(1) else path.mkString(".") -> names
    }.groupMapReduce(_._1)(_._2.toSet)(_ ++ _)
    val needs =
      for
        dep <- deps
        words = wordsOf(dep)
        reached = fixed.backend.Core.fix(used.getOrElse(dep.name, Set.empty))(s => s ++ s.flatMap(words(_)))
        (name, module) <- dep.effectImports.toList.sorted
        if reached(name) && !module.startsWith("std.") && !manifest.dependencies.contains(module)
      yield s"package `${dep.name}` needs `$name` of package `$module`, which is not among the dependencies"
    needs.headOption.map(PackageError.InvalidManifest(manifest.manifestPath, _)).toLeft(())

  private def renderStubs(iface: InterfaceTier): String =
    val sb = new StringBuilder
    def emit(line: String): Unit = { sb.append(line).append('\n'); () }

    iface.exports.dataTypes.foreach { d =>
      val ofPart = renderOf(d.typeParams)
      val observed = d.variants.find(_.name == Trees.codataVariant(d.name))
      emit(s"pub ${if observed.isEmpty then "data" else "codata"} ${d.name}$ofPart:")
      observed.fold(d.variants.foreach { v =>
        val fs = if v.fields.isEmpty then "" else s"(${v.fields.map(renderParam).mkString(", ")})"
        emit(s"  ${v.name}$fs")
      })(_.fields.foreach(f => emit(s"  ${f.name}: ${f.tpe.stripPrefix("() -> ")}")))
      emitProps(emit, d.props)
    }

    iface.exports.caps.foreach { c =>
      val ofPart = renderOf(c.typeParams)
      val extPart = if c.extendsCaps.isEmpty then "" else s" extends ${c.extendsCaps.mkString(" + ")}"
      val singular = if c.singular then "singular " else ""
      val colon = if c.members.isEmpty && c.props.isEmpty then "" else ":"
      emit(s"pub ${singular}cap ${c.name}$ofPart$extPart$colon")
      c.members.foreach { m =>
        val sig = renderSignature(m.params, m.returnType, m.effects)
        emit(s"  ${if m.kind == "static" then "Self." else ""}fn ${m.name}$sig")
      }
      emitProps(emit, c.props)
    }

    iface.exports.effects.foreach { e =>
      val mod = e.modifier.fold("")(k => s"${k.word} ")
      val ofPart = renderOf(e.typeParams)
      emit(s"pub ${mod}effect ${e.name}$ofPart:")
      e.operations.foreach { op =>
        val opMod = op.resumption match
          case Some(k) if !e.modifier.contains(k) => s"${k.word} "
          case _                                  => ""
        val sig = renderSignature(op.params, op.returnType, op.effects)
        emit(s"  ${opMod}fn ${op.name}$sig")
      }
    }

    iface.exports.typeAliases.foreach { a =>
      emit(s"pub type ${a.name} = ${a.rhs}")
    }

    iface.exports.fns.foreach { f =>
      val fip = f.fip match
        case "fip"         => "fip "
        case "fip(strict)" => "fip(strict) "
        case _             => ""
      val sig = renderSignature(f.params, f.returnType, f.effects)
      f.constant match
        case Some("")      => emit(s"pub let ${f.name}: ${f.returnType}")
        case Some(literal) => emit(s"pub let ${f.name}: ${f.returnType} = $literal")
        case None          => emit(s"pub ${fip}fn ${f.name}$sig")
    }

    iface.exports.satisfies.foreach { s =>
      val args = renderOf(s.capArgs)
      emit(s"pub ${s.typeName} satisfies ${s.capName}$args${if s.items.isEmpty then "" else ":"}")
      s.items.foreach(i => emit(s"  $i"))
    }

    sb.result()

  private def emitProps(emit: String => Unit, props: List[TypedProp]): Unit =
    props.foreach { p =>
      val prefix = if p.assumed then "assume prop" else "prop"
      emit(s"  $prefix ${p.name}: ${renderPropExpr(p.expr)}")
    }

  private def renderOf(tps: List[String]): String = tps match
    case Nil                           => ""
    case List(tp) if !tp.contains(':') => s" of $tp"
    case many                          => s" of (${many.mkString(", ")})"

  /** The parameters, result and row of a function. A result that is a function has parentheses, or the row would be its. */
  private def renderSignature(params: List[ParamSpec], result: String, effects: List[String]): String =
    val ret =
      if result == "()" then "" else if result.contains("->") then s" -> ($result)" else s" -> $result"
    val fx = if effects.isEmpty then "" else s" with ${effects.mkString(" + ")}"
    s"(${params.map(renderParam).mkString(", ")})$ret$fx"

  private def renderParam(p: ParamSpec): String =
    s"${if p.consume then "consume " else ""}${p.name}: ${p.tpe}"

  private[packages] def renderPropExpr(e: TypedPropExpr): String = e match
    case TypedPropExpr.IntLit(v, _)       => v
    case TypedPropExpr.BoolLit(v, _)      => v.toString
    case TypedPropExpr.StrLit(v, _)       => fixed.json.ArtifactJson.quote(v)
    case TypedPropExpr.UnitLit(_)         => "()"
    case TypedPropExpr.Var(n, _)          => n
    case TypedPropExpr.BinOp(op, l, r, _) => s"(${renderPropExpr(l)} $op ${renderPropExpr(r)})"
    case TypedPropExpr.UnaryOp(op, o, _)  => s"($op${renderPropExpr(o)})"
    case TypedPropExpr.If(c, t, f, _)     =>
      s"(if ${renderPropExpr(c)}: ${renderPropExpr(t)} else: ${renderPropExpr(f)})"
    case TypedPropExpr.Call(c, as, _)       => s"$c(${as.map(renderPropExpr).mkString(", ")})"
    case TypedPropExpr.Method(r, m, as, _)  => s"${renderPropExpr(r)}.$m(${as.map(renderPropExpr).mkString(", ")})"
    case TypedPropExpr.Field(r, f, _)       => s"${renderPropExpr(r)}.$f"
    case TypedPropExpr.Forall(bs, st, b, _) =>
      val bStr = bs.map(b => s"${b.name}: ${b.tpe}").mkString(", ")
      val stStr = st.fold("")(s => s" suchThat ${renderPropExpr(s)}")
      s"forall ($bStr)$stStr -> ${renderPropExpr(b)}"

    /** The grammar takes no parentheses around `implies`, which binds less than any operator. */
    case TypedPropExpr.Implies(a, c, _) => s"${renderPropExpr(a)} implies ${renderPropExpr(c)}"
    case TypedPropExpr.Raw(src, _)      => src
