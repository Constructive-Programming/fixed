package fixed.driver

import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Path}

import fixed.ast.{Tree, Trees}
import fixed.backend.{Analysed, Backend, Constants, ImportFusion, Mode}
import fixed.diagnostics.*
import fixed.json.ArtifactJson
import fixed.packages.*
import fixed.parsing.Parser
import fixed.prover.{PropsLock, Prover}
import fixed.source.{SourceFile, Span}
import fixed.specificity.SpecificityMode
import fixed.stack.Deep
import fixed.typer.TyperPhase

/** Result of a successful package compilation. */
final case class CompiledPackage(
    manifest: PackageManifest,
    unit: CompilationUnit,
    artifact: PackageArtifact,
    warnings: List[Diagnostic],
    effectiveBudget: Long
)

/** Multi-file package compiler (`spec/compilation_model.md` §6–§7, `spec/properties.md` Rule P7.1.a). */
object PackageCompiler:

  /** Compile the package described by `manifestPath` (file or directory containing `fixed.json`) into `outDir`. */
  def compile(
      manifestPath: Path,
      outDir: Path,
      cliProverSteps: Option[Long] = None,
      requireProved: Boolean = false,
      noPropCache: Boolean = false,
      mode: Mode = Mode.Default,
      emitLlvm: Boolean = true,
      prover: (fixed.prover.Obligation, Long) => fixed.prover.Result = Prover.prove,
      constantSteps: Int = Constants.defaultSteps,
      parameterSpecificity: SpecificityMode = SpecificityMode.Default
  ): Either[PackageError, CompiledPackage] =
    for
      manifest <- PackageCodec.readManifest(manifestPath)
      deps <- InterfaceLoader.loadDependencies(manifest)
      extModules <- materializeAll(deps)
      parsed <- parseSources(manifest)
      (primarySource, mergedTree, parseDiags, sourceHashes) = parsed
      _ <- InterfaceLoader.unlisted(manifest, deps, mergedTree.items)
      lock = PropsLock.read(primarySource)
      budget = PropsLock.budget(lock, cliProverSteps, manifest.proverSteps)
      unit0 = CompilationUnit(
        source = primarySource,
        tree = Some(mergedTree),
        diagnostics = parseDiags,
        proverSteps = budget,
        constantSteps = constantSteps,
        requireProved = requireProved,
        noPropCache = noPropCache,
        lock = Some(lock),
        prover = prover,
        externalModules = extModules,
        externalNeeds = deps.flatMap(d => d.exports.fns.map(f => s"${d.name}.${f.name}" -> f.needs)).toMap,
        parameterSpecificity = parameterSpecificity
      )

      /** Run phases after ParserPhase (sources are already parsed and merged). */
      checked =
        if unit0.hasErrors then unit0
        else
          val ran = PackageOwnership.withImports(deps) {
            Compiler.check(unit0)
          }
          ran.report(
            PackageOwnership.checkSingularSatisfactions(ran, deps) ++
              (if ran.hasErrors then Nil else PackageOwnership.checkPortableSuppressions(ran, manifest.name)) ++
              PackageOwnership.checkRefinedParameters(ran) ++ PackageOwnership.checkPrivateReleases(ran, deps)
          )
      recorded = Compiler.recorded(checked)
      _ <-
        if recorded.hasErrors then
          Left(PackageError.CompilationFailed(recorded.diagnostics, Diagnostic.exitCode(recorded.diagnostics)))
        else Right(())
      imports <- if mode.fuseImports then importsOf(manifest, deps) else Right(Nil)
      backendRes <- runBackend(recorded, manifest.name, mode, emitLlvm, imports)
      (analysed, llvmIr, backendWarnings) = backendRes
      rawArtifact =
        PackageAnalysis.buildArtifact(
          manifest,
          recorded,
          analysed,
          llvmIr,
          deps,
          sourceHashes,
          mode.copy(fuseImports = false) == Mode.Default
        )
      written <- PackageCodec.writePackage(outDir, rawArtifact)
    yield CompiledPackage(manifest, recorded, written, recorded.diagnostics ++ backendWarnings, budget)

  private def materializeAll(deps: List[InterfaceTier]): Either[PackageError, Map[String, List[Tree]]] =
    deps.foldLeft[Either[PackageError, List[(String, List[Tree])]]](Right(Nil)) { (acc, dep) =>
      for
        prev <- acc
        trees <- InterfaceLoader.materialize(dep)
      yield prev :+ (dep.name -> trees)
    }.map(entries => scala.collection.immutable.ListMap.from(entries))

  private def parseSources(
      manifest: PackageManifest
  ): Either[PackageError, (SourceFile, Trees.CompilationUnit, List[Diagnostic], Map[String, String])] =
    try
      val loaded = manifest.sources.zip(manifest.sourceRelPaths).map { case (path, rel) =>
        val content = Files.readString(path, StandardCharsets.UTF_8)
        val sf = new SourceFile(path.toString, content, library = false, tagged = true)
        (sf, rel, ArtifactJson.sha256(content))
      }
      val parsed = loaded.map { case (sf, _, _) => Parser.parse(sf) }
      val allItems = parsed.flatMap { pr =>
        pr.tree match
          case Trees.CompilationUnit(items, _) => items
          case other                           => List(other)
      }
      val allDiags = parsed.flatMap(_.diagnostics)
      val sourceHashes = loaded.map { case (_, rel, h) => rel -> h }.toMap

      /** Anchor `props.lock` at the package manifest path so one `props.lock` lives at the package root (Rule P7.1.b). */
      val primary = loaded.head._1
      val lockAnchor = new SourceFile(manifest.manifestPath.toString, primary.content, tagged = true)
      val merged = Trees.CompilationUnit(allItems, Span.NoSpan)
      Right((lockAnchor, merged, allDiags, sourceHashes))
    catch
      case e: java.io.IOException =>
        Left(PackageError.IoError(manifest.manifestPath, Option(e.getMessage).getOrElse(e.toString)))

  /** The code that the packages `deps` ship for an importer to copy (Rule CM7.3.a); none of one that ships none. */
  private def importsOf(
      manifest: PackageManifest,
      deps: List[InterfaceTier]
  ): Either[PackageError, List[ImportFusion.Import]] =
    deps.filter(_.bodies.nonEmpty).foldLeft[Either[PackageError, List[ImportFusion.Import]]](Right(Nil))((acc, d) =>
      for done <- acc; p <- PackageCodec.readPackage(manifest.dependencies(d.name))
      yield done ++ p.body.flatMap(_.fuse).map(f => ImportFusion.Import(f.early, d.bodies.keySet))
    )

  /** Run backend analysis (and optional LLVM IR emission) with all `pub fn`s and `main` as roots. */
  private def runBackend(
      unit: CompilationUnit,
      pkg: String,
      mode: Mode,
      emitLlvm: Boolean,
      imports: List[ImportFusion.Import]
  ): Either[PackageError, (Option[Analysed], Option[String], List[Diagnostic])] =
    val pubFns = unit.items.collect { case f: Trees.FnDecl if f.isPublic && f.body.isDefined => f.name }
    val hasMain =
      unit.items.exists { case f: Trees.FnDecl if f.name == "main" && f.body.isDefined => true; case _ => false }
    val bodies = ExportedBodies.of(unit).flatMap(_.roots)
    val roots = (pubFns ++ bodies ++ Option.when(hasMain)("main")).distinct
    if roots.isEmpty then Right((None, None, Nil))
    else
      Backend.analyse(
        unit.copy(packageName = Some(pkg)),
        budget = mode.budget,
        ownership = mode.ownership,
        fusion = mode.fusion,
        scalar = mode.scalar,
        steps = mode.steps,
        roots = roots,
        flat = mode.flat,
        recursiveInline = mode.recursiveInline,
        localClauses = mode.localClauses,
        imports = imports
      ) match
        case Left(ds) => Left(PackageError.CompilationFailed(ds, Diagnostic.exitCode(ds)))
        case Right(a) =>
          val missing = roots.filterNot(name => a.fns.exists(_.name == name)).map { name =>
            Diagnostic(
              Severity.Error,
              DiagCode.B005,
              Span.NoSpan,
              s"cannot emit $pkg::$name: ${a.unlowered.getOrElse(name, "missing definition")}"
            )
          }
          if emitLlvm && missing.nonEmpty then
            Left(PackageError.CompilationFailed(missing, Diagnostic.exitCode(missing)))
          else if !emitLlvm then Right((Some(a), None, Constants.warnings(unit, a)))
          else
            val exports = a.fns.filter(f =>
              bodies.contains(f.name) || pubFns.contains(f.name) || pubFns.contains(f.instance)
            ).map(f =>
              f.name -> s"$pkg::${f.name}"
            ).toMap
            Backend.emit(
              a,
              mode.frames,
              mode.internal,
              exports = exports,
              parallel = mode.parallel,
              frameReuse = mode.frameReuse
            ) match
              case Right(ir) => Right((Some(a), Some(ir), Constants.warnings(unit, a)))
              case Left(ds)  => Left(PackageError.CompilationFailed(ds, Diagnostic.exitCode(ds)))

  /** The program of the packages in `dirs` compiled from the Core they ship (Rule CM8.7), only where that was made with the
    * LLVM IR they have now ([[Backend.fused]]). Core that this reads and that is not valid is an error; where the body tier
    * of one begins as one without such Core ([[PackageCodec.hasEarly]]), it reads none.
    */
  def relinked(dirs: List[Path], internal: Boolean): Either[PackageError, Option[Backend.Linked]] =
    if !dirs.forall(PackageCodec.hasEarly) then Right(None)
    else
      Deep.run {
        dirs.foldLeft[Either[PackageError, List[PackageArtifact]]](Right(Nil))((acc, dir) =>
          for ps <- acc; p <- PackageCodec.readPackage(dir) yield ps :+ p
        ).map(fused(_, internal).toOption)
      }

  /** The program of `ps` with fusion across them, or why there is none. */
  private[fixed] def fused(ps: List[PackageArtifact], internal: Boolean): Either[String, Backend.Linked] =
    val none = CompilationUnit(SourceFile("link", ""), typing = Some(TyperPhase.preludeNames))
    val parts =
      for p <- ps; b <- p.body; f <- b.fuse; ir <- p.llvmIr if ArtifactJson.sha256(ir) == f.llvmHash
      yield (f.early, f.early.pkg -> ir)
    Option.when(parts.sizeIs == ps.size)(parts).toRight("a package ships no such Core")
      .flatMap(made => Backend.fused(made.map(_._1), p => none.copy(packageName = p), internal, made.map(_._2).toMap))
