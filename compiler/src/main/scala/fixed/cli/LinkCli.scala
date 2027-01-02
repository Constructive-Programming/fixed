package fixed.cli

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}

import scala.annotation.tailrec

import fixed.backend.{Backend, ClosureLink, InstanceIds, Mode, ThinLink}
import fixed.diagnostics.{DiagCode, Diagnostic, Reporter, Severity}
import fixed.driver.{CompilationUnit, Compiler, PackageCompiler}
import fixed.linker.*
import fixed.linker.LinkModel.PackageArtifact
import fixed.packages.InterfaceTier
import fixed.prover.PropsLock
import fixed.source.{SourceFile, Span}

/** Isolated CLI handler for `fixed link` and `--explain-selection` on `compile`/`ship`
  * (`spec/compilation_model.md` §8, `spec/reports.md` Rules RP5.3–RP5.5).
  */
object LinkCli:

  final case class Options(
      lockPath: Option[Path] = None,
      profilePath: Option[Path] = None,
      objectiveSpec: Option[String] = None,
      target: Option[String] = None,
      explainSelection: Boolean = false,
      jsonFormat: Boolean = false,
      dev: Boolean = false
  )

  final private case class RunCtx(
      mode: Mode,
      ship: ShipConfig,
      proverSteps: Option[Long],
      requireProved: Boolean,
      noPropCache: Boolean,
      constantSteps: Int
  )

  private def optFlag[A](name: String, get: Options => Option[A], parse: String => A, put: (Options, A) => Options) =
    (o: Options, v: String) =>
      if get(o).isDefined then Left(s"duplicate $name flag")
      else if v.isEmpty then Left(s"$name requires a non-empty value")
      else Right(put(o, parse(v)))

  private val objHandler =
    optFlag("--objective/--cost-fn", _.objectiveSpec, identity, (o, s) => o.copy(objectiveSpec = Some(s)))

  private val valueFlags: List[(String, (Options, String) => Either[String, Options])] = List(
    "--lock" -> optFlag("--lock", _.lockPath, Path.of(_), (o, p) => o.copy(lockPath = Some(p))),
    "--profile" -> optFlag("--profile", _.profilePath, Path.of(_), (o, p) => o.copy(profilePath = Some(p))),
    "--objective" -> objHandler,
    "--cost-fn" -> objHandler,
    "--target" -> optFlag("--target", _.target, identity, (o, t) => o.copy(target = Some(t)))
  )

  /** Parse linker-specific flags from `args`, supporting both `--flag value` and `--flag=value`,
    * and rejecting duplicate flags with a usage error (`Left(msg)`, exit code 2).
    */
  def parseOptions(args: List[String]): Either[String, (Options, List[String])] =
    @tailrec
    def loop(remaining: List[String], opts: Options, rest: List[String]): Either[String, (Options, List[String])] =
      remaining match
        case Nil                           => Right((opts, rest.reverse))
        case "--explain-selection" :: tail =>
          if opts.explainSelection then Left("duplicate --explain-selection flag")
          else loop(tail, opts.copy(explainSelection = true), rest)
        case "--dev" :: tail =>
          if opts.dev then Left("duplicate --dev flag")
          else loop(tail, opts.copy(dev = true), rest)
        case "--format" :: "json" :: tail =>
          if opts.jsonFormat then Left("duplicate --format flag")
          else loop(tail, opts.copy(jsonFormat = true), rest)
        case "--format" :: _ => Left("--format requires 'json'")
        case head :: tail    =>
          valueFlags.collectFirst {
            case (flag, applyFn) if head == flag =>
              tail match
                case v :: more => applyFn(opts, v).map(_ -> more)
                case Nil       => Left(s"$flag requires a value")
            case (flag, applyFn) if head.startsWith(s"$flag=") =>
              applyFn(opts, head.stripPrefix(s"$flag=")).map(_ -> tail)
          } match
            case Some(Right((nextOpts, more))) => loop(more, nextOpts, rest)
            case Some(Left(e))                 => Left(e)
            case None                          => loop(tail, opts, head :: rest)
    loop(args, Options(), Nil)

  /** True if `args` should be dispatched to [[run]]. */
  def handles(args: List[String]): Boolean = args match
    case "link" :: _       => true
    case "compile" :: tail => tail.contains("--explain-selection")
    case "ship" :: tail    =>
      val names = "--explain-selection" :: valueFlags.map(_._1).filterNot(_ == "--target")
      tail.exists(a => names.exists(n => a == n || a.startsWith(s"$n=")))
    case _ => false

  /** Execute a linker-handled command; returns Rule RP5.5 exit code. */
  def run(
      args: List[String],
      common: CommonOptions,
      ship: ShipConfig
  ): Int =
    val ctx =
      RunCtx(common.mode, ship, common.proverSteps, common.requireProved, common.noPropCache, common.constantSteps)
    args match
      case "link" :: tail    => runLink(tail, ctx)
      case "compile" :: tail =>
        parseOptions(tail) match
          case Right((opts, file :: Nil)) =>
            selectSourceFile(file, opts, ctx).fold(identity, (_, sel) => { printReport(sel, opts.jsonFormat); 0 })
          case Left(err) => usageError(err)
          case _         => usageError("usage: fixed compile <file.fixed> --explain-selection [--format json] ...")
      case "ship" :: tail => runShipWithLinker(tail, ctx)
      case _              => usageError("unknown linker command")

  private def withParsedOptions(tail: List[String])(body: (Options, List[String]) => Int): Int =
    parseOptions(tail).fold(usageError, { (opts, rest) => body(opts, rest) })

  private def runLink(tail: List[String], ctx: RunCtx): Int =
    withParsedOptions(tail) { (opts, rest) =>
      extractOutput(rest) match
        case Left(err)               => usageError(err)
        case Right((outOpt, inputs)) =>
          if inputs.exists(_.startsWith("-")) then usageError("unknown link option")
          else if inputs.isEmpty then usageError("fixed link requires at least one package directory or .fixed file")
          else
            val target = opts.target.getOrElse(LinkModel.hostTarget)
            val lockPath = opts.lockPath.getOrElse(defaultLockPath(inputs.head))
            loadLinkInputs(inputs, ctx) match
              case Left(code)                       => code
              case Right((packages, sourceUnitOpt)) =>
                executeSelection(packages, target, lockPath, opts) match
                  case Left(code)       => code
                  case Right(selection) =>
                    val shipCfg = ctx.ship.copy(target = opts.target, dev = opts.dev || ctx.ship.dev)
                    val outCode = outOpt match
                      case None      => 0
                      case Some(out) =>
                        sourceUnitOpt match
                          case Some(unit) =>
                            val overrides = SourceExtractor.selectionOverrides(unit, selection)
                            val mode = ctx.mode.copy(selections = overrides, loans = ctx.mode.loans && !shipCfg.dev)
                            shipUnit(unit, mode, out, shipCfg)
                          case None =>
                            linkPackageArtifacts(
                              packages,
                              selection,
                              out,
                              shipCfg,
                              ctx.mode.copy(internal = true) == Mode.Default
                            )
                    if outCode == 0 && opts.explainSelection then printReport(selection, opts.jsonFormat)
                    outCode
    }

  private def runShipWithLinker(tail: List[String], ctx: RunCtx): Int =
    withParsedOptions(tail) { (parsed, rest) =>
      val opts = parsed.copy(target = ctx.ship.target)
      rest match
        case file :: "-o" :: out :: Nil =>
          selectSourceFile(file, opts, ctx).fold(
            identity,
            { (unit, selection) =>
              val overrides = SourceExtractor.selectionOverrides(unit, selection)
              val code = shipUnit(unit, ctx.mode.copy(selections = overrides), Path.of(out), ctx.ship)
              if code == 0 then
                if opts.explainSelection then printReport(selection, opts.jsonFormat)
                else println(if opts.jsonFormat then fixed.reports.PropReport.json(unit) else CliOutput.propsLine(unit))
              code
            }
          )
        case _ => usageError("usage: fixed ship <file.fixed> -o <exe> [--explain-selection] ...")
    }

  private def selectSourceFile(
      file: String,
      opts: Options,
      ctx: RunCtx
  ): Either[Int, (CompilationUnit, Selector.LinkSelection)] =
    val target = opts.target.getOrElse(LinkModel.hostTarget)
    val lockPath = opts.lockPath.getOrElse(defaultLockPath(file))
    for
      unit <- compileSource(file, ctx)
      pkg = SourceExtractor.extract(unit, packageNameOf(file))
      selection <- executeSelection(List(pkg), target, lockPath, opts)
    yield (unit, selection)

  private def printReport(selection: Selector.LinkSelection, json: Boolean): Unit =
    println(if json then SelectionReport.json(selection) else SelectionReport.text(selection))

  /** Run selection, validate lock/profile/objective, and write the updated application lock file. */
  def executeSelection(
      packages: List[PackageArtifact],
      target: String,
      lockPath: Path,
      opts: Options
  ): Either[Int, Selector.LinkSelection] =
    val loaded =
      for
        priorLock <- AppLock.readIfExists(lockPath)
        profile <- opts.profilePath match
          case None    => Right(None)
          case Some(p) => Profile.read(p).map(Some(_))
        objective <- opts.objectiveSpec match
          case None    => Right(Objective.DefaultCycles)
          case Some(s) => Objective.load(s)
      yield (priorLock, profile, objective)

    loaded match
      case Left(err)                              => Left(linkError(err))
      case Right((priorLock, profile, objective)) =>
        Selector.select(packages, target, priorLock, profile, objective) match
          case Left(diags) =>
            diags.foreach(d => Console.err.println(s"error[${d.code}]: ${d.message}"))
            Left(diags.filter(_.isError).map(_.code.errorClass).minOption.getOrElse(17))
          case Right(selection) =>
            AppLock.write(lockPath, selection.updatedLock) match
              case Left(err) => Console.err.println(s"cannot write application lock: $err"); Left(18)
              case Right(()) => Right(selection)

  private def loadLinkInputs(
      inputs: List[String],
      ctx: RunCtx
  ): Either[Int, (List[PackageArtifact], Option[CompilationUnit])] =
    if inputs.size == 1 && inputs.head.endsWith(".fixed") then
      compileSource(inputs.head, ctx).map(unit =>
        (List(SourceExtractor.extract(unit, packageNameOf(inputs.head))), Some(unit))
      )
    else
      inputs.zipWithIndex
        .foldLeft[Either[Int, List[PackageArtifact]]](Right(Nil)) { case (acc, (input, idx)) =>
          acc.flatMap { xs =>
            val isRoot = idx == 0
            if input.endsWith(".fixed") then
              compileSource(input, ctx).map(unit =>
                xs :+ SourceExtractor.extract(unit, packageNameOf(input)).copy(isRoot = isRoot)
              )
            else PackageReader.readPackage(Path.of(input), isRoot = isRoot).left.map(linkError).map(xs :+ _)
          }
        }
        .flatMap { packages =>
          val byName = packages.map(p => p.name -> p.declarations).toMap
          val stale = packages.flatMap(p => p.dependencyHashes.toList.map(p.name -> _)).flatMap {
            case (importer, (dep, recorded)) =>
              byName.get(dep).fold(Some(s"missing dependency $dep"))(now =>
                InterfaceTier.changed(recorded, now).map(d =>
                  s"stale dependency $dep: `$d` has changed since $importer was compiled"
                )
              )
          }.headOption
          if byName.size != packages.size then Left(linkError("duplicate package name"))
          else
            stale match
              case Some(why) => Left(linkError(why))
              case None      => Right(packages -> None)
        }

  private def compileSource(file: String, ctx: RunCtx): Either[Int, CompilationUnit] =
    val src =
      try Right(SourceFile.fromPath(file))
      catch
        case e: java.io.IOException =>
          Console.err.println(s"cannot read $file: ${e.getMessage}")
          Left(2)
    src.flatMap { sf =>
      val lock = PropsLock.read(sf)
      val unit = Compiler.recorded(
        Compiler.compile(CompilationUnit(
          sf,
          proverSteps = PropsLock.budget(lock, ctx.proverSteps, None),
          lock = Some(lock),
          requireProved = ctx.requireProved,
          noPropCache = ctx.noPropCache,
          constantSteps = ctx.constantSteps
        ))
      )
      emitDiags(unit.source, unit.diagnostics)
      if unit.hasErrors then Left(unit.diagnostics.filter(_.isError).map(_.code.errorClass).minOption.getOrElse(1))
      else Right(unit)
    }

  private def emitDiags(source: SourceFile, ds: Seq[Diagnostic]): Unit =
    if ds.nonEmpty then
      val reporter = new Reporter(source)
      ds.foreach(reporter.add)
      Console.err.println(reporter.formatAll)

  private def shipUnit(unit: CompilationUnit, mode: Mode, out: Path, cfg: ShipConfig): Int =
    Backend.build(unit, mode.on(cfg.target)) match
      case Left(ds) =>
        emitDiags(unit.source, ds)
        ds.filter(_.isError).map(_.code.errorClass).minOption.getOrElse(1)
      case Right((warnings, ir)) =>
        emitDiags(unit.source, warnings)
        writeOrShipIr(ir, out, cfg)

  /** Link compiled package `.ll` artifacts (`pkg::fn` public exports, `fx_u_main`, `internal` private symbols).
    * [[ClosureLink]] first writes the calls of closures. An executable is then built as a program's is
    * ([[Backend.ship]]); a `.ll` output of more than one module needs `llvm-link` (`B004` without it). In the default
    * mode (`default`), a release build of an executable is the program that [[relinked]] compiles, if it does. A release
    * build for this machine uses again what earlier ones made in the directory of the first package ([[ThinLink]]).
    */
  private def linkPackageArtifacts(
      packages: List[PackageArtifact],
      selection: Selector.LinkSelection,
      out: Path,
      cfg: ShipConfig,
      default: Boolean
  ): Int =
    val llPaths = packages.flatMap(_.llvmIrPath)
    val hasBindings = selection.decisions.exists(_.choicePoint.undefinedSymbols.nonEmpty)
    lazy val irs = llPaths.map(Files.readString(_, UTF_8))

    /** Effect instance ids are hashes of package-qualified names; two names on one id would catch the wrong instance. */
    lazy val collisions = InstanceIds.collisions(irs)
    if llPaths.isEmpty then linkError("no compiled LLVM IR (package.ll) found among linked packages")
    else if collisions.nonEmpty then linkError(collisions.mkString("; "))
    else
      val bindings = Option.when(hasBindings)(PackageReader.emitBindingIr(selection.decisions, standaloneModule = true))
      ClosureLink(irs).map(_ ++ bindings) match
        case Left(why)                                       => linkError(why)
        case Right(modules) if !out.toString.endsWith(".ll") =>
          val native = !cfg.dev && cfg.target.isEmpty
          def joined =
            ClosureLink.units(irs).toOption.map((own, calls) =>
              packages.filter(_.llvmIrPath.isDefined).map(_.name).zip(own) ++ List("fx-calls" -> calls) ++
                bindings.map("fx-bindings" -> _)
            )
          val whole = if default && native then relinked(packages, !cfg.stats) else Right(None)
          whole.fold(
            identity,
            fused =>
              val units =
                if native && cfg.sysroot.isEmpty && !cfg.saveTemps then fused.fold(joined)(_.units) else None
              units.flatMap(ThinLink(
                _,
                out,
                llPaths.head.resolveSibling("link"),
                cfg.stats,
                cfg.cpu,
                cfg.compiler
              )) match
                case Some(made) => if cfg.stats then Console.err.println(made.map(_.line).mkString("\n")); 0
                case None       =>
                  fused.fold(Right(modules))(_.modules).fold(
                    linkError,
                    all => writeOrShipIr(all.head, out, cfg, all.tail)
                  )
          )
        case Right(List(ir)) => writeOrShipIr(ir, out, cfg)
        case Right(modules)  => linkLlvmModulesToIr(modules, out)

  /** The program of `packages` compiled from the Core they ship ([[Backend.fused]], Rule CM8.7): only where each has
    * one for that, made with the LLVM IR it has now, and no choice is left to the link. Core that is there and not
    * valid is an error.
    */
  private def relinked(
      packages: List[PackageArtifact],
      internal: Boolean
  ): Either[Int, Option[Backend.Linked]] =
    val dirs = packages.flatMap(p => p.bodyPath.filter(_ => p.shipBodies && p.choicePoints.isEmpty).map(_.getParent))
    if dirs.size != packages.size then Right(None)
    else PackageCompiler.relinked(dirs, internal).left.map(e => linkError(e.message))

  private def runToolchain(toolName: String, missingMsg: String)(exec: (Seq[String] => Int) => Int): Int =
    val log = new StringBuilder
    val rc =
      try exec(Backend.runner(log))
      catch case _: java.io.IOException => -1
    if rc == 0 then 0
    else
      val why = if rc == -1 then missingMsg else s"`$toolName` failed:\n$log"
      Console.err.println(s"error[B004]: $why")
      DiagCode.B004.errorClass

  private def linkLlvmModulesToIr(modules: List[String], out: Path): Int =
    Backend.building(out, keep = false) { dir =>
      val inputs =
        modules.zipWithIndex.map((ir, i) => Files.writeString(dir.resolve(s"${out.getFileName}.$i.ll"), ir, UTF_8))
      val cmd = Seq("llvm-link", "-S", "-o", out.toString) ++ inputs.map(_.toString)
      runToolchain("llvm-link", "multi-module `.ll` output requires `llvm-link` on PATH")(run => run(cmd))
    }

  private def writeOrShipIr(ir: String, out: Path, cfg: ShipConfig, others: List[String] = Nil): Int =
    if out.toString.endsWith(".ll") then
      try
        val _ = Files.writeString(out, ir, UTF_8)
        0
      catch
        case e: java.io.IOException =>
          Console.err.println(s"cannot write output '$out': ${e.getMessage}")
          18
    else
      Backend
        .ship(
          ir = ir,
          out = out,
          stats = cfg.stats,
          target = cfg.target,
          sysroot = cfg.sysroot,
          compiler = cfg.compiler,
          gpuArch = cfg.gpuArch,
          hipcc = cfg.hipcc,
          cpu = cfg.cpu,
          others = others,
          dev = cfg.dev,
          saveTemps = cfg.saveTemps
        )
        .fold(d => { Console.err.println(s"error[${d.code}]: ${d.message}"); d.code.errorClass }, _ => 0)

  private def extractOutput(args: List[String]): Either[String, (Option[Path], List[String])] =
    val idxs = args.zipWithIndex.collect { case ("-o", i) => i }
    if idxs.isEmpty then Right((None, args))
    else if idxs.size > 1 then Left("duplicate -o flag")
    else
      val idx = idxs.head
      if idx + 1 >= args.length then Left("-o requires an output path")
      else Right((Some(Path.of(args(idx + 1))), args.patch(idx, Nil, 2)))

  private def defaultLockPath(firstInput: String): Path =
    val p = Path.of(firstInput).toAbsolutePath
    val dir = if Files.isDirectory(p) then p else Option(p.getParent).getOrElse(Path.of("."))
    dir.resolve(AppLock.DefaultFileName)

  private def packageNameOf(file: String): String =
    Path.of(file).getFileName.toString.stripSuffix(".fixed")

  private def linkError(msg: String): Int =
    val d = Diagnostic(Severity.Error, DiagCode.L001, Span.NoSpan, msg)
    Console.err.println(s"error[${d.code}]: ${d.message}")
    d.code.errorClass

  private def usageError(msg: String): Int =
    Console.err.println(s"usage error: $msg")
    2
