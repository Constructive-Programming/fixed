package fixed.linker

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}

import scala.annotation.tailrec

import fixed.backend.{Backend, InstanceIds, Mode}
import fixed.cli.CommonOptions
import fixed.linker.LinkModel.PackageArtifact
import fixed.prover.PropsLock
import fixed.util.{DiagCode, Diagnostic, Reporter, Severity, SourceFile, Span}
import fixed.{CompilationUnit, Compiler}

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
      jsonFormat: Boolean = false
  )

  final private case class RunCtx(
      mode: Mode,
      stats: Boolean,
      proverSteps: Option[Long],
      requireProved: Boolean,
      noPropCache: Boolean
  )

  final private case class ShipCfg(
      stats: Boolean,
      target: Option[String],
      tools: Map[String, String] = Map.empty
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
      stats: Boolean
  ): Int =
    val ctx = RunCtx(common.mode, stats, common.proverSteps, common.requireProved, common.noPropCache)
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
                    val shipCfg = ShipCfg(ctx.stats, opts.target)
                    val outCode = outOpt match
                      case None      => 0
                      case Some(out) =>
                        sourceUnitOpt match
                          case Some(unit) =>
                            val overrides = SourceExtractor.selectionOverrides(unit, selection)
                            shipUnit(unit, ctx.mode.copy(selections = overrides), out, shipCfg)
                          case None =>
                            linkPackageArtifacts(packages, selection, out, shipCfg)
                    if outCode == 0 && opts.explainSelection then printReport(selection, opts.jsonFormat)
                    outCode
    }

  private def runShipWithLinker(tail: List[String], ctx: RunCtx): Int =
    val (toolMap, afterShip) = extractToolFlags(tail)
    if toolMap.values.exists(_.isEmpty) then usageError("empty ship tool flag value")
    else
      withParsedOptions(afterShip) { (opts, rest) =>
        rest match
          case file :: "-o" :: out :: Nil =>
            selectSourceFile(file, opts, ctx).fold(
              identity,
              { (unit, selection) =>
                val overrides = SourceExtractor.selectionOverrides(unit, selection)
                val cfg = ShipCfg(ctx.stats, opts.target, toolMap)
                val code = shipUnit(unit, ctx.mode.copy(selections = overrides), Path.of(out), cfg)
                if code == 0 then
                  if opts.explainSelection then printReport(selection, opts.jsonFormat)
                  else println(if opts.jsonFormat then fixed.prover.PropReport.json(unit) else fixed.Main.props(unit))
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
          val byName = packages.map(p => p.name -> p.interfaceHash).toMap
          val stale = packages.flatMap(_.dependencyHashes).find { (dep, hash) =>
            !byName.get(dep).flatten.contains(hash)
          }
          if byName.size != packages.size then Left(linkError("duplicate package name"))
          else
            stale match
              case Some((dep, _)) => Left(linkError(s"missing or stale dependency $dep"))
              case None           => Right(packages -> None)
        }

  private def compileSource(file: String, ctx: RunCtx): Either[Int, CompilationUnit] =
    val src =
      try Right(SourceFile.fromPath(file))
      catch
        case e: java.io.IOException =>
          Console.err.println(s"cannot read $file: ${e.getMessage}")
          Left(2)
    src.flatMap { sf =>
      val budget = PropsLock.budget(sf, ctx.proverSteps)
      val unit = PropsLock.record(
        Compiler.compile(CompilationUnit(
          sf,
          proverSteps = budget,
          requireProved = ctx.requireProved,
          noPropCache = ctx.noPropCache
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

  private def shipUnit(unit: CompilationUnit, mode: Mode, out: Path, cfg: ShipCfg): Int =
    Backend.build(unit, mode) match
      case Left(ds) =>
        emitDiags(unit.source, ds)
        ds.filter(_.isError).map(_.code.errorClass).minOption.getOrElse(1)
      case Right((warnings, ir)) =>
        emitDiags(unit.source, warnings)
        writeOrShipIr(ir, out, cfg)

  /** Link compiled package `.ll` artifacts (`pkg::fn` public exports, `fx_u_main`, `internal` private symbols).
    * Avoids raw IR concatenation: uses `llvm-link -S` for multi-module `.ll` outputs (rejecting with `B004` if
    * `llvm-link` is unavailable), and compiles `fixed_rt.c` bitcode + separate `.ll` + binding modules via `clang`
    * for native executables.
    */
  private def linkPackageArtifacts(
      packages: List[PackageArtifact],
      selection: Selector.LinkSelection,
      out: Path,
      cfg: ShipCfg
  ): Int =
    val llPaths = packages.flatMap(_.llvmIrPath)
    val hasBindings = selection.decisions.exists(_.choicePoint.undefinedSymbols.nonEmpty)

    /** Effect instance ids are hashes of package-qualified names; two names on one id would catch the wrong instance. */
    lazy val collisions = InstanceIds.collisions(llPaths.map(Files.readString(_, UTF_8)))
    if llPaths.isEmpty then linkError("no compiled LLVM IR (package.ll) found among linked packages")
    else if collisions.nonEmpty then linkError(collisions.mkString("; "))
    else if out.toString.endsWith(".ll") then
      if llPaths.size == 1 && !hasBindings then writeOrShipIr(Files.readString(llPaths.head, UTF_8), out, cfg)
      else linkLlvmModulesToIr(llPaths, selection.decisions, hasBindings, out)
    else linkSeparateModules(llPaths, selection.decisions, hasBindings, out, cfg)

  private def writeBindingModule(dir: Path, stem: String, decisions: List[Selector.ChoiceDecision]): Path =
    val bindingPath = dir.resolve(s"$stem.bindings.ll")
    val _ = Files.writeString(bindingPath, PackageReader.emitBindingIr(decisions, standaloneModule = true), UTF_8)
    bindingPath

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

  private def linkLlvmModulesToIr(
      llPaths: List[Path],
      decisions: List[Selector.ChoiceDecision],
      hasBindings: Boolean,
      out: Path
  ): Int =
    val dir = Backend.outputDir(out)
    val inputs = llPaths ++ Option.when(hasBindings)(writeBindingModule(dir, out.getFileName.toString, decisions))
    val cmd = Seq("llvm-link", "-S", "-o", out.toString) ++ inputs.map(_.toString)
    runToolchain("llvm-link", "multi-module `.ll` output requires `llvm-link` on PATH")(run => run(cmd))

  private def linkSeparateModules(
      llPaths: List[Path],
      decisions: List[Selector.ChoiceDecision],
      hasBindings: Boolean,
      out: Path,
      cfg: ShipCfg
  ): Int =
    val dir = Backend.outputDir(out)
    val cc = Backend.compilerFor(cfg.target, cfg.tools.get("--clang="))
    val platform = cfg.target.toList.map(t => s"--target=$t") ++
      cfg.tools.get("--sysroot=").toList.map(r => s"--sysroot=$r") ++
      Backend.cpuFlags(cfg.target, cfg.tools.get("--cpu="))
    val rtSrc = Backend.writeRuntime(dir, "fixed_rt.c")
    val rtBc = dir.resolve(s"${out.getFileName}.rt.bc")
    val rtCmd = Seq(cc, "-O2", "-std=c11", "-c", "-emit-llvm") ++ platform ++
      (if cfg.stats then Seq("-DFX_STATS") else Nil) ++ Seq("-o", rtBc.toString, rtSrc.toString)
    val extraBinding = Option.when(hasBindings)(writeBindingModule(dir, out.getFileName.toString, decisions))
    val linkCmd = Seq(cc, "-O2", "-Wno-override-module") ++ platform ++
      Seq("-o", out.toString) ++ (llPaths ++ extraBinding).map(_.toString) ++ Seq(rtBc.toString, "-lm")
    runToolchain(cc, s"`$cc` not found on PATH") { run =>
      val rtRc = run(rtCmd)
      if rtRc != 0 then rtRc else run(linkCmd)
    }

  private def writeOrShipIr(ir: String, out: Path, cfg: ShipCfg): Int =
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
          sysroot = cfg.tools.get("--sysroot=").map(Path.of(_)),
          compiler = cfg.tools.get("--clang="),
          gpuArch = cfg.tools.get("--gpu-arch="),
          hipcc = cfg.tools.get("--hipcc="),
          cpu = cfg.tools.get("--cpu=")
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

  private def extractToolFlags(args: List[String]): (Map[String, String], List[String]) =
    val prefixes = List("--sysroot=", "--clang=", "--gpu-arch=", "--hipcc=", "--cpu=")
    val (matched, others) = args.partition(a => prefixes.exists(a.startsWith))
    val kv = matched.flatMap(a => prefixes.find(a.startsWith).map(p => p -> a.stripPrefix(p))).toMap
    (kv, others)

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
