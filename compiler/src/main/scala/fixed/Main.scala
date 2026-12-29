package fixed

import java.nio.file.{Files, Path}

import fixed.backend.{Backend, Mode, Steps}
import fixed.cli.{CliError, CliHandlers, CliOutput, CliParser, Command, CommonOptions, CompileAction, OutputFormat}
import fixed.prover.{PropReport, PropsLock}
import fixed.typer.{EffectReport, EffectTables}
import fixed.util.{Diagnostic, SourceFile}

/** Command-line entry point.
  *
  * Delegates parsing and validation to [[fixed.cli.CliParser]], stream-separated rendering to [[fixed.cli.CliOutput]],
  * and optional report/command extensions to [[fixed.cli.CliHandlers]].
  *
  * Diagnostics go to the standard error, requested output to the standard output (`spec/reports.md` Rule RP5.5).
  *
  * Exit codes (`spec/reports.md` Rule RP5.5): 0 for no error, 2 for a usage error (also an input file that cannot be
  * read), 18 for an output that cannot be written, else [[exitCode]].
  */
object Main:
  def main(args: Array[String]): Unit = sys.exit(run(args))

  /** Default explicit wiring for built-in and integrated sibling reports/commands. */
  private[fixed] val defaultHandlers: CliHandlers = CliHandlers(
    verdictJson = Some(PropReport.json),
    verdictsJson = Some(PropReport.json),
    effectsJson = Some(EffectReport.json),
    cardinalityText = Some(CardinalityReport.text),
    cardinalityJson = Some(CardinalityReport.json),
    link = Some((args, opts) => runLink("link" :: args, opts, false)),
    sourceLink = Some(runLink),
    packageCompile = Some(packages.PackageCli.run)
  )

  private def runLink(args: List[String], opts: CommonOptions, stats: Boolean): Int =
    val format = if opts.format == OutputFormat.Json then List("--format", "json") else Nil
    linker.LinkCli.run(args ++ opts.selectionArgs ++ format, opts, stats)

  /** The command `args` asks for, its output printed; its exit code. */
  private[fixed] def run(args: Array[String]): Int = runWith(args, defaultHandlers)

  /** Execute `args` with explicit `handlers` (used for integration and deterministic CLI tests). */
  private[fixed] def runWith(args: Array[String], handlers: CliHandlers): Int =
    CliParser.parse(args.toList) match
      case Left(err)  => CliOutput.usageError(err)
      case Right(cmd) =>
        cmd match
          case Command.Help(topic) =>
            println(CliParser.helpText(topic))
            0
          case Command.Check(files, opts) =>
            runCheck(files, opts, handlers)
          case Command.Compile(file, action, opts) =>
            runCompile(file, action, opts, handlers)
          case Command.Ship(file, out, ship, explainSelection, opts) =>
            runShip(file, out, ship, explainSelection, opts, handlers)
          case Command.Link(linkArgs, opts) =>
            handlers.link match
              case Some(runLink) => runLink(linkArgs, opts)
              case None          => CliOutput.usageError(CliError("command 'link' is not implemented yet"))

  /** The exit code of a run that reported `diagnostics` (Rule RP5.5): the smallest class among its errors, or 0 when
    * it has none.
    */
  private[fixed] def exitCode(diagnostics: Seq[Diagnostic]): Int =
    diagnostics.filter(_.isError).map(_.code.errorClass).minOption.getOrElse(0)

  /** The build mode `args` ask for, and the other arguments (preserved for unit-test compatibility). */
  private[fixed] def modeOf(args: List[String]): (Mode, List[String]) =
    val (flags, passed) =
      args.partition(a =>
        Set(
          "--no-specialise",
          "--no-ownership-clones",
          "--no-frames",
          "--no-fusion",
          "--no-scalar",
          "--no-step-copies",
          "--no-parallel",
          "--no-flat-values",
          "--no-recursive-inline"
        )(a)
      )
    val sizeFlag = "--max-step-inline-size="
    val size = passed.find(a => a.startsWith(sizeFlag) && a.stripPrefix(sizeFlag).toIntOption.exists(_ >= 0))
    val others = passed.filterNot(size.contains)
    val steps =
      Option.unless(flags.contains("--no-step-copies"))(size.fold(Steps.defaultSize)(_.stripPrefix(sizeFlag).toInt))
    val at = others.indexOf("--budget")
    val budget = if at < 0 then None else others.lift(at + 1).flatMap(_.toIntOption).filter(_ >= 0)
    val rest = if budget.isDefined then others.patch(at, Nil, 2) else others
    val mode = if flags.contains("--no-specialise") then Mode.NoSpecialise else budget.fold(Mode.Default)(Mode(_))
    (
      mode.copy(
        ownership = !flags.contains("--no-ownership-clones"),
        frames = !flags.contains("--no-frames"),
        fusion = !flags.contains("--no-fusion"),
        scalar = !flags.contains("--no-scalar"),
        parallel = !flags.contains("--no-parallel"),
        flat = !flags.contains("--no-flat-values"),
        recursiveInline = !flags.contains("--no-recursive-inline"),
        steps = steps
      ),
      rest
    )

  /** The static prover's budget `args` ask for (`--prover-steps=N`), and the other arguments. */
  private[fixed] def proverSteps(args: List[String]): (Option[Long], List[String]) =
    val flag = "--prover-steps="
    val asked = args.find(a => a.startsWith(flag) && a.stripPrefix(flag).toLongOption.exists(_ >= 0))
    (asked.map(_.stripPrefix(flag).toLong), args.filterNot(asked.contains))

  /** The `ship` target options `args` ask for, and the other arguments. */
  private[fixed] def shipOptions(
      args: List[String]
  ): (Option[String], Option[Path], Option[String], Option[String], Option[String], List[String]) =
    val flags = List("--target=", "--sysroot=", "--clang=", "--gpu-arch=", "--hipcc=")
    def value(flag: String) = args.find(_.startsWith(flag)).map(_.stripPrefix(flag))
    (
      value("--target="),
      value("--sysroot=").map(Path.of(_)),
      value("--clang="),
      value("--gpu-arch="),
      value("--hipcc="),
      args.filterNot(a => flags.exists(a.startsWith))
    )

  /** The static prover's verdict line (`spec/properties.md` Rule P7.7.b): the count of each status, in a fixed order. */
  private[fixed] def props(unit: CompilationUnit): String = CliOutput.propsLine(unit)

  private def load(src: SourceFile, opts: CommonOptions): CompilationUnit =
    val unit = CompilationUnit(
      src,
      proverSteps = PropsLock.budget(src, opts.proverSteps),
      requireProved = opts.requireProved,
      noPropCache = opts.noPropCache,
      parameterSpecificity = opts.parameterSpecificity
    )
    PropsLock.record(Compiler.compile(unit))

  private def runCheck(files: List[String], opts: CommonOptions, handlers: CliHandlers): Int =
    opts.format match
      case OutputFormat.Json if handlers.verdictsJson.isEmpty =>
        CliOutput.usageError(CliError("--format json for check is not implemented yet"))
      case _ =>
        readAll(files) match
          case Left(code)     => code
          case Right(sources) =>
            val units = sources.map(load(_, opts))
            opts.format match
              case OutputFormat.Text =>
                units.foreach { u =>
                  CliOutput.diagnostics(u)
                  println(CliOutput.summaryLine(u))
                }
              case OutputFormat.Json =>
                units.foreach(CliOutput.diagnostics)
                handlers.verdictsJson.foreach(render => println(render(units)))
            exitCode(units.flatMap(_.diagnostics))

  private def runCompile(file: String, action: CompileAction, opts: CommonOptions, handlers: CliHandlers): Int =
    action match
      case CompileAction.EmitIr(out) =>
        val inputPath = Path.of(file)
        val isPackageInput =
          Option(inputPath.getFileName).exists(_.toString == "fixed.json") || Files.isDirectory(inputPath)
        (isPackageInput, handlers.packageCompile) match
          case (true, Some(runPackage)) =>
            runPackage(inputPath, out, opts)
          case _ =>
            requireBuildFormat(opts.format, handlers).getOrElse {
              withCompiled(file, opts)(u => backend(u, opts, handlers)(write(out, _)))
            }
      case CompileAction.ExplainMemory =>
        withCompiled(file, opts)(u => explainMemory(u, opts.format, opts.mode, handlers))
      case CompileAction.ExplainEffects =>
        if opts.format == OutputFormat.Json && handlers.effectsJson.isEmpty then
          CliOutput.usageError(CliError("--format json for --explain-effects is not implemented yet"))
        else withCompiled(file, opts)(u => explainEffects(u, opts.format, handlers))
      case CompileAction.ExplainCardinality =>
        val renderer = opts.format match
          case OutputFormat.Text => handlers.cardinalityText
          case OutputFormat.Json => handlers.cardinalityJson
        renderer match
          case None =>
            CliOutput.usageError(CliError("--explain-cardinality is not implemented yet"))
          case Some(render) =>
            withCompiled(file, opts)(u => explainCardinality(u, render))
      case CompileAction.ExplainSelection if handlers.sourceLink.isDefined =>
        handlers.sourceLink.get(List("compile", file, "--explain-selection"), opts, false)
      case CompileAction.ExplainSelection =>
        handlers.selectionReport match
          case None =>
            CliOutput.usageError(CliError("--explain-selection is not implemented yet"))
          case Some(render) =>
            withCompiled(file, opts)(u => explainSelection(u, opts.format, render))

  private def runShip(
      file: String,
      out: Path,
      ship: fixed.cli.ShipConfig,
      explainSel: Boolean,
      opts: CommonOptions,
      handlers: CliHandlers
  ): Int =
    if (explainSel || opts.selectionArgs.nonEmpty) && handlers.sourceLink.isDefined then
      val args = List("ship", file, "-o", out.toString) ++ List(
        Option.when(explainSel)("--explain-selection"),
        ship.target.map("--target=" + _),
        ship.compiler.map("--clang=" + _),
        ship.sysroot.map(p => s"--sysroot=$p"),
        ship.hipcc.map("--hipcc=" + _),
        ship.gpuArch.map("--gpu-arch=" + _),
        ship.cpu.map("--cpu=" + _)
      ).flatten
      handlers.sourceLink.get(args, opts, ship.stats)
    else if explainSel && handlers.selectionReport.isEmpty then
      CliOutput.usageError(CliError("--explain-selection is not implemented yet"))
    else
      val formatCheck = if explainSel then None else requireBuildFormat(opts.format, handlers)
      formatCheck.getOrElse {
        withCompiled(file, opts) { unit =>
          backend(unit, opts.copy(mode = opts.mode.on(ship.target)), handlers, emitSuccessPayload = !explainSel) { ir =>
            val shipCode = Backend
              .ship(
                ir,
                out,
                stats = ship.stats,
                target = ship.target,
                sysroot = ship.sysroot,
                compiler = ship.compiler,
                gpuArch = ship.gpuArch,
                hipcc = ship.hipcc,
                cpu = ship.cpu
              )
              .fold(d => { CliOutput.singleDiagnostic(file, d); exitCode(List(d)) }, _ => 0)
            if shipCode == 0 && explainSel then
              handlers.selectionReport.get(unit, opts.format) match
                case Right(rendered) =>
                  println(rendered)
                  0
                case Left((errCode, msg)) =>
                  Console.err.println(msg)
                  errCode
            else shipCode
          }
        }
      }

  private def requireBuildFormat(format: OutputFormat, handlers: CliHandlers): Option[Int] =
    Option.when(format == OutputFormat.Json && handlers.verdictJson.isEmpty)(
      CliOutput.usageError(CliError("--format json for compile/ship is not implemented yet"))
    )

  private def withCompiled(file: String, opts: CommonOptions)(use: CompilationUnit => Int): Int =
    read(file) match
      case Left(code) => code
      case Right(src) => use(load(src, opts))

  /** Lower the checked `unit` to LLVM IR and hand the IR to `use`, then print the verdict payload; on an error, its
    * [[exitCode]]. An output that `use` cannot write is 18.
    */
  private def backend(
      unit: CompilationUnit,
      opts: CommonOptions,
      handlers: CliHandlers,
      emitSuccessPayload: Boolean = true
  )(use: String => Int): Int =
    if unit.hasErrors then
      CliOutput.report(unit)
      exitCode(unit.diagnostics)
    else
      Backend.build(unit, opts.mode) match
        case Left(ds) =>
          CliOutput.report(unit.report(ds))
          exitCode(ds)
        case Right((warnings, ir)) =>
          CliOutput.diagnostics(unit.report(warnings))
          val code =
            try use(ir)
            catch
              case e: java.io.IOException =>
                CliOutput.ioWriteError(e.getMessage)
          if code == 0 && emitSuccessPayload then
            opts.format match
              case OutputFormat.Text => println(CliOutput.propsLine(unit))
              case OutputFormat.Json => handlers.verdictJson.foreach(render => println(render(unit)))
          code

  /** Print the memory report of the checked `unit`, after its warnings; on an error, its [[exitCode]]. */
  private def explainMemory(
      unit: CompilationUnit,
      format: OutputFormat,
      mode: Mode,
      handlers: CliHandlers
  ): Int =
    Option.when(!unit.hasErrors)(
      Backend.analyse(
        unit,
        mode.budget,
        mode.ownership,
        mode.fusion,
        mode.scalar,
        mode.steps,
        flat = mode.flat,
        recursiveInline = mode.recursiveInline
      )
    ) match
      case Some(Right(a)) =>
        CliOutput.diagnostics(unit)
        val rendered = format match
          case OutputFormat.Json => handlers.memoryJson(unit, a, mode.frames)
          case OutputFormat.Text => handlers.memoryText(unit, a, mode.frames)
        println(rendered)
        0
      case Some(Left(ds)) =>
        CliOutput.report(unit.report(ds))
        exitCode(ds)
      case None =>
        CliOutput.report(unit)
        exitCode(unit.diagnostics)

  /** The effect summary tables of `unit`'s functions (`spec/effects.md` Rule E3.6.e.4), after its diagnostics. */
  private def explainEffects(unit: CompilationUnit, format: OutputFormat, handlers: CliHandlers): Int =
    CliOutput.report(unit)
    unit.typing.foreach { s =>
      val rendered = format match
        case OutputFormat.Text => EffectTables.report(s, unit.source)
        case OutputFormat.Json => handlers.effectsJson.map(_(unit)).getOrElse("")
      if rendered.nonEmpty || format == OutputFormat.Text then println(rendered)
    }
    exitCode(unit.diagnostics)

  /** Print the cardinality report of a checked `unit`, after its warnings; on an error, its [[exitCode]]. */
  private def explainCardinality(unit: CompilationUnit, render: CompilationUnit => String): Int =
    if unit.hasErrors then
      CliOutput.report(unit)
      exitCode(unit.diagnostics)
    else
      CliOutput.diagnostics(unit)
      println(render(unit))
      0

  /** Print the selection report of a checked `unit`, after its warnings; on an error, its [[exitCode]]. */
  private def explainSelection(
      unit: CompilationUnit,
      format: OutputFormat,
      render: (CompilationUnit, OutputFormat) => Either[(Int, String), String]
  ): Int =
    if unit.hasErrors then
      CliOutput.report(unit)
      exitCode(unit.diagnostics)
    else
      render(unit, format) match
        case Right(out) =>
          CliOutput.diagnostics(unit)
          println(out)
          0
        case Left((code, msg)) =>
          CliOutput.diagnostics(unit)
          Console.err.println(msg)
          code

  /** The source at `path`; one that cannot be read is a usage error (exit 2), before any phase runs. */
  private def read(path: String): Either[Int, SourceFile] =
    try Right(SourceFile.fromPath(path))
    catch case e: java.io.IOException => Left(CliOutput.ioReadError(path, e.getMessage))

  private def readAll(paths: List[String]): Either[Int, List[SourceFile]] =
    paths.foldLeft[Either[Int, List[SourceFile]]](Right(Nil)) { (acc, p) =>
      for
        prev <- acc
        src <- read(p)
      yield prev :+ src
    }

  private def write(out: Path, ir: String): Int =
    val _ = Files.writeString(out, ir)
    0
