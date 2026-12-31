package fixed.cli

import java.nio.file.{Files, Path}

import fixed.backend.{Constants, Mode}
import fixed.diagnostics.{Diagnostic, Reporter}
import fixed.driver.PackageCompiler
import fixed.packages.*
import fixed.reports.PropReport
import fixed.source.SourceFile
import fixed.specificity.SpecificityMode

/** Isolated CLI entry point for package compilation so `Main.scala` stays minimal for CLI-worker coordination. */
object PackageCli:

  def run(target: Path, out: Path, opts: CommonOptions): Int =
    compile(
      target.toString,
      out.toString,
      opts.proverSteps,
      opts.requireProved,
      opts.mode,
      opts.format,
      opts.noPropCache,
      opts.constantSteps,
      opts.parameterSpecificity
    )

  /** True if `arg` refers to a `fixed.json` manifest file or a directory containing `fixed.json`. */
  def isPackageTarget(arg: String): Boolean =
    val p = Path.of(arg)
    arg.endsWith(PackageCodec.ManifestFile) ||
    (Files.isDirectory(p) && Files.isRegularFile(p.resolve(PackageCodec.ManifestFile)))

  /** Compile a package target into `outDir` and print diagnostics to stderr, props verdict to stdout. */
  def compile(
      target: String,
      outDir: String,
      cliProverSteps: Option[Long],
      requireProved: Boolean,
      mode: Mode,
      format: OutputFormat = OutputFormat.Text,
      noPropCache: Boolean = false,
      constantSteps: Int = Constants.defaultSteps,
      parameterSpecificity: SpecificityMode = SpecificityMode.Default
  ): Int =
    PackageCompiler.compile(
      manifestPath = Path.of(target),
      outDir = Path.of(outDir),
      cliProverSteps = cliProverSteps,
      requireProved = requireProved,
      noPropCache = noPropCache,
      mode = mode,
      constantSteps = constantSteps,
      parameterSpecificity = parameterSpecificity
    ) match
      case Right(res) =>
        printDiagnostics(res.unit.source, res.warnings)
        println(if format == OutputFormat.Json then PropReport.json(res.unit) else CliOutput.propsLine(res.unit))
        0
      case Left(PackageError.CompilationFailed(ds, code)) =>
        val fallback = SourceFile.fromString(target, "")
        printDiagnostics(fallback, ds)
        code
      case Left(err) =>
        Console.err.println(err.message)
        err.exitCode

  private def printDiagnostics(fallback: SourceFile, ds: List[Diagnostic]): Unit =
    if ds.nonEmpty then
      val reporter = new Reporter(fallback)
      ds.foreach(reporter.add)
      Console.err.println(reporter.formatAll)
