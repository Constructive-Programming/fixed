package fixed.cli

import fixed.ast.Trees
import fixed.diagnostics.{Diagnostic, Reporter}
import fixed.driver.CompilationUnit
import fixed.prover.PropStatus
import fixed.source.SourceFile

/** Centralized stdout/stderr rendering enforcing `spec/reports.md` Rule RP5.5.
  *
  * Every diagnostic, usage error and I/O error goes to standard error in plain text. Standard output carries only the
  * requested payload (a single JSON document in `--format json` mode, or text summary/report in text mode).
  */
object CliOutput:

  /** Print a usage error on stderr and return exit code 2. */
  def usageError(err: CliError): Int =
    Console.err.println(s"usage: ${err.message}")
    if err.showHelpHint then Console.err.println("run 'fixed --help' for usage")
    2

  /** Print an unreadable-input error on stderr and return exit code 2 (Rule RP5.5). */
  def ioReadError(path: String, message: String): Int =
    Console.err.println(s"cannot read $path: $message")
    2

  /** Print an unwritable-output error on stderr and return exit code 18 (Rule RP5.5). */
  def ioWriteError(message: String): Int =
    Console.err.println(s"cannot write the output: $message")
    18

  /** Print a single backend or toolchain diagnostic on stderr. */
  def singleDiagnostic(file: String, d: Diagnostic): Unit =
    Console.err.println(new Reporter(SourceFile.fromString(file, "")).format(d))

  /** Print all diagnostics of `unit` on stderr; a succeeding build prints its warnings here too. */
  def diagnostics(unit: CompilationUnit): Unit =
    val reporter = new Reporter(unit.source)
    unit.diagnostics.foreach(reporter.add)
    if unit.diagnostics.nonEmpty then Console.err.println(reporter.formatAll)

  /** Print diagnostics and the summary line of `unit` on stderr (for commands whose stdout holds another payload). */
  def report(unit: CompilationUnit): Unit =
    diagnostics(unit)
    Console.err.println(summaryLine(unit))

  /** One-line checker summary for `unit` (`<file>: parsed N top-level items[; props: ...]`). */
  def summaryLine(unit: CompilationUnit): String =
    val counted = if unit.hasErrors && unit.props.isEmpty then "" else s"; ${propsLine(unit)}"
    s"${unit.source.path}: ${summary(unit)}$counted"

  /** The static prover's verdict line (`spec/properties.md` Rule P7.7.b). */
  def propsLine(unit: CompilationUnit): String =
    val counts = PropStatus.values.toList.map(st => s"${unit.props.count(_.status == st)} ${st.word}")
    s"props: ${counts.mkString(", ")}"

  private def summary(unit: CompilationUnit): String =
    unit.tree match
      case Some(Trees.CompilationUnit(items, _)) => s"parsed ${items.size} top-level items"
      case Some(other)                           => s"parsed ${other.getClass.getSimpleName}"
      case None                                  => "not parsed"
