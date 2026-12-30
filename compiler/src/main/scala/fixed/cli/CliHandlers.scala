package fixed.cli

import java.nio.file.Path

import fixed.backend.{Analysed, MemoryReport}
import fixed.driver.CompilationUnit

/** Explicit report and command wiring points for sibling modules (no reflection or mutable registry). */
final case class CliHandlers(
    memoryText: (CompilationUnit, Analysed, Boolean) => String = MemoryReport.text,
    memoryJson: (CompilationUnit, Analysed, Boolean) => String = MemoryReport.json,
    verdictJson: Option[CompilationUnit => String] = None,
    verdictsJson: Option[Seq[CompilationUnit] => String] = None,
    effectsJson: Option[CompilationUnit => String] = None,
    cardinalityText: Option[CompilationUnit => String] = None,
    cardinalityJson: Option[CompilationUnit => String] = None,
    selectionReport: Option[(CompilationUnit, OutputFormat) => Either[(Int, String), String]] = None,
    sourceLink: Option[(List[String], CommonOptions, ShipConfig) => Int] = None,
    link: Option[(List[String], CommonOptions) => Int] = None,
    packageCompile: Option[(Path, Path, CommonOptions) => Int] = None
)

object CliHandlers:
  val Default: CliHandlers = CliHandlers()
