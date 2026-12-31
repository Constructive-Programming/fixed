package fixed.cli

import java.nio.file.Path

import fixed.backend.{Constants, Mode}
import fixed.specificity.SpecificityMode

/** Output format for commands and reports (`--format text|json`). */
enum OutputFormat:
  case Text, Json

/** Target and instrumentation options accepted only by `fixed ship`. */
final case class ShipConfig(
    stats: Boolean = false,
    target: Option[String] = None,
    compiler: Option[String] = None,
    sysroot: Option[Path] = None,
    hipcc: Option[String] = None,
    gpuArch: Option[String] = None,
    cpu: Option[String] = None,
    dev: Boolean = false,
    saveTemps: Boolean = false
)

/** Common options shared across checking, compilation and shipping. */
final case class CommonOptions(
    mode: Mode = Mode.Default,
    proverSteps: Option[Long] = None,
    constantSteps: Int = Constants.defaultSteps,
    requireProved: Boolean = false,
    noPropCache: Boolean = false,
    format: OutputFormat = OutputFormat.Text,
    selectionArgs: List[String] = Nil,
    parameterSpecificity: SpecificityMode = SpecificityMode.Default
)

/** The action requested of `fixed compile`. */
enum CompileAction:
  case EmitIr(out: Path)
  case ExplainMemory
  case ExplainEffects
  case ExplainCardinality
  case ExplainSelection

/** A validated command-line invocation. */
enum Command:
  case Help(topic: Option[String])
  case Check(files: List[String], options: CommonOptions)
  case Compile(file: String, action: CompileAction, options: CommonOptions)
  case Ship(
      file: String,
      out: Path,
      ship: ShipConfig,
      explainSelection: Boolean,
      options: CommonOptions
  )
  case Link(args: List[String], options: CommonOptions)

/** A command-line validation error (Rule RP5.5, exit class 2). */
final case class CliError(message: String, showHelpHint: Boolean = true)
