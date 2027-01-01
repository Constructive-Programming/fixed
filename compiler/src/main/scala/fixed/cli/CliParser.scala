package fixed.cli

import java.nio.file.{Files, Path}

import scala.annotation.tailrec

import dev.constructive.eo.edit.*
import fixed.backend.{Constants, Mode, Steps}
import fixed.specificity.SpecificityMode

/** Pure command-line parser and validator for `fixed`.
  *
  * Rejects unknown commands, unimplemented/retired subcommands, composed commands (`+`), unknown or malformed flags,
  * command-mismatched flags (e.g., `--stats` outside `ship`), and conflicting actions, while preserving legitimate file
  * paths (including `./link`, `link.fixed`, existing files, and paths after `--`).
  */
object CliParser:

  private val builtCommands: Set[String] = Set("compile", "ship", "link", "help")
  private val plannedCommands: Set[String] = Set("release", "falsify", "test", "bench")
  private val retiredCommands: Set[String] = Set("verify")
  private val reservedCommands: Set[String] = builtCommands ++ plannedCommands ++ retiredCommands

  private[cli] val boolModeFlags: Set[String] = Set(
    "--no-specialise",
    "--no-ownership-clones",
    "--no-frames",
    "--no-fusion",
    "--fuse-imports",
    "--no-scalar",
    "--no-step-copies",
    "--no-parallel",
    "--no-flat-values",
    "--no-recursive-inline",
    "--no-loans",
    "--no-frame-reuse",
    "--no-local-clauses"
  )

  private val equalsShipFlags: Set[String] =
    Set("--target", "--sysroot", "--clang", "--gpu-arch", "--hipcc", "--cpu")

  private val selectionFlags = Set("--lock", "--profile", "--objective", "--cost-fn")

  private val explainFlags: Set[String] =
    Set("--explain-memory", "--explain-effects", "--explain-cardinality", "--explain-selection")

  private val knownBoolFlags: Set[String] =
    boolModeFlags ++ explainFlags ++ Set(
      "--require-proved",
      "--no-prop-cache",
      "--no-warn-parameter-specificity",
      "--stats",
      "--dev",
      "--save-temps",
      "--help",
      "-h"
    )

  private val knownEqualsFlags: Set[String] =
    equalsShipFlags ++ Set(
      "--prover-steps",
      "--constant-steps",
      "--max-step-inline-size",
      "--format",
      "--budget",
      "--warn-parameter-specificity"
    )

  private val knownSpaceFlags: Set[String] = Set("-o", "--format", "--budget")

  final private case class RawFlags(
      noSpecialise: Boolean = false,
      noOwnership: Boolean = false,
      noFrames: Boolean = false,
      noFusion: Boolean = false,
      fuseImports: Boolean = false,
      noScalar: Boolean = false,
      noStepCopies: Boolean = false,
      noParallel: Boolean = false,
      noFlatValues: Boolean = false,
      constantSteps: Int = Constants.defaultSteps,
      noRecursiveInline: Boolean = false,
      noLoans: Boolean = false,
      noFrameReuse: Boolean = false,
      noLocalClauses: Boolean = false,
      maxStepInlineSize: Option[Int] = None,
      budget: Option[Int] = None,
      proverSteps: Option[Long] = None,
      requireProved: Boolean = false,
      noPropCache: Boolean = false,
      parameterSpecificity: Option[SpecificityMode] = None,
      format: Option[OutputFormat] = None,
      out: Option[Path] = None,
      explainMemory: Boolean = false,
      explainEffects: Boolean = false,
      explainCardinality: Boolean = false,
      explainSelection: Boolean = false,
      selectionArgs: List[String] = Nil,
      ship: ShipConfig = ShipConfig()
  ):
    def mode: Mode =
      val base = if noSpecialise then Mode.NoSpecialise else budget.fold(Mode.Default)(Mode(_))
      val steps = Option.unless(noStepCopies)(maxStepInlineSize.getOrElse(Steps.defaultSize))
      base.copy(
        ownership = !noOwnership,
        frames = !noFrames,
        fusion = !noFusion,
        fuseImports = fuseImports,
        scalar = !noScalar,
        parallel = !noParallel,
        flat = !noFlatValues,
        recursiveInline = !noRecursiveInline,
        steps = steps,
        internal = !ship.stats,
        loans = !noLoans && !ship.dev,
        frameReuse = !noFrameReuse,
        localClauses = !noLocalClauses
      )

    def common: CommonOptions =
      CommonOptions(
        mode = mode,
        proverSteps = proverSteps,
        constantSteps = constantSteps,
        requireProved = requireProved,
        noPropCache = noPropCache,
        format = format.getOrElse(OutputFormat.Text),
        selectionArgs = selectionArgs,
        parameterSpecificity = parameterSpecificity.getOrElse(SpecificityMode.Default)
      )

    def hasShipOnly: Option[String] =
      if ship.stats then Some("--stats")
      else if ship.dev then Some("--dev")
      else if ship.saveTemps then Some("--save-temps")
      else if ship.target.isDefined then Some("--target")
      else if ship.sysroot.isDefined then Some("--sysroot")
      else if ship.compiler.isDefined then Some("--clang")
      else if ship.gpuArch.isDefined then Some("--gpu-arch")
      else if ship.hipcc.isDefined then Some("--hipcc")
      else if ship.cpu.isDefined then Some("--cpu")
      else None

    def hasCompileOnly: Option[String] =
      if explainMemory then Some("--explain-memory")
      else if explainEffects then Some("--explain-effects")
      else if explainCardinality then Some("--explain-cardinality")
      else None

  /** Parse and validate `args` into a [[Command]] or a [[CliError]]. */
  def parse(args: List[String]): Either[CliError, Command] =
    normalizeLeadingSeparator(args) match
      case Left(err)                    => Left(err)
      case Right((Nil, Nil))            => Left(CliError("missing command or input file"))
      case Right((Nil, literalFiles))   => Right(Command.Check(literalFiles, CommonOptions()))
      case Right((beforeDash, literal)) =>
        parseActive(beforeDash, literal)

  /** Help text printed to stdout for `fixed --help` / `fixed help [topic]` (exit code 0). */
  def helpText(topic: Option[String]): String =
    topic match
      case Some("compile") =>
        """usage: fixed compile <file.fixed> (-o <out.ll> | --explain-memory | --explain-effects | --explain-cardinality | --explain-selection) [options]
          |
          |       fixed compile <package-dir or fixed.json> -o <out-dir> [options]
          |Actions (mutually exclusive):
          |  -o <out.ll>             Write LLVM IR to <out.ll>
          |  --explain-memory        Print memory and specialisation report
          |  --explain-effects       Print effect summary tables
          |  --explain-cardinality   Print type/signature cardinality report
          |  --explain-selection     Print representation selection report
          |
          |Options:
          |  --format <text|json>    Output format (also --format=<text|json>)
          |  --prover-steps=<n>      Static prover step budget per prop
          |  --constant-steps=<n>    Steps the compiler runs per constant (default 5000000)
          |  --require-proved        Treat open or assumed props as error E106
          |  --no-prop-cache         Prove again; take no result from props.lock
          |  --warn-parameter-specificity=<off|default|all>  Control W119 warnings
          |  --no-warn-parameter-specificity                 Disable W119 warnings
          |  --no-specialise         Build only mandatory versions
          |  --budget <n>            Clone budget (also --budget=<n>)
          |  --no-ownership-clones   Disable non-fip ownership clones
          |  --no-frames             Keep cells on the heap
          |  --no-fusion             Disable unfold/fold fusion
          |  --fuse-imports          Fuse lists with copies of imported packages' code (packages)
          |  --no-scalar             Disable scalar replacement
          |  --max-step-inline-size=<n>  Bound optional closure step copies
          |  --no-step-copies        Disable optional closure step copies
          |  --no-recursive-inline   Disable bounded recursive inlining
          |  --no-local-clauses      Keep the continuation of every handler in cells
          |  --no-loans              Let no frame cell borrow
          |  --no-frame-reuse        Rebuild no frame cell in place
          |  --no-parallel           Run every loop on one thread
          |  -h, --help              Show this help message""".stripMargin
      case Some("ship") =>
        """usage: fixed ship <file.fixed> -o <out> [ship options] [options]
          |
          |Ship options:
          |  -o <out>                Output executable or target module (required)
          |  --dev                   Build sooner, for a program that runs several times slower
          |  --stats                 Build runtime counters into the executable
          |  --save-temps            Keep the files the build makes on its way, beside the output
          |  --target=<triple>       Cross-compile target (e.g., wasm32-wasip1, amdgcn)
          |  --sysroot=<dir>         Override WASI sysroot directory
          |  --clang=<path>          Override clang executable path
          |  --cpu=<name>            Processor the program may assume (e.g., x86-64-v3, native)
          |  --gpu-arch=<gfx...>     AMD GPU target ISA for --target=amdgcn
          |  --hipcc=<path>          Override hipcc host compiler for --target=amdgcn
          |  --explain-selection     Emit representation selection report
          |
          |Common options:
          |  --format <text|json>    Output format (also --format=<text|json>)
          |  --prover-steps=<n>      Static prover step budget per prop
          |  --constant-steps=<n>    Steps the compiler runs per constant (default 5000000)
          |  --require-proved        Treat open or assumed props as error E106
          |  --no-prop-cache         Prove again; take no result from props.lock
          |  --warn-parameter-specificity=<off|default|all>, --no-warn-parameter-specificity
          |  --no-specialise, --budget <n>, --no-ownership-clones, --no-frames,
          |  --no-fusion, --no-scalar, --max-step-inline-size=<n>, --no-step-copies,
          |  --no-recursive-inline, --no-local-clauses, --no-loans, --no-frame-reuse,
          |  --no-parallel
          |  -h, --help              Show this help message""".stripMargin
      case Some("link") =>
        """usage: fixed link <app-dir or file.fixed> [dependency-dir...] [-o <out>] [--explain-selection] [options]
          |
          |Application link step (Rule CM8.4, RP5.4).
          |  -o <out>                Output linked artifact
          |  --dev                   Build sooner, for a program that runs several times slower
          |  --explain-selection     Emit representation selection report
          |  --lock <path>           Application lock file (default: fixed.lock in app root)
          |  --profile <path>        Target profile file
          |  --objective <preset|path> Cost objective configuration (alias: --cost-fn)
          |  --format <text|json>    Output format (also --format=<text|json>)
          |  -h, --help              Show this help message""".stripMargin
      case _ =>
        """usage:
          |  fixed <file.fixed>... [options]
          |  fixed compile <package-dir or fixed.json> -o <out-dir> [options]
          |  fixed compile <file.fixed> -o <out.ll> [options]
          |  fixed compile <file.fixed> --explain-memory [--format text|json] [options]
          |  fixed compile <file.fixed> --explain-effects [--format text|json] [options]
          |  fixed compile <file.fixed> --explain-cardinality [--format text|json] [options]
          |  fixed compile <file.fixed> --explain-selection [--format text|json] [options]
          |  fixed ship <file.fixed> -o <out> [ship options] [options]
          |  fixed link <app-dir or file.fixed> [dependency-dir...] [-o <out>] [options]
          |  fixed help [compile|ship|link]
          |
          |Common options (accepted in any position before '--'):
          |  --format <text|json>    Output format (also --format=<text|json>)
          |  --prover-steps=<n>      Static prover step budget per prop
          |  --constant-steps=<n>    Steps the compiler runs per constant (default 5000000)
          |  --require-proved        Treat open or assumed props as error E106
          |  --no-prop-cache         Prove again; take no result from props.lock
          |  --warn-parameter-specificity=<off|default|all>  Control W119 warnings
          |  --no-warn-parameter-specificity                 Disable W119 warnings
          |  --no-specialise         Build only mandatory versions
          |  --budget <n>            Clone budget (also --budget=<n>)
          |  --no-ownership-clones, --no-frames, --no-fusion, --no-scalar,
          |  --max-step-inline-size=<n>, --no-step-copies, --no-recursive-inline,
          |  --no-local-clauses, --no-loans, --no-frame-reuse, --no-parallel
          |  -h, --help              Show this help message
          |
          |Ship-only options:
          |  --dev, --stats, --save-temps, --target=<triple>, --sysroot=<dir>,
          |  --clang=<path>, --cpu=<name>, --gpu-arch=<gfx...>, --hipcc=<path>
          |
          |Use '--' to pass filenames starting with '-' or matching a command name
          |(or write an explicit path such as './link').""".stripMargin

  /** Handle sbt's leading `--` (`sbt "run -- ..."`) while preserving POSIX `-- <literal-paths>`. */
  private def normalizeLeadingSeparator(args: List[String]): Either[CliError, (List[String], List[String])] =
    args match
      case Nil                  => Right((Nil, Nil))
      case "--" :: Nil          => Left(CliError("missing command or input file"))
      case "--" :: "--" :: rest => Right((Nil, rest))
      case "--" :: next :: rest =>
        val literalDash = next.startsWith("-") && !isKnownFlagToken(next)
        val existingReserved = reservedCommands.contains(next) && fileExists(next)
        if literalDash || existingReserved then Right((Nil, next :: rest))
        else Right(splitAtSeparator(next :: rest))
      case other => Right(splitAtSeparator(other))

  private def splitAtSeparator(args: List[String]): (List[String], List[String]) =
    val idx = args.indexOf("--")
    if idx < 0 then (args, Nil)
    else (args.take(idx), args.drop(idx + 1))

  private def parseActive(beforeDash: List[String], literal: List[String]): Either[CliError, Command] =
    if beforeDash.headOption.contains("help") then parseHelp(beforeDash.tail, literal)
    else if containsHelpFlag(beforeDash) then
      val topic = beforeDash.find(t => !t.startsWith("-")).filter(Set("compile", "ship", "link"))
      Right(Command.Help(topic))
    else if containsComposition(beforeDash) then
      Left(CliError("composed commands ('a + b') are not implemented yet"))
    else if firstPositional(beforeDash).contains("link") then parseLink(beforeDash, literal)
    else
      scanAll(beforeDash).flatMap { (flags, positionals) =>
        dispatch(flags, positionals, literal)
      }

  private def parseHelp(rest: List[String], literal: List[String]): Either[CliError, Command] = (rest ++ literal) match
    case Nil                                                                     => Right(Command.Help(None))
    case topic :: Nil if Set("compile", "ship", "link", "check").contains(topic) =>
      Right(Command.Help(if topic == "check" then None else Some(topic)))
    case topic :: Nil => Left(CliError(s"unknown help topic '$topic'"))
    case _            => Left(CliError("help accepts at most one command name"))

  /** Tokens of `args` that are not the value argument to `-o`, `--format`, or `--budget`. */
  private def nonValueTokens(args: List[String]): List[String] =
    @tailrec
    def loop(rem: List[String], acc: List[String]): List[String] =
      rem match
        case Nil                                           => acc.reverse
        case ("-o" | "--format" | "--budget") :: _ :: tail => loop(tail, acc)
        case h :: tail                                     => loop(tail, h :: acc)
    loop(args, Nil)

  private def containsHelpFlag(args: List[String]): Boolean =
    nonValueTokens(args).exists(t => t == "--help" || t == "-h")

  private def containsComposition(args: List[String]): Boolean =
    nonValueTokens(args).contains("+")

  private def firstPositional(args: List[String]): Option[String] =
    nonValueTokens(args).find(t => !t.startsWith("-"))

  /** Parse common options accepted by both `link` and standard commands. */
  private def parseShared(rem: List[String], flags: RawFlags): Option[Either[CliError, (RawFlags, List[String])]] =
    rem match
      case "--require-proved" :: tail                => Some(Right((flags.copy(requireProved = true), tail)))
      case "--no-prop-cache" :: tail                 => Some(Right((flags.copy(noPropCache = true), tail)))
      case "--no-warn-parameter-specificity" :: tail =>
        Some(parseSpecificity(SpecificityMode.Off, flags).map(_ -> tail))
      case h :: tail if h.startsWith("--warn-parameter-specificity=") =>
        Some(
          parseSpecificityWord(h.stripPrefix("--warn-parameter-specificity="))
            .flatMap(parseSpecificity(_, flags))
            .map(_ -> tail)
        )
      case "--format" :: Nil       => Some(Left(CliError("flag '--format' requires a value ('text' or 'json')")))
      case "--format" :: v :: tail => Some(parseFormat(v, flags).map(_ -> tail))
      case h :: tail if h.startsWith("--format=") =>
        Some(parseFormat(h.stripPrefix("--format="), flags).map(_ -> tail))
      case h :: tail if h.startsWith("--prover-steps=") =>
        val raw = h.stripPrefix("--prover-steps=")
        Some(
          parseNonNeg("--prover-steps", raw, _.toLongOption.filter(_ >= 0L))
            .map(n => flags.copy(proverSteps = Some(n)) -> tail)
        )
      case h :: tail if h.startsWith("--constant-steps=") =>
        Some(
          parseNonNegInt("--constant-steps", h.stripPrefix("--constant-steps="))
            .map(n => flags.copy(constantSteps = n) -> tail)
        )
      case _ => None

  /** Parse `fixed link ...`, extracting the common flags of [[parseShared]] and forwarding the
    * rest to the linker handler.
    */
  private def parseLink(beforeDash: List[String], literal: List[String]): Either[CliError, Command] =
    @tailrec
    def loop(
        rem: List[String],
        droppedLink: Boolean,
        flags: RawFlags,
        forwarded: List[String]
    ): Either[CliError, Command] =
      rem match
        case Nil =>
          val allForwarded = if literal.isEmpty then forwarded.reverse else forwarded.reverse ++ ("--" :: literal)
          Right(Command.Link(allForwarded, flags.common))
        case "link" :: tail if !droppedLink =>
          loop(tail, droppedLink = true, flags, forwarded)
        case h :: tail =>
          parseShared(rem, flags) match
            case Some(Left(err))                => Left(err)
            case Some(Right((nextFlags, rest))) => loop(rest, droppedLink, nextFlags, forwarded)
            case None                           => loop(tail, droppedLink, flags, h :: forwarded)
    loop(beforeDash, droppedLink = false, RawFlags(), Nil)

  private def scanAll(args: List[String]): Either[CliError, (RawFlags, List[String])] =
    def step(
        rem: List[String],
        flags: RawFlags,
        posRev: List[String]
    ): Either[CliError, (RawFlags, List[String], List[String])] =
      parseShared(rem, flags) match
        case Some(res) => res.map((next, rest) => (next, posRev, rest))
        case None      =>
          rem match
            case h :: tail if selectionFlags(h) =>
              tail match
                case v :: rest if !v.startsWith("-") =>
                  Right((flags.copy(selectionArgs = flags.selectionArgs ++ List(h, v)), posRev, rest))
                case _ => Left(CliError(s"$h requires a value"))
            case h :: tail if selectionFlags.exists(f => h.startsWith(f + "=")) =>
              Right((flags.copy(selectionArgs = flags.selectionArgs :+ h), posRev, tail))
            case "-o" :: Nil         => Left(CliError("flag '-o' requires an output path"))
            case "-o" :: out :: tail =>
              if out.isEmpty then Left(CliError("flag '-o' requires a non-empty output path"))
              else if out.startsWith("-") && isKnownFlagToken(out) then
                Left(CliError("flag '-o' requires an output path"))
              else if flags.out.isDefined then Left(CliError("flag '-o' may only be specified once"))
              else Right((flags.copy(out = Some(Path.of(out))), posRev, tail))
            case "--budget" :: Nil       => Left(CliError("flag '--budget' requires a non-negative integer"))
            case "--budget" :: v :: tail =>
              parseNonNegInt("--budget", v).map(n => (flags.copy(budget = Some(n)), posRev, tail))
            case h :: tail if h.startsWith("-") => parseSingleFlag(h, flags).map(next => (next, posRev, tail))
            case h :: tail                      => Right((flags, h :: posRev, tail))
            case Nil                            => Right((flags, posRev, Nil))

    @tailrec
    def loop(rem: List[String], acc: (RawFlags, List[String])): Either[CliError, (RawFlags, List[String])] =
      rem match
        case Nil => Right((acc._1, acc._2.reverse))
        case _   =>
          step(rem, acc._1, acc._2) match
            case Left(err)                           => Left(err)
            case Right((nextFlags, nextPos, remain)) => loop(remain, (nextFlags, nextPos))
    loop(args, (RawFlags(), Nil))

  private def parseSingleFlag(arg: String, flags: RawFlags): Either[CliError, RawFlags] =
    arg match
      case "--no-specialise"                            => Right(flags.copy(noSpecialise = true))
      case "--no-ownership-clones"                      => Right(flags.copy(noOwnership = true))
      case "--no-frames"                                => Right(flags.copy(noFrames = true))
      case "--no-fusion"                                => Right(flags.copy(noFusion = true))
      case "--fuse-imports"                             => Right(flags.copy(fuseImports = true))
      case "--no-scalar"                                => Right(flags.copy(noScalar = true))
      case "--no-step-copies"                           => Right(flags.copy(noStepCopies = true))
      case "--no-parallel"                              => Right(flags.copy(noParallel = true))
      case "--no-flat-values"                           => Right(flags.copy(noFlatValues = true))
      case "--no-recursive-inline"                      => Right(flags.copy(noRecursiveInline = true))
      case "--no-loans"                                 => Right(flags.copy(noLoans = true))
      case "--no-frame-reuse"                           => Right(flags.copy(noFrameReuse = true))
      case "--no-local-clauses"                         => Right(flags.copy(noLocalClauses = true))
      case "--explain-memory"                           => Right(flags.copy(explainMemory = true))
      case "--explain-effects"                          => Right(flags.copy(explainEffects = true))
      case "--explain-cardinality"                      => Right(flags.copy(explainCardinality = true))
      case "--explain-selection"                        => Right(flags.copy(explainSelection = true))
      case "--stats"                                    => Right(flags.edit(_.ship.stats := true))
      case "--dev"                                      => Right(flags.edit(_.ship.dev := true))
      case "--save-temps"                               => Right(flags.edit(_.ship.saveTemps := true))
      case s if s.startsWith("--max-step-inline-size=") =>
        parseNonNegInt("--max-step-inline-size", s.stripPrefix("--max-step-inline-size="))
          .map(n => flags.copy(maxStepInlineSize = Some(n)))
      case s if s.startsWith("--budget=") =>
        parseNonNegInt("--budget", s.stripPrefix("--budget=")).map(n => flags.copy(budget = Some(n)))
      case s if s.startsWith("--target=") =>
        parseNonEmpty("--target", s.stripPrefix("--target="))
          .map(v => flags.edit(_.ship.target := Some(v)))
      case s if s.startsWith("--sysroot=") =>
        parseNonEmpty("--sysroot", s.stripPrefix("--sysroot="))
          .map(v => flags.edit(_.ship.sysroot := Some(Path.of(v))))
      case s if s.startsWith("--clang=") =>
        parseNonEmpty("--clang", s.stripPrefix("--clang="))
          .map(v => flags.edit(_.ship.compiler := Some(v)))
      case s if s.startsWith("--gpu-arch=") =>
        parseNonEmpty("--gpu-arch", s.stripPrefix("--gpu-arch="))
          .map(v => flags.edit(_.ship.gpuArch := Some(v)))
      case s if s.startsWith("--hipcc=") =>
        parseNonEmpty("--hipcc", s.stripPrefix("--hipcc="))
          .map(v => flags.edit(_.ship.hipcc := Some(v)))
      case s if s.startsWith("--cpu=") =>
        parseNonEmpty("--cpu", s.stripPrefix("--cpu="))
          .map(v => flags.edit(_.ship.cpu := Some(v)))
      case s if knownEqualsFlags.contains(s) =>
        Left(CliError(s"flag '$s' requires '=VALUE'"))
      case s if s.contains('=') && knownBoolFlags.contains(s.takeWhile(_ != '=')) =>
        val name = s.takeWhile(_ != '=')
        Left(CliError(s"flag '$name' does not take a value"))
      case other =>
        Left(CliError(s"unknown flag '$other'"))

  private def dispatch(
      flags: RawFlags,
      positionals: List[String],
      literal: List[String]
  ): Either[CliError, Command] =
    positionals match
      case "compile" :: rest                         => buildCompile(flags, rest ++ literal)
      case "ship" :: rest                            => buildShip(flags, rest ++ literal)
      case cmd :: _ if plannedCommands.contains(cmd) =>
        Left(CliError(s"command '$cmd' is not implemented yet"))
      case cmd :: _ if retiredCommands.contains(cmd) =>
        Left(CliError(s"command '$cmd' is retired; use 'fixed compile', 'fixed falsify', or 'fixed test'"))
      case head :: _ if !looksLikePath(head) && !fileExists(head) =>
        Left(CliError(s"unknown command '$head'"))
      case files =>
        buildCheck(flags, files ++ literal)

  private def buildCompile(flags: RawFlags, files: List[String]): Either[CliError, Command] =
    val invalidSelection = flags.selectionArgs.nonEmpty && !flags.explainSelection
    if invalidSelection then Left(CliError("selection options on compile require --explain-selection"))
    else
      flags.hasShipOnly match
        case Some(bad) => Left(CliError(s"flag '$bad' is only valid with 'ship'"))
        case None      =>
          val actions: List[(String, CompileAction)] = List(
            flags.out.map(p => "-o" -> CompileAction.EmitIr(p)),
            Option.when(flags.explainMemory)("--explain-memory" -> CompileAction.ExplainMemory),
            Option.when(flags.explainEffects)("--explain-effects" -> CompileAction.ExplainEffects),
            Option.when(flags.explainCardinality)("--explain-cardinality" -> CompileAction.ExplainCardinality),
            Option.when(flags.explainSelection)("--explain-selection" -> CompileAction.ExplainSelection)
          ).flatten
          actions match
            case Nil =>
              Left(CliError("compile requires '-o <out>' or an '--explain-*' report flag"))
            case (_, action) :: Nil =>
              files match
                case Nil         => Left(CliError("compile requires an input file"))
                case file :: Nil => Right(Command.Compile(file, action, flags.common))
                case _           => Left(CliError("compile accepts exactly one input file"))
            case multiple =>
              val names = multiple.map(_._1).mkString(", ")
              Left(CliError(s"compile flags $names cannot be combined"))

  private def buildShip(flags: RawFlags, files: List[String]): Either[CliError, Command] =
    flags.hasCompileOnly match
      case Some(bad) => Left(CliError(s"flag '$bad' is only valid with 'compile'"))
      case None      =>
        flags.out match
          case None      => Left(CliError("ship requires '-o <out>'"))
          case Some(out) =>
            files match
              case Nil         => Left(CliError("ship requires an input file"))
              case file :: Nil =>
                Right(Command.Ship(file, out, flags.ship, flags.explainSelection, flags.common))
              case _ => Left(CliError("ship accepts exactly one input file"))

  private def buildCheck(flags: RawFlags, files: List[String]): Either[CliError, Command] =
    flags.hasShipOnly
      .orElse(flags.selectionArgs.headOption)
      .orElse(flags.hasCompileOnly)
      .orElse(Option.when(flags.explainSelection)("--explain-selection"))
      .orElse(flags.out.map(_ => "-o")) match
      case Some(bad) => Left(CliError(s"flag '$bad' is not valid in check mode"))
      case None      =>
        if files.isEmpty then Left(CliError("missing input file"))
        else Right(Command.Check(files, flags.common))

  private def parseSpecificityWord(raw: String): Either[CliError, SpecificityMode] =
    raw match
      case "off"     => Right(SpecificityMode.Off)
      case "default" => Right(SpecificityMode.Default)
      case "all"     => Right(SpecificityMode.All)
      case ""    => Left(CliError("flag '--warn-parameter-specificity' requires a value ('off', 'default' or 'all')"))
      case other =>
        Left(CliError(s"unknown mode '$other' for '--warn-parameter-specificity': expected 'off', 'default' or 'all'"))

  private def parseSpecificity(mode: SpecificityMode, flags: RawFlags): Either[CliError, RawFlags] =
    flags.parameterSpecificity match
      case Some(prev) if prev != mode =>
        Left(CliError("conflicting '--warn-parameter-specificity' flags"))
      case _ => Right(flags.copy(parameterSpecificity = Some(mode)))

  private def parseFormat(raw: String, flags: RawFlags): Either[CliError, RawFlags] =
    val parsed = raw match
      case "text" => Right(OutputFormat.Text)
      case "json" => Right(OutputFormat.Json)
      case ""     => Left(CliError("flag '--format' requires a value ('text' or 'json')"))
      case other  => Left(CliError(s"unknown format '$other': expected 'text' or 'json'"))
    parsed.flatMap { fmt =>
      flags.format match
        case Some(prev) if prev != fmt =>
          Left(CliError("conflicting '--format' flags: cannot combine 'text' and 'json'"))
        case _ => Right(flags.copy(format = Some(fmt)))
    }

  private def parseNonNegInt(name: String, raw: String): Either[CliError, Int] =
    parseNonNeg(name, raw, _.toIntOption.filter(_ >= 0))

  private def parseNonNeg[A](name: String, raw: String, conv: String => Option[A]): Either[CliError, A] =
    conv(raw).toRight(CliError(s"invalid value '$raw' for '$name': expected a non-negative integer"))

  private def parseNonEmpty(name: String, raw: String): Either[CliError, String] =
    if raw.nonEmpty then Right(raw)
    else Left(CliError(s"flag '$name=' requires a non-empty value"))

  private def isKnownFlagToken(arg: String): Boolean =
    knownBoolFlags.contains(arg) ||
      knownSpaceFlags.contains(arg) ||
      knownEqualsFlags.exists(f => arg == f || arg.startsWith(s"$f="))

  private def looksLikePath(arg: String): Boolean =
    arg.contains('/') || arg.contains('\\') || arg.endsWith(".fixed") || arg.contains('.')

  private def fileExists(arg: String): Boolean =
    try Files.exists(Path.of(arg))
    catch case _: java.nio.file.InvalidPathException => false
