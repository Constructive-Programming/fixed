package fixed

import java.nio.file.{Files, Path}

import fixed.ast.Trees
import fixed.backend.{Backend, MemoryReport, Mode, Steps}
import fixed.prover.{PropStatus, PropsLock}
import fixed.typer.EffectTables
import fixed.util.{Diagnostic, Reporter, SourceFile}

/** Command-line entry point.
  *
  *   - `fixed <file.fixed>...` checks each file, prints its diagnostics and a one-line summary.
  *   - `fixed compile <file.fixed> -o <out.ll>` writes LLVM IR.
  *   - `fixed ship <file.fixed> -o <exe>` builds an executable with `clang`; `--stats`, in
  *     any position, builds the runtime's counters into it (`FIXED_RT_STATS=1` prints them) and
  *     keeps every function external, so that `perf` and `objdump` see each one.
  *     `--target=<triple>` cross-compiles (`wasm32-wasip1` builds a WASI module; `amdgcn` builds a
  *     GPU executable, with `--gpu-arch=<gfx...>` and `--hipcc=<path>`), with
  *     `--sysroot=<dir>` and `--clang=<path>` overriding what `WASI_SDK_PATH` (or `WASI_SYSROOT`) gives.
  *   - `fixed compile <file.fixed> --explain-memory [--format json]` prints the memory report
  *     (`spec/memory_management.md` §19).
  *   - `fixed compile <file.fixed> --explain-effects` prints the effect summary table of each function
  *     (`spec/effects.md` Rule E3.6.e.4).
  *   - `--no-specialise`, in any position, builds only mandatory versions
  *     (`spec/compilation_model.md` Rule CM5.7); `--budget <n>`, in any position, sets the clone
  *     budget of Rule CM5.3 instead of the reference value, for measurement;
  *     `--no-ownership-clones`, in any position, keeps the clones of the type axis and builds
  *     none of the ownership axis but those a `fip` body needs, for measurement; `--no-frames`,
  *     in any position, keeps every cell on the heap, for measurement; `--no-fusion`, in any
  *     position, builds the structure between an `unfold` and its `fold`, for measurement; `--no-scalar`,
  *     in any position, builds every cell that is only read ([[backend.ScalarReplace]]), for measurement;
  *     `--max-step-inline-size=N` copies a loop for a known step only where its function has at
  *     most N Core lets (`Steps.defaultSize` by default), and `--no-step-copies` copies none.
  *   - `--prover-steps=N`, in any position, sets the static prover's budget per prop and per range goal
  *     (`spec/properties.md` Rule P7.1.a); without it the budget `props.lock` records for the file is used, else the
  *     default. A check, `compile -o` and `ship` report how many props were proved, assumed, open and failed; a
  *     malformed value stays among the arguments, as `--budget`'s does. A compile that reaches the prover writes the
  *     statuses, the range goals and the budget to `props.lock` beside the source (Rule P7.1.b).
  *   - `--require-proved`, in any position, makes an assumed or open prop an error (`E106`,
  *     `spec/properties.md` Rule P7.6).
  *
  * Diagnostics go to the standard error, requested output to the standard output (`spec/reports.md` Rule RP5.5).
  *
  * Exit codes (`spec/reports.md` Rule RP5.5): 0 for no error, 2 for a usage error (also an input
  * file that cannot be read), 18 for an output that cannot be written, else [[exitCode]].
  */
object Main:
  def main(args: Array[String]): Unit = sys.exit(run(args))

  /** The command `args` asks for, its output printed; its exit code. */
  private[fixed] def run(args: Array[String]): Int =
    val (steps, afterSteps) = proverSteps(args.toList.filterNot(_ == "--"))
    val (requireProved, others) = flag(afterSteps, "--require-proved")
    val (built, flagged) = modeOf(others)
    val (stats, rest) = flag(flagged, "--stats")
    val mode = built.copy(internal = !stats)
    def load(src: SourceFile) =
      val unit = CompilationUnit(src, proverSteps = PropsLock.budget(src, steps), requireProved = requireProved)
      PropsLock.record(Compiler.compile(unit))
    def compiled(file: String) = load(read(file))
    rest match
      case "compile" :: file :: "-o" :: out :: Nil => backend(compiled(file), mode)(write(Path.of(out), _))
      case "compile" :: file :: "--explain-memory" :: format if format == Nil || format == List("--format", "json") =>
        explain(compiled(file), json = format.nonEmpty, mode)
      case "compile" :: file :: "--explain-effects" :: Nil => explainEffects(compiled(file))
      case "ship" :: tail                                  =>
        val (target, sysroot, compiler, gpuArch, hipcc, shipArgs) = shipOptions(tail)
        if List(target, sysroot.map(_.toString), compiler, gpuArch, hipcc).exists(_.contains("")) then usage()
        else
          shipArgs match
            case file :: "-o" :: out :: Nil =>
              backend(compiled(file), mode)(ir =>
                Backend
                  .ship(
                    ir,
                    Path.of(out),
                    stats = stats,
                    target = target,
                    sysroot = sysroot,
                    compiler = compiler,
                    gpuArch = gpuArch,
                    hipcc = hipcc
                  )
                  .fold(d => { print(file, d); exitCode(List(d)) }, _ => 0)
              )
            case _ => usage()
      case Nil | "compile" :: _ =>
        usage()
      case paths =>
        val units = paths.map(read).map(load)
        units.foreach { u =>
          diagnostics(u)
          println(summaryLine(u))
        }
        exitCode(units.flatMap(_.diagnostics))

  /** The exit code of a run that reported `diagnostics` (Rule RP5.5): the smallest class among its
    * errors, or 0 when it has none.
    */
  private[fixed] def exitCode(diagnostics: Seq[Diagnostic]): Int =
    diagnostics.filter(_.isError).map(_.code.errorClass).minOption.getOrElse(0)

  /** The build mode `args` ask for, and the other arguments. */
  private[fixed] def modeOf(args: List[String]): (Mode, List[String]) =
    val (flags, passed) =
      args.partition(a =>
        Set(
          "--no-specialise",
          "--no-ownership-clones",
          "--no-frames",
          "--no-fusion",
          "--no-scalar",
          "--no-step-copies"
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
        steps = steps
      ),
      rest
    )

  /** Whether `args` hold `name`, and the other arguments. */
  private def flag(args: List[String], name: String): (Boolean, List[String]) =
    (args.contains(name), args.filterNot(_ == name))

  /** The static prover's budget `args` ask for (`--prover-steps=N`), and the other arguments. */
  private[fixed] def proverSteps(args: List[String]): (Option[Long], List[String]) =
    val flag = "--prover-steps="
    val asked = args.find(a => a.startsWith(flag) && a.stripPrefix(flag).toLongOption.exists(_ >= 0))
    (asked.map(_.stripPrefix(flag).toLong), args.filterNot(asked.contains))

  /** The `ship` target `args` ask for (`--target=<triple>`), its sysroot (`--sysroot=<dir>`) and
    * clang (`--clang=<path>`), the GPU ISA (`--gpu-arch=<gfx...>`) and host compiler
    * (`--hipcc=<path>`), and the other arguments.
    */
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

  /** The usage message; a usage error is exit code 2. */
  private def usage(): Int =
    Console.err.println(
      "usage: fixed <file.fixed>... | fixed compile|ship <file.fixed> -o <out>" +
        " (ship: --stats builds in the counters; --target=<triple>, --sysroot=<dir> and --clang=<path>" +
        " cross-compile, a wasm target using WASI_SDK_PATH or WASI_SYSROOT;" +
        " --target=amdgcn builds a GPU executable with --gpu-arch=<gfx...> and --hipcc=<path>)" +
        " | fixed compile <file.fixed> --explain-memory [--format json] | fixed compile <file.fixed> --explain-effects;" +
        " --no-specialise, --budget <n>, --no-ownership-clones, --no-frames, --no-fusion, --no-scalar," +
        " --max-step-inline-size=<n>, --no-step-copies, --prover-steps=<n> or --require-proved anywhere"
    )
    2

  /** Lower the checked `unit` to LLVM IR and hand the IR to `use`, then print the props line; on an error, its
    * [[exitCode]]. An output that `use` cannot write is 18.
    */
  private def backend(unit: CompilationUnit, mode: Mode)(use: String => Int): Int =
    if unit.hasErrors then
      report(unit)
      exitCode(unit.diagnostics)
    else
      Backend.build(unit, mode) match
        case Left(ds) =>
          report(unit.report(ds))
          exitCode(ds)
        case Right((warnings, ir)) =>
          diagnostics(unit.report(warnings))
          val code =
            try use(ir)
            catch
              case e: java.io.IOException =>
                Console.err.println(s"cannot write the output: ${e.getMessage}")
                18
          if code == 0 then println(props(unit))
          code

  /** Print the memory report of the checked `unit`, after its warnings; on an error, its [[exitCode]]. */
  private def explain(unit: CompilationUnit, json: Boolean, mode: Mode): Int =
    Option.when(!unit.hasErrors)(Backend.analyse(
      unit,
      mode.budget,
      mode.ownership,
      mode.fusion,
      mode.scalar,
      mode.steps
    )) match
      case Some(Right(a)) =>
        diagnostics(unit)
        println(if json then MemoryReport.json(unit, a, mode.frames) else MemoryReport.text(unit, a, mode.frames))
        0
      case Some(Left(ds)) =>
        report(unit.report(ds))
        exitCode(ds)
      case None =>
        report(unit)
        exitCode(unit.diagnostics)

  /** The effect summary tables of `unit`'s functions (`spec/effects.md` Rule E3.6.e.4), after its diagnostics. */
  private def explainEffects(unit: CompilationUnit): Int =
    report(unit)
    unit.typing.foreach(s => println(EffectTables.report(s, unit.source)))
    exitCode(unit.diagnostics)

  /** The source at `path`; one that cannot be read is a usage error, before any phase runs. */
  private def read(path: String): SourceFile =
    try SourceFile.fromPath(path)
    catch
      case e: java.io.IOException =>
        Console.err.println(s"cannot read $path: ${e.getMessage}")
        sys.exit(2)

  private def write(out: Path, ir: String): Int =
    val _ = Files.writeString(out, ir)
    0

  private def print(file: String, d: Diagnostic): Unit =
    Console.err.println(new Reporter(SourceFile.fromString(file, "")).format(d))

  /** Print the diagnostics of `unit` on the standard error; a build that succeeds prints its warnings with this too. */
  private def diagnostics(unit: CompilationUnit): Unit =
    val reporter = new Reporter(unit.source)
    unit.diagnostics.foreach(reporter.add)
    if unit.diagnostics.nonEmpty then Console.err.println(reporter.formatAll)

  /** The diagnostics and the summary line of a `unit` whose command asked for other output. */
  private def report(unit: CompilationUnit): Unit =
    diagnostics(unit)
    Console.err.println(summaryLine(unit))

  private def summaryLine(unit: CompilationUnit): String =
    val counted = if unit.hasErrors && unit.props.isEmpty then "" else s"; ${props(unit)}"
    s"${unit.source.path}: ${summary(unit)}$counted"

  /** The static prover's verdict line (`spec/properties.md` Rule P7.7.b): the count of each status, in a fixed order. */
  private[fixed] def props(unit: CompilationUnit): String =
    val counts = PropStatus.values.toList.map(st => s"${unit.props.count(_.status == st)} ${st.word}")
    s"props: ${counts.mkString(", ")}"

  private def summary(unit: CompilationUnit): String =
    unit.tree match
      case Some(Trees.CompilationUnit(items, _)) => s"parsed ${items.size} top-level items"
      case Some(other)                           => s"parsed ${other.getClass.getSimpleName}"
      case None                                  => "not parsed"
