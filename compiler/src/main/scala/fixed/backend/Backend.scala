package fixed.backend

import java.nio.file.{Files, Path}

import scala.sys.process.{Process, ProcessLogger}

import fixed.CompilationUnit
import fixed.core.render
import fixed.util.{Deep, DiagCode, Diagnostic, Severity, Span}

/** Versioned Core and what M10 inferred about it; `fips` are the `fip fn` instances, `candidates`
  * the clone candidates of each function, on both axes, `typeClones` each clone of the type
  * axis with the function it is a clone of and its key, and `immediates` each data type lowered
  * with its layout if it is an immediate, and why (`Immediates`). `arithmetic` holds the ids of
  * `Overflow` and `DivideByZero` where a `handle` names one, so that a failed check aborts to it
  * ([[Arith]]) instead of ending the program. `described` names a variable in a diagnostic, as the
  * program wrote it ([[Lower.described]]).
  */
final case class Analysed(
    fns: List[Fn],
    candidates: Map[String, List[Candidate]],
    demands: DemandTable,
    memory: MemoryTable,
    fips: Map[String, fixed.ast.Trees.Fip],
    spans: String => Span,
    typeClones: Map[String, (String, String)] = Map.empty,
    immediates: List[(String, String, String)] = Nil,
    arithmetic: Option[(Long, Long)] = None,
    unfused: Map[String, List[(String, String)]] = Map.empty,
    described: String => Option[String] = _ => None
)

/** A build mode (`spec/compilation_model.md` Rule CM5.7), by the clone budget `B` it gives each
  * function (Rule CM5.3). Every mode builds baseline versions (Rule CM3.1) and the mandatory
  * versions: `fip` bodies with their shared entries, and the clones a `fip` body needs. The
  * default mode adds clones chosen by score within the reference budget; `--no-specialise` has
  * budget 0, so it adds none; `--budget <n>` sets the budget for measurement;
  * `--no-ownership-clones` keeps the clones of the type axis and chooses none of the ownership
  * axis, so that the two can be compared; `--no-frames` keeps every cell on the heap ([[Frames]]);
  * `--no-fusion` builds the structure between an `unfold` and its `fold` ([[Fusion]]), against the
  * rule, to measure what fusion removes; with `scalar` off (`--no-scalar`, for measurement, and tests of the passes it would bypass)
  * every cell that is only read is still built ([[ScalarReplace]]). With `internal` off (the
  * `--stats` build) every function keeps external linkage ([[EmitLLVM.linkage]]), so that `perf`
  * and `objdump` see each one.
  */
final case class Mode(
    budget: Int,
    steps: Option[Int] = Some(Steps.defaultSize),
    ownership: Boolean = true,
    frames: Boolean = true,
    fusion: Boolean = true,
    internal: Boolean = true,
    scalar: Boolean = true
)

object Mode:
  val Default: Mode = Mode(Versions.budget)
  val NoSpecialise: Mode = Mode(0)

/** The backend slice's entry points (`docs/plans/phase-4.0-backend-slice.md`): a checked unit to
  * LLVM IR, and LLVM IR plus the C runtime to an executable through `clang` — native, or
  * cross-compiled, WebAssembly included.
  */
object Backend:

  /** LLVM IR for `unit`, which must have passed the typer without errors. */
  def compile(unit: CompilationUnit, mode: Mode = Mode.Default): Either[List[Diagnostic], String] =
    Deep.run {
      val analysed = analyse(unit, mode.budget, mode.ownership, mode.fusion, mode.scalar, mode.steps)
      analysed.flatMap(emit(_, mode.frames, mode.internal))
    }

  /** LLVM IR for analysed Core: the `fip` check, erasure and borrowing, frame placement unless
    * `frames` is off, abort tests, reference counting, no hole marker in a function proved unable
    * to abort ([[Aborts.total]]); the functions but the entry `internal` unless `internal` is off.
    */
  def emit(a: Analysed, frames: Boolean = true, internal: Boolean = true): Either[List[Diagnostic], String] =
    Deep.run {
      FipCheck(a) match
        case Nil =>
          val (fns, borrowed) = Consume(a)
          val placed = if frames then Frames(fns, a.memory) else Frames.none(fns)
          val lent = (f: String) => borrowed.getOrElse(placed.clones.getOrElse(f, f), Set.empty)
          val counted =
            Aborts(placed.fns, a.arithmetic.isDefined).map(f => Rc(f, lent, placed.frame.getOrElse(f.name, Set.empty)))
          val unmarked = Aborts.total(placed.fns, a.arithmetic.isDefined)
          Right(EmitLLVM(placed.bumped, placed.scoped, placed.bare, internal, a.arithmetic, unmarked).program(counted))
        case problems => Left(problems)
    }

  /** Versioned Core with its demands and memory facts (3.4.M2–M4): baseline versions, clones of the
    * type axis ([[Specialise]]), copies of loops for the closures they call ([[Steps]]), then shared
    * versions and clones of the ownership axis
    * ([[Versions]]), within one clone budget `budget` per function (`spec/compilation_model.md`
    * Rule CM5.3). A clone of the type axis that no call reaches once the ownership axis is chosen is
    * reported as `unused`; one reached through its copies for known closures ([[Steps]]) is used.
    */
  def analyse(
      unit: CompilationUnit,
      budget: Int = Versions.budget,
      ownership: Boolean = true,
      fusion: Boolean = true,
      scalar: Boolean = true,
      steps: Option[Int] = Some(Steps.defaultSize)
  ): Either[List[Diagnostic], Analysed] = Deep.run {
    Specialise(unit, budget, fusion, scalar).map { s =>
      val (lower, fns) = (s.lower, Steps(s.fns, s.lower.fips.contains, steps))
      val render = (t: fixed.core.Type) => unit.symbols.render(t)
      val (demands, table, byKey) = Demands.analyse(lower, fns, render)
      val copy = (k: String, parts: Set[Need.Part]) => byKey.get(k).flatMap(lower.copy(_, parts))
      val typeClones = lower.typeClones.toMap
      val known = (k: String) => byKey.get(k).exists(lower.known)
      val versions =
        Versions(demands, table, fns, copy, lower.fips.contains, budget, typeClones, s.spent, known, ownership)
      val all = versions.run() ++ lower.functions.filter(_.name.contains(".copy["))
      val present = all.map(f => Steps.origin(f.name)).toSet
      val cloneNamed = typeClones.map((c, k) => k -> c)
      val typeAxis = s.candidates.map((f, cs) =>
        f -> cs.map(c =>
          if c.reason.isEmpty && !cloneNamed.get((f, c.key)).exists(present) then c.copy(reason = "unused") else c
        )
      )
      val candidates = Core.merge(typeAxis, versions.candidates, Nil)(_ ++ _).view.mapValues(_.sortBy(_.key)).toMap
      val spans = (v: String) => lower.spans.getOrElse(v, Span.NoSpan)
      val memory = Memory(all, table, spans).run()
      val id = (name: String) => unit.symbols.prelude(name).toInt.toLong
      val arithmetic = Option.when(lower.arithHandled.nonEmpty)((id("Overflow"), id("DivideByZero")))
      Analysed(
        all,
        candidates,
        table,
        memory,
        lower.fips.toMap,
        spans,
        typeClones,
        lower.immediates,
        arithmetic,
        lower.unfused.toMap,
        lower.described(all)
      )
    }
  }

  /** Hand-built Core with no source types (tests): its versions, demands and memory facts. */
  def analyseCore(fns: List[Fn], fips: Map[String, fixed.ast.Trees.Fip] = Map.empty): Analysed = Deep.run {
    val demands = Demands(fns, _ => None, (_, _) => None, (_, _) => None)
    val table = demands.run()
    val versions = Versions(demands, table, fns, (_, _) => None, fips.contains, Versions.budget)
    val all = versions.run()
    Analysed(all, versions.candidates, table, Memory(all, table, _ => Span.NoSpan).run(), fips, _ => Span.NoSpan)
  }

  /** Write `ir` next to `out`, then link it with the runtime into the executable `out`. The runtime
    * is compiled to LLVM bitcode and linked into the program's module before it is optimised
    * (`-mlink-bitcode-file`), so that `clang -O2` inlines its fast paths (`dup`, `drop`, reuse,
    * allocation) into the program; only `clang` is needed. With
    * `checks`, the runtime verifies every unconditional reuse and poisons every frame cell its
    * scope releases and every heap cell it frees (test builds). With `stats`, it keeps the counters `FIXED_RT_STATS` prints
    * (test builds, `fixed ship --stats`); without, it reports only time and memory.
    *
    * `target` cross-compiles: the triple goes to both `clang` runs, and a WebAssembly target uses
    * the wasi-sdk clang and sysroot unless `compiler` and `sysroot` say otherwise. The IR carries
    * no triple, so the same text serves every target. `amdgcn` builds a GPU code object and a host
    * launcher instead ([[gpuShip]]).
    */
  def ship(
      ir: String,
      out: Path,
      checks: Boolean = false,
      stats: Boolean = false,
      target: Option[String] = None,
      sysroot: Option[Path] = None,
      compiler: Option[String] = None,
      gpuArch: Option[String] = None,
      hipcc: Option[String] = None
  ): Either[Diagnostic, Path] =
    if target.exists(_.startsWith("amdgcn")) then gpuShip(ir, out, gpuArch, compiler, hipcc, checks, stats)
    else
      sysrootFor(target, sysroot).left
        .map(why => Diagnostic(Severity.Error, DiagCode.B004, Span.NoSpan, why))
        .flatMap { root =>
          val dir = outputDir(out)
          val ll = dir.resolve(s"${out.getFileName}.ll")
          val rt = dir.resolve("fixed_rt.c")
          val _ = Files.writeString(ll, ir)
          val _ = Files.write(rt, runtimeSource)
          val bc = dir.resolve(s"${out.getFileName}.rt.bc")
          val log = new StringBuilder
          val cc = compilerFor(target, compiler)
          val platform = target.toList.map(t => s"--target=$t") ++ root.toList.map(r => s"--sysroot=$r")
          val runtime = Seq(cc, "-O2", "-std=c11", "-c", "-emit-llvm") ++ platform ++
            (if checks then Seq("-DFX_CHECK_EXCL", "-DFX_CHECK_FRAME", "-DFX_CHECK_FREE") else Nil) ++
            (if stats then Seq("-DFX_STATS") else Nil) ++ Seq("-o", bc.toString, rt.toString)
          val program = Seq(cc, "-O2", "-Wno-override-module") ++ platform ++
            Seq("-o", out.toString, ll.toString) ++ Seq("-Xclang", "-mlink-bitcode-file", "-Xclang", bc.toString, "-lm")
          val run = runner(log)
          val code =
            try
              val compiled = run(runtime)
              if compiled != 0 then compiled else run(program)
            catch case _: java.io.IOException => -1
          if code == 0 then Right(out)
          else
            val why = if code == -1 then s"`$cc` not found on PATH" else s"`$cc` failed:\n$log"
            Left(Diagnostic(Severity.Error, DiagCode.B004, Span.NoSpan, why))
        }

  /** A build for the AMD GPU (`--target=amdgcn`): the program's IR and the device runtime
    * (`runtime/fixed_rt_gpu.cpp`) through `clang++ -x hip`, `llvm-link`, `llc` and `ld.lld` into a
    * code object, and a host launcher that embeds it and runs one work item with `hipcc`
    * (`spec/memory_management.md` §16.4). `--gpu-arch` names the ISA (`gfx1151`); without it the
    * first `gfx` target `rocminfo` reports is used. `checks` and `stats` have no device runtime
    * here, so they are refused.
    */
  private def gpuShip(
      ir: String,
      out: Path,
      arch: Option[String],
      compiler: Option[String],
      hipcc: Option[String],
      checks: Boolean,
      stats: Boolean
  ): Either[Diagnostic, Path] =
    val fail = (why: String) => Diagnostic(Severity.Error, DiagCode.B004, Span.NoSpan, why)
    if checks || stats then Left(fail("the amdgcn target does not support --stats or a checked build"))
    else
      unsupportedOnGpu(ir) match
        case Some(why) => Left(fail(why))
        case None      =>
          arch.orElse(detectGpuArch) match
            case None           => Left(fail("a GPU target needs --gpu-arch=<gfx...>: `rocminfo` reported no target"))
            case Some(archName) =>
              val dir = outputDir(out)
              val stem = out.getFileName.toString
              val ll = dir.resolve(s"$stem.ll")
              val rt = dir.resolve("fixed_rt_gpu.cpp")
              val rtll = dir.resolve(s"$stem.rt.ll")
              val prog = dir.resolve(s"$stem.prog.ll")
              val bc = dir.resolve(s"$stem.bc")
              val obj = dir.resolve(s"$stem.o")
              val hsaco = dir.resolve(s"$stem.hsaco")
              val host = dir.resolve(s"$stem.host.cpp")
              val _ = Files.writeString(ll, ir)
              val _ = Files.write(rt, gpuRuntimeSource)
              val log = new StringBuilder
              val run = runner(log)
              def attempt(cmd: Seq[String]): Boolean =
                try run(cmd) == 0
                catch
                  case _: java.io.IOException =>
                    val _ = log.append(s"`${cmd.head}` not found on PATH\n")
                    false
              val clangxx = compiler.getOrElse("clang++")
              val hostcc = hipcc.getOrElse("hipcc")
              val device = Seq(
                clangxx,
                "-x",
                "hip",
                s"--offload-arch=$archName",
                "--cuda-device-only",
                "-fgpu-rdc",
                "-S",
                "-emit-llvm",
                "-nogpuinc",
                "-nogpulib",
                "-O2",
                "-o",
                rtll.toString,
                rt.toString
              )
              val ok = attempt(device) && {
                val targets = Files
                  .readString(rtll)
                  .linesIterator
                  .filter(_.startsWith("target "))
                  .take(2)
                  .mkString("", "\n", "\n")
                val _ = Files.writeString(prog, targets + ir)
                attempt(Seq("llvm-link", rtll.toString, prog.toString, "-o", bc.toString))
              } && attempt(Seq(
                "llc",
                "-march=amdgcn",
                s"-mcpu=$archName",
                "-filetype=obj",
                "-o",
                obj.toString,
                bc.toString
              ))
                && attempt(Seq("ld.lld", "-shared", "-o", hsaco.toString, obj.toString))
                && {
                  val bytes = Files.readAllBytes(hsaco)
                  val _ = Files.writeString(host, gpuHostSource(bytes))
                  attempt(Seq(hostcc, "-O2", "-o", out.toString, host.toString))
                }
              if ok then
                List(rtll, prog, bc, obj).foreach(p => { val _ = Files.deleteIfExists(p) })
                Right(out)
              else
                val why =
                  if log.toString.contains("not found on PATH") then log.toString
                  else s"the amdgcn build failed:\n$log"
                Left(fail(why))

  /** The runtime functions the device runtime implements (`runtime/fixed_rt_gpu.cpp`). */
  private val gpuRuntime = Set(
    "fx_alloc",
    "fx_alloc_at",
    "fx_dup",
    "fx_drop",
    "fx_reuse",
    "fx_reuse_excl",
    "fx_frame_alloc",
    "fx_frame_alloc_bare",
    "fx_frame_reset",
    "fx_frame_top",
    "fx_abort",
    "fx_aborting",
    "fx_abort_catch",
    "fx_abort_payload",
    "fx_str_concat",
    "fx_str_eq",
    "fx_str_cmp",
    "fx_print_line",
    "fx_read_line",
    "fx_parse_u64",
    "fx_parse_ok",
    "fx_show_i64",
    "fx_show_u64",
    "fx_show_bool",
    "fx_show_char",
    "fx_panic_div"
  )

  /** The value witness records the device runtime defines. */
  private val witnesses = Set("fx_w_imm1", "fx_w_imm2", "fx_w_imm4", "fx_w_imm8", "fx_w_ref")

  /** The first runtime function `ir` names that the device runtime lacks, with why, if any. */
  private def unsupportedOnGpu(ir: String): Option[String] =
    val names = "@(fx_[A-Za-z0-9_]+)".r.findAllMatchIn(ir).map(_.group(1)).toSet
    names
      .find(n => !n.startsWith("fx_u_") && !n.startsWith("fx_t_") && !witnesses(n) && !gpuRuntime(n))
      .map {
        case "fx_show_f64" =>
          "the amdgcn target does not support `show` on f64: the device runtime has no shortest-decimal formatter"
        case "fx_table" => "the amdgcn target does not support a capability table built at run time"
        case n          => s"the amdgcn target does not support `$n`"
      }

  /** The ISA of the first GPU `rocminfo` reports, if it reports one. */
  private def detectGpuArch: Option[String] =
    try "gfx[0-9a-z]+".r.findFirstIn(Process(Seq("rocminfo")).!!)
    catch case _: Exception => None

  /** The host launcher for a code object: it reads standard input, runs `fx_kernel` as one work
    * item, writes the Console buffer, and reports the program's error and status.
    */
  private def gpuHostSource(bytes: Array[Byte]): String =
    val hex = bytes.grouped(16).map(_.map(b => f"0x${b & 0xff}%02x").mkString(", ")).mkString(",\n  ")
    """#include <hip/hip_runtime.h>
      |#include <cstdio>
      |#include <cstdlib>
      |#include <vector>
      |
      |static const unsigned char fx_hsaco[] = {
      |  """.stripMargin + hex + """
      |};
      |
      |static void ck(hipError_t e, const char *what) {
      |    if (e != hipSuccess) {
      |        std::fprintf(stderr, "fixed: %s: %s\n", what, hipGetErrorString(e));
      |        std::exit(1);
      |    }
      |}
      |
      |int main() {
      |    std::vector<char> input;
      |    char buf[65536];
      |    size_t n;
      |    while ((n = std::fread(buf, 1, sizeof buf, stdin)) > 0) input.insert(input.end(), buf, buf + n);
      |    ck(hipInit(0), "hipInit");
      |    hipModule_t mod;
      |    ck(hipModuleLoadData(&mod, fx_hsaco), "hipModuleLoadData");
      |    hipFunction_t fn;
      |    ck(hipModuleGetFunction(&fn, mod, "fx_kernel"), "hipModuleGetFunction");
      |    long *result, *out_len, *err_code;
      |    char *out, *err, *in;
      |    long out_cap = 1 << 20, err_cap = 256;
      |    long in_len = (long)input.size();
      |    ck(hipMalloc(&result, sizeof(long)), "hipMalloc");
      |    ck(hipMalloc(&out, out_cap), "hipMalloc");
      |    ck(hipMalloc(&out_len, sizeof(long)), "hipMalloc");
      |    ck(hipMalloc(&in, in_len > 0 ? (size_t)in_len : 1), "hipMalloc");
      |    ck(hipMalloc(&err, err_cap), "hipMalloc");
      |    ck(hipMalloc(&err_code, sizeof(long)), "hipMalloc");
      |    if (in_len > 0) ck(hipMemcpy(in, input.data(), (size_t)in_len, hipMemcpyHostToDevice), "hipMemcpy");
      |    void *args[] = {&result, &out, &out_cap, &out_len, &in, &in_len, &err, &err_cap, &err_code};
      |    ck(hipModuleLaunchKernel(fn, 1, 1, 1, 1, 1, 1, 0, 0, args, nullptr), "hipModuleLaunchKernel");
      |    ck(hipDeviceSynchronize(), "hipDeviceSynchronize");
      |    long produced = 0, code = 0;
      |    ck(hipMemcpy(&produced, out_len, sizeof produced, hipMemcpyDeviceToHost), "hipMemcpy");
      |    ck(hipMemcpy(&code, err_code, sizeof code, hipMemcpyDeviceToHost), "hipMemcpy");
      |    if (produced > out_cap) produced = out_cap;
      |    std::vector<char> text((size_t)produced);
      |    if (produced > 0) ck(hipMemcpy(text.data(), out, (size_t)produced, hipMemcpyDeviceToHost), "hipMemcpy");
      |    if (produced > 0) std::fwrite(text.data(), 1, (size_t)produced, stdout);
      |    if (code != 0) {
      |        char msg[256] = {0};
      |        ck(hipMemcpy(msg, err, sizeof msg, hipMemcpyDeviceToHost), "hipMemcpy");
      |        std::fprintf(stderr, "fixed: %s\n", msg);
      |        return (int)code;
      |    }
      |    return 0;
      |}
      |""".stripMargin

  /** The directory a build writes beside `out`, created. */
  private def outputDir(out: Path): Path =
    val dir = Option(out.toAbsolutePath.getParent).getOrElse(Path.of("."))
    val _ = Files.createDirectories(dir)
    dir

  /** A command runner that appends its output and error stream to `log`. */
  private def runner(log: StringBuilder): Seq[String] => Int =
    (cmd: Seq[String]) => Process(cmd).!(ProcessLogger(l => { val _ = log.append(l).append('\n') }))

  /** The `clang` a build for `target` uses: `explicit`, else the wasi-sdk clang when the target is
    * WebAssembly and `WASI_SDK_PATH` is set, else `clang` on `PATH`. A host clang usually lacks the
    * wasm32 builtins, so a wasm build normally needs wasi-sdk's.
    */
  def compilerFor(target: Option[String], explicit: Option[String]): String =
    explicit.getOrElse {
      if target.exists(_.startsWith("wasm")) then
        sys.env.get("WASI_SDK_PATH").map(p => Path.of(p, "bin", "clang").toString).getOrElse("clang")
      else "clang"
    }

  /** The sysroot a build for `target` needs: `explicit`, else `WASI_SDK_PATH/share/wasi-sysroot` or
    * `WASI_SYSROOT` for a WebAssembly target, else none.
    */
  def sysrootFor(target: Option[String], explicit: Option[Path]): Either[String, Option[Path]] =
    explicit match
      case Some(dir)                                   => Right(Some(dir))
      case None if target.exists(_.startsWith("wasm")) =>
        sys.env
          .get("WASI_SDK_PATH")
          .map(p => Path.of(p, "share", "wasi-sysroot"))
          .orElse(sys.env.get("WASI_SYSROOT").map(Path.of(_)))
          .toRight("a wasm target needs a WASI sysroot: pass --sysroot=<dir>, or set WASI_SDK_PATH or WASI_SYSROOT")
          .map(Some(_))
      case None => Right(None)

  private def runtimeSource: Array[Byte] =
    val in = getClass.getResourceAsStream("/runtime/fixed_rt.c")
    try in.readAllBytes()
    finally in.close()

  private def gpuRuntimeSource: Array[Byte] =
    val in = getClass.getResourceAsStream("/runtime/fixed_rt_gpu.cpp")
    try in.readAllBytes()
    finally in.close()
