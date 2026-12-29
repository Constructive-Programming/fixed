package fixed.backend

import java.nio.file.{Files, Path}

import scala.sys.process.Process

import fixed.util.{DiagCode, Diagnostic, Severity, Span}

/** The build for the AMD GPU (`fixed ship --target=amdgcn`, `spec/memory_management.md` Rule
  * MM16.4): the program's IR and the device runtime (`runtime/fixed_rt_gpu.cpp`) through
  * `clang++ -x hip`, `llvm-link`, `opt`, `llc` and `ld.lld` into a code object, and a host launcher that
  * embeds it and runs one work item, built with `hipcc`. The IR is the text every target gets, but
  * for the marks of thread storage: the device has none, and one work item is one thread.
  */
object Gpu:

  /** The tools of a GPU build: the ISA (`--gpu-arch`; the first `gfx` target `rocminfo` reports
    * when absent), the device compiler (`--clang`, else `clang++`) and the host one (`--hipcc`).
    */
  final case class Tools(arch: Option[String] = None, compiler: Option[String] = None, hipcc: Option[String] = None)

  private def fail(why: String): Diagnostic = Diagnostic(Severity.Error, DiagCode.B004, Span.NoSpan, why)

  /** Build `ir` into the executable `out`, or say why not: an `instrumented` build (counters or
    * checks, which the device runtime does not have), a runtime function the device runtime lacks,
    * no ISA, or a tool that is missing or fails.
    */
  def ship(
      ir: String,
      out: Path,
      tools: Tools,
      instrumented: Boolean = false,
      saveTemps: Boolean = false
  ): Either[Diagnostic, Path] =
    val refused = Option.when(instrumented)("the amdgcn target does not support --stats or a checked build")
    refused.orElse(unsupported(ir)).map(fail).toLeft(()).flatMap { _ =>
      tools.arch
        .orElse(detectArch)
        .toRight(fail("a GPU target needs --gpu-arch=<gfx...>: `rocminfo` reported no target"))
        .flatMap(arch => Backend.building(out, saveTemps)(build(ir, out, arch, tools, _)))
    }

  /** The names a runtime source defines for the program: the first `fx_` name followed by `(`, `=`
    * or `;` on each line at column 0 that is not `static`, `typedef` or `extern`, after `extern "C" `
    * is taken off the lines that start with it (the device runtime marks its exports so). A
    * function declaration (a line with `(` that ends in `);`) defines nothing, and a weak definition stands
    * for the program's own.
    */
  def exports(source: String): Set[String] =
    val definition = """^[A-Za-z_].*?\b(fx_\w+)\s*[(=;\[]""".r
    source.linesIterator
      .map(_.stripPrefix("extern \"C\" "))
      .filterNot(l =>
        List("static", "typedef", "extern", "__attribute__((weak))").exists(l.startsWith) ||
          l.contains("(") && l.endsWith(");")
      )
      .flatMap(definition.findFirstMatchIn(_).map(_.group(1)))
      .toSet

  /** What the device runtime defines for the program, the files it includes among it. */
  lazy val runtime: Set[String] = exports(Backend.runtimeText("fixed_rt_gpu.cpp"))

  /** Why `ir` cannot run on the device: an `f64` `sin`, `cos`, `exp` or `log`, which the backend
    * selects only through the device library, not linked (`spec/stdlib.md` Rule S4.9.i); or the
    * first runtime name it uses, in order, that the device runtime lacks. A user function (`fx_u_`)
    * and a static table (`fx_t_`) are the program's own.
    */
  def unsupported(ir: String): Option[String] =
    "@llvm\\.(sin|cos|exp|log)\\.f64\\b".r
      .findFirstMatchIn(ir)
      .map(m => s"the amdgcn target does not build `${m.group(1)}` of an `f64` (the device library is not linked)")
      .orElse(
        "@(fx_\\w+)".r
          .findAllMatchIn(ir)
          .map(_.group(1))
          .find(n => !n.startsWith("fx_u_") && !n.startsWith("fx_t_") && !runtime(n))
          .map(n => s"the amdgcn device runtime does not define `$n`")
      )

  /** The ISA of the first GPU `rocminfo` reports within 30 s, if it reports one. */
  def detectArch: Option[String] =
    try "gfx[0-9a-z]+".r.findFirstIn(Process(Seq("timeout", "30", "rocminfo")).!!)
    catch case _: Exception => None

  /** The steps of the build of `out`, by files in `dir`, for the ISA `arch`, each a command, or a file written
    * between two. The device runtime becomes device IR whose definitions are kept for the program
    * (`-fgpu-rdc`), and the program's IR takes its `target` lines. `opt` sees both as one module where
    * only the kernel is visible outside, so it inlines the runtime, turns self tail calls into loops
    * and drops what the program does not use; `llc` alone does none of that. The program functions
    * still called after that then get the runtime's stack check ([[checked]]) at their entry.
    */
  private def build(ir: String, out: Path, arch: String, tools: Tools, dir: Path): Either[Diagnostic, Path] =
    val file = (suffix: String) => dir.resolve(s"${out.getFileName}$suffix")
    val (rtll, prog, bc, opt) = (file(".rt.ll"), file(".prog.ll"), file(".bc"), file(".opt.bc"))
    val (obj, hsaco) = (file(".o"), file(".hsaco"))
    val rt = Backend.writeRuntime(dir, "fixed_rt_gpu.cpp")
    val _ = Files.writeString(file(".ll"), ir)
    val log = new StringBuilder
    val run = (cmd: Seq[String]) =>
      try Backend.runner(log)(cmd) == 0
      catch case _: java.io.IOException => { val _ = log.append(s"`${cmd.head}` not found on PATH\n"); false }
    val steps = List[() => Boolean](
      () =>
        run(
          Seq(tools.compiler.getOrElse("clang++"), "-x", "hip", s"--offload-arch=$arch", "--cuda-device-only") ++
            Seq("-fgpu-rdc", "-S", "-emit-llvm", "-nogpuinc", "-nogpulib", "-O2", "-o", rtll.toString, rt.toString)
        ),
      () => {
        val _ = Files.writeString(prog, targetLines(rtll) + checked(onStack(ir.replace(Lanes.threadLocal, "")))); true
      },
      () => run(Seq("llvm-link", rtll.toString, prog.toString, "-o", bc.toString)),
      () =>
        run(
          Seq("opt", "-passes=internalize,default<O2>,function(ee-instrument<post-inline>),always-inline") ++
            Seq(s"-internalize-public-api-list=fx_kernel,$stackCheck", s"-mcpu=$arch", "-o", opt.toString, bc.toString)
        ),
      () => run(Seq("llc", "-march=amdgcn", s"-mcpu=$arch", "-filetype=obj", "-o", obj.toString, opt.toString)),
      () => run(Seq("ld.lld", "-shared", "-o", hsaco.toString, obj.toString)),
      () => { val _ = Files.writeString(file(".host.cpp"), hostSource(Files.readAllBytes(hsaco))); true },
      () => run(Seq(tools.hipcc.getOrElse("hipcc"), "-O2", "-o", out.toString, file(".host.cpp").toString))
    )
    if steps.forall(_()) then Right(out)
    else
      Left(fail(if log.toString.contains("not found on PATH") then log.toString else s"the amdgcn build failed:\n$log"))

  /** The device runtime's stack check, under the name LLVM's `ee-instrument` pass accepts. */
  private val stackCheck = "__cyg_profile_func_enter_bare"

  /** `ir` with each function it defines marked for the stack check at its entry, and left to LLVM to inline or not. */
  private def checked(ir: String): String =
    ir.replaceAll(
      "(?m)^(define .*?)(?: alwaysinline)? \\{$",
      s"$$1 \"instrument-function-entry-inlined\"=\"$stackCheck\" {"
    )

  /** `ir` with each `alloca` in the device's address space for the stack, 5, and its address read as a plain pointer. */
  private def onStack(ir: String): String =
    ir.replaceAll(
      "(?m)^  (%[\\w.]+) = alloca (.*)$",
      "  $1.stack = alloca $2, addrspace(5)\n  $1 = addrspacecast ptr addrspace(5) $1.stack to ptr"
    )

  /** The device module's `target` lines, which the program's IR, carrying none, takes. */
  private def targetLines(rtll: Path): String =
    Files.readString(rtll).linesIterator.filter(_.startsWith("target ")).take(2).mkString("", "\n", "\n")

  /** The host launcher for a code object: it reads standard input, runs `fx_kernel` as one work
    * item with a 64 KiB stack (`STACK_BYTES` of the device runtime) and 8 KiB for the runtime below
    * it, writes the Console buffer (at most 64 MiB) to standard output, and on a stop prints
    * `fixed: <message>` to the standard error and exits with its status.
    */
  private[backend] def hostSource(bytes: Array[Byte]): String =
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
      |        for (const char *s : {"fixed: ", what, ": ", hipGetErrorString(e), "\n"}) std::fputs(s, stderr);
      |        std::exit(1);
      |    }
      |}
      |
      |template <typename T> static T *device(size_t n) {
      |    T *p;
      |    ck(hipMalloc(&p, n > 0 ? n : 1), "hipMalloc");
      |    return p;
      |}
      |
      |int main() {
      |    std::vector<char> input;
      |    char buf[65536];
      |    size_t n;
      |    while ((n = std::fread(buf, 1, sizeof buf, stdin)) > 0) input.insert(input.end(), buf, buf + n);
      |    ck(hipInit(0), "hipInit");
      |    ck(hipDeviceSetLimit(hipLimitStackSize, 65536 + 8192), "hipDeviceSetLimit");
      |    hipModule_t mod;
      |    ck(hipModuleLoadData(&mod, fx_hsaco), "hipModuleLoadData");
      |    hipFunction_t fn;
      |    ck(hipModuleGetFunction(&fn, mod, "fx_kernel"), "hipModuleGetFunction");
      |    long out_cap = 64L << 20, err_cap = 4096, in_len = (long)input.size();
      |    char *out = device<char>(out_cap), *err = device<char>(err_cap), *in = device<char>(in_len);
      |    long *out_len = device<long>(sizeof(long)), *err_code = device<long>(sizeof(long));
      |    if (in_len > 0) ck(hipMemcpy(in, input.data(), (size_t)in_len, hipMemcpyHostToDevice), "hipMemcpy");
      |    void *args[] = {&out, &out_cap, &out_len, &in, &in_len, &err, &err_cap, &err_code};
      |    ck(hipModuleLaunchKernel(fn, 1, 1, 1, 1, 1, 1, 0, 0, args, nullptr), "hipModuleLaunchKernel");
      |    ck(hipDeviceSynchronize(), "hipDeviceSynchronize");
      |    long produced = 0, code = 0;
      |    ck(hipMemcpy(&produced, out_len, sizeof produced, hipMemcpyDeviceToHost), "hipMemcpy");
      |    ck(hipMemcpy(&code, err_code, sizeof code, hipMemcpyDeviceToHost), "hipMemcpy");
      |    std::vector<char> text((size_t)produced + 1);
      |    if (produced > 0) ck(hipMemcpy(text.data(), out, (size_t)produced, hipMemcpyDeviceToHost), "hipMemcpy");
      |    std::fwrite(text.data(), 1, (size_t)produced, stdout);
      |    std::fflush(stdout);
      |    if (code == 0) return 0;
      |    std::vector<char> msg((size_t)err_cap);
      |    ck(hipMemcpy(msg.data(), err, (size_t)err_cap, hipMemcpyDeviceToHost), "hipMemcpy");
      |    msg[(size_t)err_cap - 1] = 0;
      |    for (const char *s : {"fixed: ", (const char *)msg.data(), "\n"}) std::fputs(s, stderr);
      |    return (int)code;
      |}
      |""".stripMargin
