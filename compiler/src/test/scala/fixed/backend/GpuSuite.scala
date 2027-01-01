package fixed.backend

import java.nio.file.{Files, Path}

import scala.sys.process.{Process, ProcessLogger}

import fixed.driver.{CompilationUnit, Compiler}
import fixed.matrix.MatrixTests
import fixed.source.SourceFile

/** `fixed ship --target=amdgcn`: the emitted IR and the device runtime through `clang++ -x hip`,
  * `llvm-link`, `opt`, `llc`, `ld.lld` and `hipcc`, run by the HIP runtime on the machine's GPU, one test
  * at a time, and only when `FIXED_GPU_TESTS=1` asks for them: by default `sbt test` starts no
  * kernel, and each device test is skipped with a line that says how to enable it. A program runs
  * on the device only after its host build has ended on the same input: a kernel that does not end
  * cannot be stopped from the host and may need a device reset. The tests that run on the device
  * need `hipcc`, the LLVM tools and a `gfx` target
  * `rocminfo` reports (or `FIXED_GPU_ARCH`); without them each is skipped and says on the standard
  * error what is missing, because ROCm is not part of the host toolchain. With `FIXED_REQUIRE_GPU`
  * set, a missing tool fails the test instead. A run is limited in time ([[limitSeconds]]), so a GPU
  * held by other work fails the tests instead of hanging the suite. The other tests need no GPU.
  */
class GpuSuite extends munit.FunSuite, MatrixTests:

  private val target = Some("amdgcn")
  private val dir = Path.of("target", "gpu-tests")

  private lazy val arch: Option[String] = sys.env.get("FIXED_GPU_ARCH").orElse(Gpu.detectArch)

  private def present(tool: String): Boolean =
    try Process(Seq(tool, "--version")).!(ProcessLogger(_ => (), _ => ())) == 0
    catch case _: java.io.IOException => false

  private lazy val missing: List[String] =
    Option.when(arch.isEmpty)("a GPU `rocminfo` reports (or FIXED_GPU_ARCH)").toList ++
      List("clang++", "hipcc", "llvm-link", "opt", "llc", "ld.lld").filterNot(present).map(t => s"`$t` on PATH")

  /** Skip the test unless `FIXED_GPU_TESTS=1` asks for device runs, saying how to enable them; then
    * skip it, saying why, without a GPU or a tool, or fail instead under `FIXED_REQUIRE_GPU`. Nothing
    * reaches the device (not even `rocminfo`) before this gate.
    */
  private def needDevice(): Unit =
    val enabled = sys.env.get("FIXED_GPU_TESTS").contains("1")
    if !enabled then Console.err.println("GpuSuite: device tests are off; set FIXED_GPU_TESTS=1 to run them on the GPU")
    assume(enabled, "device tests are off (FIXED_GPU_TESTS=1 enables them)")
    if held.get then fail("the device did not answer an earlier test in this run")
    if missing.nonEmpty then
      val why = s"GpuSuite needs ${missing.mkString(" and ")}"
      if sys.env.contains("FIXED_REQUIRE_GPU") then fail(why)
      Console.err.println(s"$why: skipped")
    assume(missing.isEmpty, missing.mkString(" and "))
    val _ = Files.createDirectories(dir)

  /** LLVM IR of `src` in `mode`. */
  private def ir(src: SourceFile, mode: Mode = Mode.Default.on(target)): String =
    val unit = Compiler.compile(CompilationUnit(src))
    assert(!unit.hasErrors, unit.diagnostics)
    Backend.compile(unit, mode).fold(ds => fail(s"lowering failed: $ds"), identity)

  /** How long a program may run, on the device or the host, before its test fails: a GPU held by
    * other work queues the kernel without end. After one device run that did not end, the other
    * device tests fail at once.
    */
  private val limitSeconds = 120
  private val held = java.util.concurrent.atomic.AtomicBoolean(false)

  /** A test makes up to eight runs, each within [[limitSeconds]]. */
  override val munitTimeout = scala.concurrent.duration.Duration(30, "min")

  /** Exit code, standard output and standard error of `exe` run with `stdin`, under coreutils
    * `timeout`; the test fails if it has not ended within `limit` seconds. A device run (`.gpu`)
    * prints its time on the standard error of the suite.
    */
  private def run(exe: Path, stdin: String, limit: Int = limitSeconds): (Int, String, String) =
    if exe.toString.endsWith(".gpu") then device.synchronized(timed(exe, stdin, limit)) else timed(exe, stdin, limit)

  /** Held by the run that is on the device: the cells of a matrix build side by side. */
  private val device = Object()

  private def timed(exe: Path, stdin: String, limit: Int): (Int, String, String) =
    val device = exe.toString.endsWith(".gpu")
    val start = System.nanoTime()
    val (code, out, err) =
      Native.exec(Seq("timeout", "-k", "5", limit.toString, exe.toString), stdin.getBytes("UTF-8"), exe)
    if device then Console.err.println(f"GpuSuite: ${exe.getFileName} ran ${(System.nanoTime() - start) / 1e9}%.2f s")
    if code == 124 || code == 137 then
      if device then held.set(true)
      fail(s"$exe did not end within $limit s" +
        (if device then ": the device did not answer and may still hold the kernel" else ""))
    (code, String(out, "UTF-8"), String(err, "UTF-8"))

  /** `ir` built for the device (or the host, without `target`) at `out`. */
  private def ship(ir: String, out: Path, gpu: Boolean): Path =
    val built =
      if gpu then Backend.ship(ir, out, target = target, gpuArch = arch, saveTemps = true) else Backend.ship(ir, out)
    built.fold(d => fail(s"$out: ${d.message}"), identity)

  /** `src` built in `mode` for the host and for the device: both runs give the same exit code,
    * standard output and standard error; the host's run.
    */
  private def sameAsNative(src: SourceFile, mode: Mode, stdin: String = ""): (Int, String, String) =
    val name = Path.of(src.path).getFileName.toString.stripSuffix(".fixed") + (if mode.budget == 0 then "-ns" else "")
    val native = run(ship(ir(src, mode), dir.resolve(name), gpu = false), stdin)
    assertEquals(run(ship(ir(src, mode.on(target)), dir.resolve(s"$name.gpu"), gpu = true), stdin), native, name)
    native

  /** `modes/<name>` in `mode`: the same on the host and the device, and the host's output its `.expected`. */
  private def modes(name: String, mode: Mode): Unit =
    val path = Path.of("compiler", "src", "test", "fixed", "modes", name)
    val (_, out, _) = sameAsNative(SourceFile.fromPath(s"$path.fixed"), mode)
    assertEquals(out, Files.readString(Path.of(s"$path.expected")), s"$name: native")

  /** The programs the device tests run, under `modes`. */
  private val programs =
    List(
      "text_layout",
      "parse_int",
      "parse_bare",
      "parse_float",
      "trim_text",
      "numeric_convert",
      "param_imm_generic"
    ) ++
      List("param_imm_reuse", "hole_aborts", "hole_total", "poly_recursion", "growing_tables")

  /** What the device has no counterpart of: it has no file system (Rule MM16.4). */
  private val hostOnly = Set("fx_read_file", "fx_write_file")

  test("every function and global the host runtime exports, the device runtime defines, but for the file system"):
    val host = Gpu.exports(Backend.runtimeText("fixed_rt.c"))
    val emitted =
      for
        name <- programs
        mode <- List(Mode.Default, Mode.NoSpecialise)
        n <- "@(fx_\\w+)".r.findAllMatchIn(ir(
          SourceFile.fromPath(s"compiler/src/test/fixed/modes/$name.fixed"),
          mode.on(target)
        ))
        if !n.group(1).startsWith("fx_u_") && !n.group(1).startsWith("fx_t_")
      yield n.group(1)
    assertEquals(emitted.toSet -- host, Set.empty[String], "a runtime name the IR uses that the host does not export")
    assert(emitted.toSet.size > 25, emitted.toSet)
    assertEquals(host -- Gpu.runtime, hostOnly)

  test("a program that names a runtime function the device runtime lacks is refused with B004, before any tool"):
    val ir = "declare void @fx_nope()\ndefine i8 @\"fx_u_main\"() {\n  call void @fx_nope()\n  ret i8 0\n}\n"
    val tools = Gpu.Tools(Some("gfx1151"), Some("/nonexistent/clang++"), Some("/nonexistent/hipcc"))
    Gpu.ship(ir, dir.resolve("nope.gpu"), tools) match
      case Left(d)  => assertEquals(d.message, "the amdgcn device runtime does not define `fx_nope`")
      case Right(_) => fail("expected a refusal")

  test("a program that reads a file is refused for amdgcn with B004, before any tool"):
    val src = "use std.io.{Console, FileSystem}\n\n" +
      "fn main() -> () with Console + FileSystem = Console.printLine(FileSystem.readFile(\"a\"))\n"
    val built = ir(SourceFile.fromString("t.fixed", src), Mode.Default.on(target))
    assertEquals(Gpu.unsupported(built), Some("the amdgcn device runtime does not define `fx_read_file`"))

  test("a build for amdgcn has no lanes, and one for the host has"):
    val src =
      "fn run(n: u64) -> Array of u64 = Updating.tabulate(n, (i) -> i / 3)\n\nfn main() -> u64 = run(9).size()\n"
    val builds = List(None, target).map(t => ir(SourceFile.fromString("t.fixed", src), Mode.Default.on(t)))
    assertEquals(builds.map(_.contains("@fx_lane.")), List(true, false))
    assertEquals(Gpu.unsupported(builds(1)), None)

  test("an f64 sin, cos, exp or log is refused for amdgcn with B004, before any tool; f32 ones and floor are not"):
    val tools = Gpu.Tools(Some("gfx1151"), Some("/nonexistent/clang++"), Some("/nonexistent/hipcc"))
    val code =
      ir(SourceFile.fromString(
        "t.fixed",
        "fn main() -> f64 with Rounding =\n    let h = 0.5 is f64\n    h.floor() + h.cos()\n"
      ))
    Gpu.ship(code, dir.resolve("cos.gpu"), tools) match
      case Left(d) =>
        assertEquals(d.message, "the amdgcn target does not build `cos` of an `f64` (the device library is not linked)")
      case Right(_) => fail("expected a refusal")
    assertEquals(Gpu.unsupported("call float @llvm.sin.f32(float %x)\ncall double @llvm.floor.f64(double %y)"), None)

  test("a build for amdgcn with counters or checks is refused with B004"):
    val code = ir(SourceFile.fromPath("examples/01_basics.fixed"))
    for (checks, stats) <- List((true, false), (false, true)) do
      Backend.ship(
        code,
        dir.resolve("01.gpu"),
        checks,
        stats,
        target = Some("amdgcn-amd-amdhsa"),
        gpuArch = Some("gfx1151")
      ) match
        case Left(d)  => assertEquals(d.message, "the amdgcn target does not support --stats or a checked build")
        case Right(_) => fail(s"expected a refusal for checks=$checks stats=$stats")

  test("a run that does not end in time fails its test, saying so"):
    val _ = Files.createDirectories(dir)
    val slow = Files.writeString(dir.resolve("slow.sh"), "#!/bin/sh\nsleep 30\n")
    val _ = slow.toFile.setExecutable(true)
    val e = intercept[munit.FailException](run(slow, "", limit = 1))
    assert(e.getMessage.contains("slow.sh did not end within 1 s"), e.getMessage)

  test("the examples build and run on amdgcn"):
    needDevice()
    for name <- List("01_basics", "03_option_result", "04_json", "05_phantom_types") do
      val stdin = Files.readString(Path.of("examples", "golden", s"$name.in"))
      val expected = Files.readString(Path.of("examples", "golden", s"$name.out"))
      assertEquals(
        sameAsNative(SourceFile.fromPath(s"examples/$name.fixed"), Mode.Default, stdin),
        (0, expected, ""),
        name
      )
      val hsaco = Files.readAllBytes(dir.resolve(s"$name.gpu.hsaco"))
      assert(hsaco.take(4).sameElements(Array[Byte](0x7f, 0x45, 0x4c, 0x46)), s"$name: not an ELF code object")

  test("integer and float parsing, f64 show, conversions, writeByte, trim and trimAscii on amdgcn as natively"):
    needDevice()
    for name <- List("parse_int", "parse_bare", "parse_float", "trim_text", "numeric_convert") do
      modes(name, Mode.Default)

  test("parameterised immediates and a guarded reuse in baseline versions on amdgcn as natively (--no-specialise)"):
    needDevice()
    for name <- List("param_imm_generic", "param_imm_reuse") do modes(name, Mode.NoSpecialise)

  test("hole-building members that abort part way, and total ones, on amdgcn as natively"):
    needDevice()
    modes("hole_aborts", Mode.Default)
    modes("hole_aborts", Mode.NoSpecialise)
    modes("hole_total", Mode.Default)

  /** Here and below, what needs no device is checked before [[needDevice]], so that a run without one sees it fail.
    * `named` in `growing_tables` is a self tail call 100,000 deep, which overflows the 64 KiB stack unless the build
    * makes it a loop.
    */
  test("a capability table built at run time (polymorphic recursion) on amdgcn as natively"):
    val src = SourceFile.fromPath("compiler/src/test/fixed/modes/growing_tables.fixed")
    assert(ir(src).contains("@fx_table("), "the program builds a table at run time")
    needDevice()
    for name <- List("growing_tables", "poly_recursion") do modes(name, Mode.Default)

  test("an arithmetic panic on amdgcn: the output before it, its position on the standard error, status 101"):
    val src = SourceFile.fromString(
      "gpu_panic.fixed",
      """use std.io.Console
        |
        |fn main() -> () with Console + Decode + Overflow =
        |    Console.printLine("before")
        |    let n = u64.parse(Console.readLine()).fold((v) -> v, (e) -> 0)
        |    Console.printLine((n + 18446744073709551615).show())
        |""".stripMargin
    )
    val div = SourceFile.fromString(
      "gpu_div.fixed",
      src.content.replace(
        "(n + 18446744073709551615)",
        "(7 / (n - 1))"
      ).replace("Overflow =", "Overflow + DivideByZero =")
    )
    List(src, div).foreach(ir(_))
    needDevice()
    val (code, out, err) = sameAsNative(src, Mode.Default, "1\n")
    assertEquals((code, out), (101, "before\n"))
    assert(err.matches("fixed: panic: arithmetic overflow at gpu_panic.fixed:6:\\d+\n"), err)
    val (dcode, dout, derr) = sameAsNative(div, Mode.Default, "1\n")
    assertEquals((dcode, dout), (101, "before\n"))
    assert(derr.matches("fixed: panic: integer division by zero at gpu_div.fixed:6:\\d+\n"), derr)

  test("a program that outgrows the device arena stops with status 102 and says so"):
    val src = SourceFile.fromString(
      "gpu_oom.fixed",
      """use std.io.Console
        |
        |fn upto(n: u64) -> List of u64 = List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i + 1)))
        |
        |fn main() -> () with Console + Overflow =
        |    let xs = upto(4000000)
        |    Console.printLine(xs.fold(0, (a, x) -> a + x).show())
        |    Console.printLine(xs.fold(0, (a, x) -> a + 1).show())
        |""".stripMargin
    )
    val code = ir(src)
    needDevice()
    assertEquals(run(ship(code, dir.resolve("gpu_oom"), gpu = false), "")._1, 0, "the host build first ends")
    assertEquals(run(ship(code, dir.resolve("gpu_oom.gpu"), gpu = true), ""), (102, "", "fixed: out of memory\n"))

  test("function values read the current handlers on amdgcn as natively (Rule E7.8)"):
    needDevice()
    val src = SourceFile.fromString(
      "gpu_handlers.fixed",
      """use std.io.Console
        |
        |effect Ask:
        |    fn ask() -> u64
        |
        |fn shadowed(g: (u64) -> u64) -> u64 =
        |    handle g(1).wrappingAdd(Ask.ask()):
        |        Ask.ask() => resume(100)
        |
        |fn all(gs: List of (u64 -> u64 with Ask)) -> u64 with Ask = gs.fold(0, (a, g) -> a.wrappingAdd(shadowed(g)))
        |
        |fn main() -> () with Console =
        |    let r = handle all([(n) -> n, (n) -> n.wrappingAdd(Ask.ask())]):
        |        Ask.ask() => resume(42)
        |    Console.printLine(r.show())
        |""".stripMargin
    )
    assertEquals(sameAsNative(src, Mode.NoSpecialise)._2, "244\n")

  test("a non-tail sum over 2,000 list cells runs on amdgcn as natively; one too deep for the stack says so"):
    needDevice()
    val src = SourceFile.fromString(
      "gpu_deep_sum.fixed",
      """use std.io.Console
        |
        |fn upto(n: u64) -> List of u64 = List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i + 1)))
        |
        |rec fn sum(xs: List of u64) -> u64 with Overflow =
        |    match xs:
        |        List.Cons(x, r) => x + sum(r)
        |        List.Nil => 0
        |
        |fn main() -> () with Console + Overflow =
        |    Console.printLine(sum(upto(2000)).show())
        |""".stripMargin
    )
    assertEquals(sameAsNative(src, Mode.Default)._2, "1999000\n")
    val deep = ir(SourceFile.fromString("gpu_too_deep.fixed", src.content.replace("upto(2000)", "upto(50000)")))
    assertEquals(run(ship(deep, dir.resolve("gpu_too_deep"), gpu = false), "")._1, 0, "the host build first ends")
    assertEquals(run(ship(deep, dir.resolve("gpu_too_deep.gpu"), gpu = true), ""), (102, "", "fixed: stack overflow\n"))

  sameRows(needDevice) { (name, src, mode) =>
    sameAsNative(SourceFile.fromString(s"$name.fixed", src), mode): Unit
  }

  rows("stack", Some("gpu")) { (_, src) =>
    needDevice()
    val code = ir(SourceFile.fromString("stack.fixed", src), Mode.Default.on(target))
    val name = s"stack${src.hashCode.abs}"
    val native = run(ship(code, dir.resolve(name), gpu = false), "")
    val gpu = run(ship(code, dir.resolve(s"$name.gpu"), gpu = true), "")
    if gpu._1 == 0 then assertEquals(gpu, native, src)
    MatrixTests.ended(gpu)
  }
