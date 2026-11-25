package fixed.backend

import java.io.ByteArrayInputStream
import java.nio.file.{Files, Path}

import scala.sys.process.{Process, ProcessLogger}

import fixed.util.SourceFile
import fixed.{CompilationUnit, Compiler}

/** `fixed ship --target=amdgcn`: the emitted IR and the device runtime through `clang++ -x hip`,
  * `llvm-link`, `llc`, `ld.lld` and `hipcc`, run by the HIP runtime on the machine's GPU. The
  * suite needs `hipcc`, the LLVM tools and a `gfx` target `rocminfo` reports; without them it is
  * skipped, unlike the native suites, because ROCm is not part of the host toolchain.
  */
class GpuSuite extends munit.FunSuite:

  private val dir = Path.of("target", "gpu-tests")

  /** The first GPU `rocminfo` reports, or `FIXED_GPU_ARCH`. */
  private lazy val arch: Option[String] =
    sys.env.get("FIXED_GPU_ARCH").orElse {
      try "gfx[0-9a-z]+".r.findFirstIn(Process(Seq("rocminfo")).!!)
      catch case _: Exception => None
    }

  private def present(tool: String): Boolean =
    try Process(Seq(tool, "--version")).!(ProcessLogger(_ => (), _ => ())) == 0
    catch case _: Exception => false

  private lazy val toolchain: Boolean =
    present("hipcc") && List("llc", "llvm-link", "ld.lld").forall(present)

  /** LLVM IR of the program at `path`. */
  private def ir(path: Path): String =
    val unit = Compiler.compile(CompilationUnit(SourceFile.fromPath(path.toString)))
    assert(!unit.hasErrors, unit.diagnostics)
    Backend.compile(unit).fold(ds => fail(s"lowering failed: $ds"), identity)

  /** Exit code, standard output and standard error of `exe` run with `stdin`. */
  private def run(exe: Path, stdin: String): (Int, String, String) =
    val (out, err) = (new StringBuilder, new StringBuilder)
    val log = ProcessLogger(l => { val _ = out.append(l).append('\n') }, l => { val _ = err.append(l).append('\n') })
    val code = (Process(Seq(exe.toString)) #< ByteArrayInputStream(stdin.getBytes("UTF-8"))).!(log)
    (code, out.toString, err.toString)

  test("the examples build and run on amdgcn"):
    assume(arch.isDefined, "needs a GPU `rocminfo` reports, or FIXED_GPU_ARCH")
    assume(toolchain, "needs hipcc and llc, llvm-link and ld.lld on PATH")
    Files.createDirectories(dir)
    for name <- List("01_basics", "03_option_result") do
      val exe = dir.resolve(s"$name.gpu")
      Backend
        .ship(ir(Path.of("examples", s"$name.fixed")), exe, target = Some("amdgcn"), gpuArch = arch)
        .fold(d => fail(s"$name: ${d.message}"), identity)
      val stdin = Files.readString(Path.of("examples", "golden", s"$name.in"))
      val expected = Files.readString(Path.of("examples", "golden", s"$name.out"))
      val (code, out, err) = run(exe, stdin)
      assertEquals(code, 0, s"$name: $err")
      assertEquals(out, expected, s"$name")
      val hsaco = Files.readAllBytes(dir.resolve(s"$name.gpu.hsaco"))
      assert(hsaco.take(4).sameElements(Array[Byte](0x7f, 0x45, 0x4c, 0x46)), s"$name: not an ELF code object")

  test("a program that shows an f64 is refused"):
    Files.createDirectories(dir)
    Backend.ship(
      ir(Path.of("examples", "05_phantom_types.fixed")),
      dir.resolve("05.gpu"),
      target = Some("amdgcn"),
      gpuArch = Some("gfx1151")
    ) match
      case Left(d)  => assert(d.message.contains("show") && d.message.contains("f64"), d.message)
      case Right(_) => fail("expected the amdgcn target to refuse f64 show")
