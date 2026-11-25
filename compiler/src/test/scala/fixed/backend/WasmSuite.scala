package fixed.backend

import java.io.ByteArrayInputStream
import java.nio.file.{Files, Path}

import scala.sys.process.{Process, ProcessLogger}

import fixed.util.SourceFile
import fixed.{CompilationUnit, Compiler}

/** `fixed ship --target=wasm32-wasip1`: the emitted IR and the runtime through wasi-sdk, run by a
  * WASI runtime. The suite needs a wasi-sdk (`WASI_SDK_PATH` or `WASI_SYSROOT`) and `node` or
  * `wasmtime`; without them it is skipped, unlike the native suites, because wasi-sdk is not part
  * of the host toolchain.
  */
class WasmSuite extends munit.FunSuite:

  private val target = "wasm32-wasip1"
  private val sdk = sys.env.get("WASI_SDK_PATH").map(Path.of(_))
  private val sysroot =
    sdk.map(_.resolve("share").resolve("wasi-sysroot")).orElse(sys.env.get("WASI_SYSROOT").map(Path.of(_)))
  private val clang = sdk.map(_.resolve("bin").resolve("clang").toString)
  private val dir = Path.of("target", "wasm-tests")

  /** `node` or `wasmtime`, whichever runs a WASI command module here. */
  private lazy val runner: Option[String] =
    List("node", "wasmtime").find(tool => Process(Seq(tool, "--version")).!(ProcessLogger(_ => (), _ => ())) == 0)

  private val script =
    """import { WASI } from 'node:wasi';
      |import { readFileSync } from 'node:fs';
      |const wasi = new WASI({ version: 'preview1', args: [], env: {}, preopens: {},
      |  stdin: 0, stdout: 1, stderr: 2, returnOnExit: true });
      |const module = await WebAssembly.compile(readFileSync(process.argv[2]));
      |const instance = await WebAssembly.instantiate(module, wasi.getImportObject());
      |process.exit(wasi.start(instance));
      |""".stripMargin

  /** LLVM IR of the program at `path`. */
  private def ir(path: Path): String =
    val unit = Compiler.compile(CompilationUnit(SourceFile.fromPath(path.toString)))
    assert(!unit.hasErrors, unit.diagnostics)
    Backend.compile(unit).fold(ds => fail(s"lowering failed: $ds"), identity)

  /** Exit code, standard output and standard error of the module `wasm` run with `stdin`. */
  private def run(wasm: Path, stdin: String): (Int, String, String) =
    val (out, err) = (new StringBuilder, new StringBuilder)
    val log = ProcessLogger(l => { val _ = out.append(l).append('\n') }, l => { val _ = err.append(l).append('\n') })
    val command = runner match
      case Some("node") =>
        val js = dir.resolve("run.mjs")
        Files.writeString(js, script)
        Seq("node", js.toString, wasm.toString)
      case Some("wasmtime") => Seq("wasmtime", "run", wasm.toString)
      case _                => fail("no WASI runtime: install node or wasmtime")
    val code = (Process(command) #< ByteArrayInputStream(stdin.getBytes("UTF-8"))).!(log)
    (code, out.toString, err.toString)

  test("the examples build and run on wasm32-wasip1"):
    assume(sysroot.isDefined, "set WASI_SDK_PATH or WASI_SYSROOT to build for wasm32-wasip1")
    assume(runner.isDefined, "needs node or wasmtime to run the wasm module")
    Files.createDirectories(dir)
    for name <- List("01_basics", "03_option_result", "04_json", "05_phantom_types") do
      val wasm = dir.resolve(s"$name.wasm")
      Backend
        .ship(ir(Path.of("examples", s"$name.fixed")), wasm, target = Some(target), sysroot = sysroot, compiler = clang)
        .fold(d => fail(s"$name: ${d.message}"), identity)
      val stdin = Files.readString(Path.of("examples", "golden", s"$name.in"))
      val expected = Files.readString(Path.of("examples", "golden", s"$name.out"))
      val (code, out, err) = run(wasm, stdin)
      assertEquals(code, 0, s"$name: $err")
      assertEquals(out, expected, s"$name")
