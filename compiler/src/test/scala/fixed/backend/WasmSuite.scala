package fixed.backend

import java.nio.file.{Files, Path}

import scala.sys.process.{Process, ProcessLogger}

import fixed.driver.{CompilationUnit, Compiler}
import fixed.matrix.MatrixTests
import fixed.source.SourceFile

/** `fixed ship --target=wasm32-wasip1`: the emitted IR and the runtime through wasi-sdk, run by a
  * WASI runtime. The suite needs a WASI sysroot (`WASI_SDK_PATH` or `WASI_SYSROOT`, as `fixed ship`
  * finds it) and `node` or `wasmtime`; without them each test is skipped and says on the standard
  * error what is missing, unlike the native suites, because wasi-sdk is not part of the host
  * toolchain. With `FIXED_REQUIRE_WASM` set (CI), a missing tool fails the test instead.
  */
class WasmSuite extends munit.FunSuite, MatrixTests:

  private val target = Some("wasm32-wasip1")
  private val sysroot = Backend.sysrootFor(target, None).toOption.flatten
  private val dir = Path.of("target", "wasm-tests")

  /** `node` or `wasmtime`, whichever runs a WASI command module here. */
  private lazy val runner: Option[String] =
    List("node", "wasmtime").find(tool =>
      try Process(Seq(tool, "--version")).!(ProcessLogger(_ => (), _ => ())) == 0
      catch case _: java.io.IOException => false
    )

  /** Skip the test, saying why, unless the SDK and a runner are here; fail instead under `FIXED_REQUIRE_WASM`. */
  private def needTools(): Unit =
    val missing = List(
      Option.when(sysroot.isEmpty)("a WASI sysroot (set WASI_SDK_PATH or WASI_SYSROOT)"),
      Option.when(runner.isEmpty)("node or wasmtime on PATH")
    ).flatten
    if missing.nonEmpty then
      val why = s"WasmSuite needs ${missing.mkString(" and ")}"
      if sys.env.contains("FIXED_REQUIRE_WASM") then fail(why)
      Console.err.println(s"$why: skipped")
    assume(missing.isEmpty, missing.mkString(" and "))
    val _ = Files.createDirectories(dir)

  /** LLVM IR of `src` in `mode`. */
  private def ir(src: SourceFile, mode: Mode): String =
    val unit = Compiler.compile(CompilationUnit(src))
    assert(!unit.hasErrors, unit.diagnostics)
    Backend.compile(unit, mode).fold(ds => fail(s"lowering failed: $ds"), identity)

  /** `ir` shipped to `out` for `target`, or for the host; with the runtime's checks if `checks`. */
  private def ship(ir: String, out: Path, target: Option[String], checks: Boolean = false): Path =
    Backend.ship(ir, out, checks = checks, target = target).fold(d => fail(s"$out: ${d.message}"), identity)

  /** Exit code, standard output and standard error of `command` run with `stdin`; Node's warning
    * that WASI is experimental is not the program's and is left out.
    */
  private def exec(command: Seq[String], stdin: String): (Int, String, String) =
    val noise = List("ExperimentalWarning: WASI", "node --trace-warnings")
    val (code, out, err) =
      Native.exec(command, stdin.getBytes("UTF-8"), dir.resolve(s"run-${command.mkString(" ").hashCode.abs}"))
    val kept = String(err, "UTF-8").linesIterator.filterNot(l => noise.exists(l.contains)).map(_ + "\n").mkString
    (code, String(out, "UTF-8"), kept)

  /** Exit code, standard output and standard error of the module `wasm` run with `stdin`. */
  private def run(wasm: Path, stdin: String): (Int, String, String) =
    runner match
      case Some("node") =>
        exec(Seq("node", "examples/wasi.mjs", wasm.toString), stdin)
      case _ => exec(Seq("wasmtime", "run", wasm.toString), stdin)

  test("the examples build and run on wasm32-wasip1"):
    needTools()
    for name <- List("01_basics", "03_option_result", "04_json", "05_phantom_types") do
      val wasm =
        ship(ir(SourceFile.fromPath(s"examples/$name.fixed"), Mode.Default), dir.resolve(s"$name.wasm"), target)
      val stdin = Files.readString(Path.of("examples", "golden", s"$name.in"))
      val expected = Files.readString(Path.of("examples", "golden", s"$name.out"))
      val (code, out, err) = run(wasm, stdin)
      assertEquals(code, 0, s"$name: $err")
      assertEquals(out, expected, s"$name")

  /** `src` built in `mode` for the host and for wasm32-wasip1: both runs give the same exit code,
    * standard output and standard error; the host's standard output.
    */
  private def sameAsNative(src: SourceFile, mode: Mode): String =
    val name = Path.of(src.path).getFileName.toString.stripSuffix(".fixed") + (if mode.budget == 0 then "-ns" else "")
    val code = ir(src, mode)
    val native = exec(Seq(ship(code, dir.resolve(name), None).toString), "")
    val wasm = run(ship(code, dir.resolve(s"$name.wasm"), target), "")
    assertEquals(wasm, native, name)
    native._2

  /** `modes/<name>` in `mode`: the same on both targets, and the host's output its `.expected`. */
  private def modes(name: String, mode: Mode): Unit =
    val path = Path.of("compiler", "src", "test", "fixed", "modes", name)
    val src = SourceFile.fromPath(s"$path.fixed")
    assertEquals(sameAsNative(src, mode), Files.readString(Path.of(s"$path.expected")), s"$name: native")

  test(
    "f64.parse and f32.parse, trim and trimAscii, float maths and conversions give on wasm32 what they give natively"
  ):
    needTools()
    for name <- List("parse_float", "trim_text", "float_transcendental", "numeric_convert", "constants") do
      modes(name, Mode.Default)

  test("a parameterised immediate in baseline versions, and a guarded reuse, on wasm32 as natively (--no-specialise)"):
    needTools()
    for name <- List("param_imm_generic", "param_imm_reuse") do modes(name, Mode.NoSpecialise)

  test("a hole-building map and unfold that abort part way, on wasm32 as natively, in both modes"):
    needTools()
    modes("hole_aborts", Mode.Default)
    modes("hole_aborts", Mode.NoSpecialise)

  test("what a failure carries, a number of 64 bits among it, on wasm32 as natively, in both modes"):
    needTools()
    modes("fail_payloads", Mode.Default)
    modes("fail_payloads", Mode.NoSpecialise)

  sameRows(needTools)((name, src, mode) => sameAsNative(SourceFile.fromString(s"$name.fixed", src), mode): Unit)

  rows("stack", Some("wasm")) { (_, src) =>
    needTools()
    val code = ir(SourceFile.fromString("stack.fixed", src), Mode.Default)
    val name = s"stack${src.hashCode.abs}"
    val native = exec(Seq(ship(code, dir.resolve(name), None).toString), "")
    val wasm = run(ship(code, dir.resolve(s"$name.wasm"), target), "")
    if wasm._1 == 0 then assertEquals(wasm, native, src)
    MatrixTests.ended(wasm)
  }

  /** A non-tail recursion at half the depth `node`'s default stack allows (about 9,500 cells, less or more
    * with its version; `site/docs/compiler/compilation-targets.md`): the limit is the runner's, not the module's.
    */
  test("a non-tail sum over 5,000 list cells runs on wasm32 as natively"):
    needTools()
    val src = SourceFile.fromString(
      "deep_sum.fixed",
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
        |    Console.printLine(sum(upto(5000)).show())
        |""".stripMargin
    )
    assertEquals(sameAsNative(src, Mode.Default), "12497500\n")

  test("where the engine's stack ends, what the program printed is written before the message, as natively"):
    needTools()
    assume(runner.contains("node"), "wasmtime ends a program without calling it")
    val src = SourceFile.fromString(
      "too_deep.fixed",
      """use std.io.Console
        |
        |rec fn deep(n: u64) -> u64 = if n == 0: 0 else: deep(n - 1).wrappingAdd(n).wrappingMul(3)
        |
        |fn main() -> () with Console =
        |    Console.printLine("before")
        |    Console.printLine(deep(10000000).show())
        |""".stripMargin
    )
    val (code, out, err) = run(ship(ir(src, Mode.Default), dir.resolve("too_deep.wasm"), target), "")
    assertEquals((code, out, err.takeWhile(_ != '(')), (102, "before\n", "fixed: stack overflow "))

  /** A list of `u64` whose values have the upper half set is freed, and a list of strings takes its
    * blocks again from the runtime's free lists: each new cell's slot 0, a string, lies where a
    * value's upper half was. The checked runtime reads every reference slot it frees as 64 bits and
    * stops unless they are the zero-extended address (Rule CM3.3), so the run fails if a constructor
    * stores a reference with the slot's upper half left unset, which only a 32-bit target can show.
    * This holds while `xs` is a heap list freed before `names` runs (each list is read twice, so
    * neither is fused); the mutation that stores a reference as a 4-byte `ptr` makes it stop.
    */
  test("a constructor's reference field zeroes the slot's upper half of a reused block on wasm32"):
    needTools()
    val src = SourceFile.fromString(
      "slot_upper.fixed",
      """use std.io.Console
        |
        |fn highs(n: u64) -> List of u64 = List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(18446744073709551615 - i, build(i + 1)))
        |
        |fn names(n: u64) -> List of String = List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i.show(), build(i + 1)))
        |
        |fn main() -> () with Console + Overflow =
        |    let xs = highs(1000)
        |    let a = xs.fold(0, (c, x) -> c + x % 10) + xs.fold(0, (c, x) -> c + x % 7)
        |    let ss = names(1000)
        |    let b = ss.fold(0, (c, _) -> c + 1) + ss.fold(0, (c, _) -> c + 2)
        |    Console.printLine(a.show().concat(" ").concat(b.show()))
        |""".stripMargin
    )
    val wasm = ship(ir(src, Mode.Default), dir.resolve("slot_upper.wasm"), target, checks = true)
    assertEquals(run(wasm, ""), (0, "7501 3000\n", ""))
