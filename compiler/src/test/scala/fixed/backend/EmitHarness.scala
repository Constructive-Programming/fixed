package fixed.backend

import java.nio.file.Path

/** Building and running programs through the whole slice pipeline, for [[EmitSuite]] and
  * [[ArithmeticRunSuite]]. The tests need `clang` and fail, not skip, without it.
  */
trait EmitHarness:
  this: munit.FunSuite =>

  protected val dir = Path.of("target", "emit-tests")

  /** The build modes every program runs in (Rule CM5.7). */
  protected val modes = List(Mode.Default, Mode.NoSpecialise)

  /** The build modes with every cell built ([[ScalarReplace]] off), for tests of what is done to cells. */
  protected val (cellDefault, cellPlain) = (Mode.Default.copy(scalar = false), Mode.NoSpecialise.copy(scalar = false))
  protected val cellModes = List(cellDefault, cellPlain)

  /** The default mode without [[Fusion]]: the programs of `bench/runtime` and `modes` print the same in it. */
  protected val unfused = Mode.Default.copy(fusion = false)

  /** The LLVM IR of `source` in build mode `mode`, or the backend's diagnostics. */
  protected def lowered(name: String, source: String, mode: Mode = Mode.Default) =
    Backend.compile(Native.compiled(s"$name.fixed", source), mode)

  /** LLVM IR for `source` in build mode `mode`. */
  protected def ir(name: String, source: String, mode: Mode): String =
    lowered(name, source, mode).fold(ds => fail(s"lowering failed: $ds"), identity)

  /** Exit code, standard output, standard error of a test build (checks, counters and external
    * functions, as `fixed ship --stats` builds them), or with `plain` of the build `fixed ship` makes.
    */
  protected def run(name: String, source: String, stdin: String, mode: Mode, plain: Boolean = false) =
    val built = ir(name, source, mode.copy(internal = plain))
    val exe =
      Backend.ship(built, dir.resolve(s"$name-$mode${if plain then "-plain" else ""}"), !plain, !plain)
        .fold(d => fail(d.message), identity)
    Native.run(exe, stdin)

  /** Run `source` in every build mode (Rule CM5.7), expect exit 0, `expected` on stdout and no leak;
    * the runtime's counters per mode. The plain build (no checks, no counters, internal functions,
    * the runtime inlined differently) must print the same.
    */
  protected def check(
      name: String,
      source: String,
      expected: String,
      stdin: String = "",
      in: List[Mode] = modes
  ): Map[Mode, Map[String, Long]] =
    in.map { mode =>
      val (code, out, err) = run(name, source, stdin, mode)
      assertEquals(code, 0, s"$mode: $err")
      assertEquals(out, expected, mode)
      val counts = Native.counters(err)
      assert(counts.contains("allocs") && counts.contains("frees"), s"$mode: no runtime counters: $err")
      assertEquals(counts.get("allocs"), counts.get("frees"), s"$mode: leak: $err")
      assertEquals(counts.get("frame_allocs"), counts.get("frame_frees"), s"$mode: a frame cell never reset: $err")
      assertEquals(run(name, source, stdin, mode, plain = true).take(2), (0, expected), s"$mode, plain build")
      mode -> counts
    }.toMap

  protected val header = "use std.io.Console\n\n"
