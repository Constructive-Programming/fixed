package fixed.backend

import java.nio.file.{Files, Path}

import scala.concurrent.ExecutionContext.Implicits.global
import scala.concurrent.duration.Duration
import scala.concurrent.{Await, Future}

/** Building and running programs through the whole slice pipeline, for [[EmitSuite]] and
  * [[ArithmeticRunSuite]]. The tests need `clang` and fail, not skip, without it.
  */
trait EmitHarness:
  this: munit.FunSuite =>

  /** One directory for each suite: suites run side by side, and some use the same program names. */
  protected val dir = Path.of("target", "emit-tests", getClass.getSimpleName)

  /** The build modes every program runs in (Rule CM5.7). */
  protected val modes = List(Mode.Default, Mode.NoSpecialise)

  /** The build modes with every cell built ([[ScalarReplace]] and [[FlatValues]] off), for tests of what is done to
    * cells.
    */
  protected val (cellDefault, cellPlain) =
    (Mode.Default.copy(scalar = false, flat = false), Mode.NoSpecialise.copy(scalar = false, flat = false))
  protected val cellModes = List(cellDefault, cellPlain)

  /** The default mode without [[Fusion]]: the programs of `bench/runtime` and `modes` print the same in it. */
  protected val unfused = Mode.Default.copy(fusion = false)

  /** The LLVM IR of `source` in build mode `mode`, or the backend's diagnostics. */
  protected def lowered(name: String, source: String, mode: Mode = Mode.Default) =
    Backend.compile(Native.compiled(s"$name.fixed", source), mode)

  /** LLVM IR for `source` as a package is compiled ([[Native.packaged]]). */
  protected def packaged(name: String, source: String, mode: Mode = Mode.Default): String =
    Backend.compile(Native.packaged(Native.compiled(s"$name.fixed", source)), mode)
      .fold(ds => fail(s"lowering failed: $ds"), identity)

  /** LLVM IR for `source` in build mode `mode`. */
  protected def ir(name: String, source: String, mode: Mode): String =
    lowered(name, source, mode).fold(ds => fail(s"lowering failed: $ds"), identity)

  /** Exit code, standard output, standard error of a test build (checks, counters and external
    * functions, as `fixed ship --stats` builds them), or with `plain` of the build `fixed ship` makes.
    */
  protected def run(name: String, source: String, stdin: String, mode: Mode, plain: Boolean = false) =
    runs(name, source, stdin, List(mode -> plain)).head

  /** [[run]] for each mode and kind of `builds`, in their order. Each mode is analysed once for both kinds. Builds with
    * the same IR and flags are one executable, built and run once; different ones are built and run side by side.
    */
  protected def runs(name: String, source: String, stdin: String, builds: List[(Mode, Boolean)]) =
    val analysed = builds.map(_._1).distinct.map(mode =>
      mode -> Backend.linkages(Native.compiled(s"$name.fixed", source), mode)
        .fold(ds => fail(s"lowering failed: $ds"), _._2)
    ).toMap
    val irs = builds.map((mode, plain) => (analysed(mode)(plain), plain))
    val results = irs.zip(builds).distinctBy(_._1).map { case (key @ (built, plain), (mode, _)) =>
      Future {
        val exe =
          Backend.ship(built, dir.resolve(s"$name-$mode${if plain then "-plain" else ""}"), !plain, !plain)
            .fold(d => fail(d.message), identity)
        key -> Native.run(exe, stdin)
      }
    }
    irs.map(Await.result(Future.sequence(results), Duration.Inf).toMap)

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
    val (tested, plain) = runs(name, source, stdin, in.map(_ -> false) ++ in.map(_ -> true)).splitAt(in.size)
    in.lazyZip(tested).lazyZip(plain).map { case (mode, (code, out, err), (plainCode, plainOut, _)) =>
      assertEquals(code, 0, s"$mode: $err")
      assertEquals(out, expected, mode)
      val counts = Native.counters(err)
      assert(counts.contains("allocs") && counts.contains("frees"), s"$mode: no runtime counters: $err")
      assertEquals(counts.get("allocs"), counts.get("frees"), s"$mode: leak: $err")
      assertEquals(counts.get("frame_allocs"), counts.get("frame_frees"), s"$mode: a frame cell never reset: $err")
      assertEquals((plainCode, plainOut), (0, expected), s"$mode, plain build")
      mode -> counts
    }.toMap

  /** `counts` without the writes of the `digits` digits that `show` makes in place ([[check]]'s programs print
    * integers): tested ones in a build with no clones, or a budget too small for one.
    */
  protected def unshown(counts: Map[Mode, Map[String, Long]], digits: Int): Map[Mode, Map[String, Long]] =
    counts.map((m, c) =>
      m -> c.updatedWith(if m.budget <= 2 then "reuse_test_pass" else "reuse_excl")(_.map(_ - digits))
    )

  /** The programs kept as files in `dir`, each beside its committed result, by name. */
  protected def corpus(dir: Path): List[String] =
    scala.util.Using.resource(Files.list(dir))(_.toArray.toList).map(_.toString)
      .collect { case p if p.endsWith(".fixed") => Path.of(p).getFileName.toString.stripSuffix(".fixed") }.sorted

  /** [[check]] of program `name` of the corpus in `dir`, in every mode and unfused. */
  protected def checkFile(dir: Path, name: String, input: String = ""): Map[Mode, Map[String, Long]] =
    val read = (ext: String) => Files.readString(dir.resolve(s"$name.$ext"))
    check(name, read("fixed"), read("expected"), input, modes :+ unfused)

  /** `dup`s and `drop`s of [[check]]'s `counts`, in the default mode and with `--no-specialise`. */
  protected def countOps(counts: Map[Mode, Map[String, Long]]): ((Long, Long), (Long, Long)) =
    val in = (m: Mode) => (counts(m)("dups"), counts(m)("drops"))
    (in(Mode.Default), in(Mode.NoSpecialise))

  protected val header = "use std.io.Console\n\n"
