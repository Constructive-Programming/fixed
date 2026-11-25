package fixed.backend

import java.nio.file.{Files, Path}

/** Rule MM3.4 ([[ScalarReplace]]) on `scalar_gone` and `scalar_kept` of `modes`: cells, inlining. */
class ScalarSuite extends munit.FunSuite, EmitHarness:

  private def source(name: String, ext: String): String =
    Files.readString(Path.of("compiler", "src", "test", "fixed", "modes", s"$name.$ext"))

  private def cells(counts: Map[String, Long]): Long = counts("allocs") + counts("frame_allocs")

  /** Cells, heap and frame, by default and with `--no-specialise`: `scalar_gone` its 4 strings;
    * `scalar_kept` 13 strings and 20 records (its two `Two`s only read go), and with
    * `--no-specialise` the `Two` passed to the baseline `fstOf`, which is no reader.
    */
  private val built = Map("scalar_gone" -> (4L, 4L), "scalar_kept" -> (13L + 20, 13L + 20 + 1))

  /** Cells with the pass off: `scalar_kept` its two `Two`s more; `scalar_gone` 8 records a step
    * of its 1,000, `label`'s `Tag`, the matched `Rect` and the 100 `Box3`s of its `map`.
    */
  private val without = Map("scalar_gone" -> (4L + 1000 * 8 + 2 + 100), "scalar_kept" -> (13L + 20 + 2))

  built.foreach { case (name, (default, plain)) =>
    test(s"$name: the records only read are not built, the others are (Rule MM3.4)"):
      val counts = check(name, source(name, "fixed"), source(name, "expected"), in = modes ++ cellModes)
      assertEquals(cells(counts(Mode.Default)), default, "default")
      assertEquals(cells(counts(Mode.NoSpecialise)), plain, "--no-specialise")
      cellModes.foreach(m => assertEquals(cells(counts(m)), without(name), m))
  }

  /** `pair` keeps `viaReader`'s record, `viaResult`'s is passed on, `local` takes and returns none. */
  test("a reader is inlined only where that removes a cell (Rule MM3.4)"):
    val calls = (name: String, in: String, f: String) =>
      val defs = Native.definitions(ir(name, source(name, "fixed"), Mode.Default))
      val bodies = defs.collect { case (n, (_, b)) if n.startsWith(s"@\"fx_u_$in") => b }
      assert(bodies.nonEmpty, s"no function $in in $name")
      bodies.exists(s"""call \\S+ @"fx_u_$f[#"]""".r.findFirstIn(_).nonEmpty)

    assert(calls("scalar_kept", "viaReader", "pair") && calls("scalar_kept", "viaReader", "sum"))
    assert(calls("scalar_kept", "main", "viaResult") && calls("scalar_gone", "fused", "local"))
    List("make", "volume", "area").foreach(f => assert(!calls("scalar_gone", "fused", f), s"`$f` is inlined"))
