package fixed.backend

import java.nio.file.{Files, Path}

/** The imaging benchmarks (`bench/imaging`, `docs/plans/phase-5.1-numeric-arrays.md` §6) on small inputs: in each build
  * mode a program prints what its C twin prints, within 1e-9 of it, frees what it allocates and copies no array.
  */
class ImagingSuite extends munit.FunSuite, EmitHarness:

  override val munitTimeout = scala.concurrent.duration.Duration(120, "s")

  /** The result of `bench/imaging/<name>` on `stdin`, and the C twin's. `shared`: the `Raster` cells a grid built next
    * asks to reuse while another reader still holds them. Any other failed reuse test is an array copied.
    */
  private def results(name: String, stdin: Array[Byte], shared: Long = 0): List[Double] =
    Files.createDirectories(dir)
    val twin = dir.resolve(s"$name-c").toAbsolutePath
    val cc = List("clang", "-O2", "-std=c11", "-o", twin.toString, s"bench/imaging/c/$name.c", "-lm")
    assertEquals(ProcessBuilder(cc*).inheritIO().start().waitFor(), 0)
    val (_, want, _) = Native.exec(Seq(twin.toString), stdin, twin, Map.empty)
    val expected = String(want, "UTF-8").trim.toDouble
    val source = Files.readString(Path.of(s"bench/imaging/$name.fixed"))
    expected :: modes.map { mode =>
      val exe = Backend.ship(ir(name, source, mode), dir.resolve(s"$name-$mode"), true, true)
        .fold(d => fail(d.message), identity)
      val (code, out, err) = Native.exec(Seq(exe.toAbsolutePath.toString), stdin, exe, Map("FIXED_RT_STATS" -> "1"))
      val counts = Native.counters(String(err, "UTF-8"))
      assertEquals(code, 0, s"$mode: ${String(err, "UTF-8")}")
      assertEquals(counts.get("allocs"), counts.get("frees"), s"$mode: leak")
      assertEquals(counts.get("reuse_test_fail"), Some(shared), s"$mode: an array was copied")
      val got = String(out, "UTF-8").trim.toDouble
      assert((got - expected).abs <= 1e-9 * expected.abs, s"$mode: $got, C $expected")
      got
    }

  test("beer_lambert: raw u16 counts to line integrals"):
    val counts = List(1, 255, 256, 4096, 32767, 65535).flatMap(c => List((c & 255).toByte, (c >> 8).toByte))
    results("beer_lambert", counts.toArray)

  test("filter_chain: Gaussian, Sobel and histogram equalisation"):
    results("filter_chain", "48\n".getBytes)

  test("phantom_fbp: the reconstruction is near the phantom"):
    val errors = results("phantom_fbp", "64\n".getBytes, shared = 1)
    assert(errors.forall(_ < 0.1), errors)
