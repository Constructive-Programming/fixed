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

  test("filter_grid: the same filters over a `Grid`, no pixel's neighbour with an overflow check (Rule S4.16.f)"):
    results("filter_grid", "48\n".getBytes)
    val text = ir("filter_grid", Files.readString(Path.of("bench/imaging/filter_grid.fixed")), Mode.Default)
    assertEquals("@\"fx_u_(near[^\"]*)".r.findAllMatchIn(text).map(_.group(1)).toSet, Set("near!0,1"))

  test("components: union-find writes and reads one array in the same loop"):
    results("components", "64\n".getBytes)

  test("phantom_fbp: the reconstruction is near the phantom"):
    val errors = results("phantom_fbp", "64\n".getBytes, shared = 1)
    assert(errors.forall(_ < 0.1), errors)

  /** Air outside the head is black, the skull bright. */
  test("phantom_fbp and filter_chain write their image as PGM"):
    val images = List("phantom_fbp", "filter_chain").map { name =>
      val exe = Backend.ship(
        ir(name, Files.readString(Path.of(s"bench/imaging/$name.fixed")), Mode.Default),
        dir.resolve(s"$name-pgm"),
        true,
        true
      ).fold(d => fail(d.message), identity)
      val (code, out, err) = Native.exec(Seq(exe.toAbsolutePath.toString), "64\npgm\n".getBytes, exe, Map.empty)
      assertEquals(code, 0, String(err, "UTF-8"))
      val header = "P5\n64 64\n255\n".getBytes
      assertEquals(out.take(header.length).toList, header.toList, name)
      val pixels = out.drop(header.length).map(_ & 255)
      assertEquals(pixels.length, 64 * 64, name)
      pixels
    }
    assert(images.head(0) < 30 && images.head.max > 200, images.head.toList)
    assertEquals(images(1).max, 255)

  /** The input has the data set's shape, but holds a disc of radius 0.1 m and value 1, whose line integrals are the
    * chords `2 √(r² - t²)`. The disc is off the centre, 2 cm down the rows, so that a turned image fails.
    */
  test("lodopab_fbp: a sinogram of the data set's shape gives back its disc"):
    val (r, off, half) = (0.1, 0.02, 0.13)
    def centre(i: Int, n: Int, half: Double) = (i + 0.5) * 2 * half / n - half
    val bytes = java.nio.ByteBuffer.allocate((1000 * 513 + 362 * 362) * 4).order(java.nio.ByteOrder.LITTLE_ENDIAN)
    for k <- 0 until 1000; d <- 0 until 513 do
      val t = centre(d, 513, half * math.sqrt(2)) - off * math.cos((k + 0.5) * math.Pi / 1000)
      bytes.putFloat((2 * math.sqrt((r * r - t * t).max(0))).toFloat)
    for row <- 0 until 362; col <- 0 until 362 do
      bytes.putFloat(if math.hypot(centre(row, 362, half) - off, centre(col, 362, half)) <= r then 1f else 0f)
    val decibels = results("lodopab_fbp", bytes.array)
    assert(decibels.forall(_ > 25), decibels)
