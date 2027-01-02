package fixed.backend

import java.nio.file.{Files, Path}

/** The imaging benchmarks (`bench/programs/arrays`, `docs/plans/phase-5.1-numeric-arrays.md` §6) on small inputs: in each build
  * mode a program prints what its C twin prints, within 1e-9 of it, frees what it allocates and copies no array.
  */
class ImagingSuite extends munit.FunSuite, EmitHarness:
  override val munitTimeout = scala.concurrent.duration.Duration(300, "s")

  /** The result of `bench/programs/arrays/<name>` on `stdin`, and the C twin's. A failed reuse test is an array copied: a `Raster` or a
    * `Volume` is its words (Rule CM3.9), so none has a cell to ask for.
    */
  private def results(name: String, stdin: Array[Byte]): List[Double] =
    Files.createDirectories(dir)
    val twin = dir.resolve(s"$name-c").toAbsolutePath
    val cc = List("clang", "-O2", "-std=c11", "-o", twin.toString, s"bench/programs/arrays/$name.c", "-lm")
    assertEquals(ProcessBuilder(cc*).inheritIO().start().waitFor(), 0)
    val (_, want, _) = Native.exec(Seq(twin.toString), stdin, twin, Map.empty)
    val expected = String(want, "UTF-8").trim.toDouble
    val source = Files.readString(Path.of(s"bench/programs/arrays/$name.fixed"))
    expected :: modes.map { mode =>
      val exe = Backend.ship(ir(name, source, mode), dir.resolve(s"$name-$mode"), true, true)
        .fold(d => fail(d.message), identity)
      val (code, out, err) = Native.exec(Seq(exe.toAbsolutePath.toString), stdin, exe, Map("FIXED_RT_STATS" -> "1"))
      val counts = Native.counters(String(err, "UTF-8"))
      assertEquals(code, 0, s"$mode: ${String(err, "UTF-8")}")
      assertEquals(counts.get("allocs"), counts.get("frees"), s"$mode: leak")
      assertEquals(counts.get("reuse_test_fail"), Some(0L), s"$mode: an array was copied")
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
    val text = ir("filter_grid", Files.readString(Path.of("bench/programs/arrays/filter_grid.fixed")), Mode.Default)
    assertEquals("@\"fx_u_(near[^\"]*)".r.findAllMatchIn(text).map(_.group(1)).toSet, Set("near!0,1"))

  test("components: union-find writes and reads one array in the same loop"):
    results("components", "64\n".getBytes)

  /** Without the filter the mean difference from the clean image is above 3000. */
  test("median_filter: an array of its own for each pixel, sorted in place, takes the impulses out"):
    val sums = results("median_filter", "48\n".getBytes)
    assert(sums.forall(_ < 48 * 48 * 500), sums)

  /** The failed reuse tests are of `Raster` cells, two in a round; the program calls no `set`. */
  test("sirt: ten rounds through both projections come near the phantom"):
    val errors = results("sirt", "32\n".getBytes)
    assert(errors.forall(_ < 0.16), errors)

  /** Without the search a corner is about 9 pixels off. The failed reuse tests are of `Raster` cells; a histogram that
    * was copied would add one for a pixel.
    */
  test("registration: six costs in a `par`, given as a closure, find the pose of the other image"):
    val pixels = results("registration", "64\n".getBytes)
    assert(pixels.forall(_ < 1), pixels)

  /** One round leaves an error of 0.13. The failed reuse tests are of `Raster` and `Wave` cells, as many at any size: a
    * butterfly that copied an image would add one, and there are 160 to a transform.
    */
  test("mri_sense: conjugate gradients over eight coils and their Fourier transforms undo a fourfold undersampling"):
    val errors = results("mri_sense", "32\n".getBytes)
    assert(errors.forall(_ < 0.003), errors)

  /** With `check` the program casts each ray with the octree and without it, and prints how many pixels differ. */
  test("octree_cast: the image is that of the caster that visits every sample, to the last bit"):
    assert(results("octree_cast", "32\n".getBytes).forall(_ > 0.01))
    for n <- List(1, 2, 4, 8, 32) do
      assertEquals(results("octree_cast", s"$n\ncheck\n".getBytes).distinct, List(0.0), s"n = $n")

  test("phantom_fbp: the reconstruction is near the phantom"):
    val errors = results("phantom_fbp", "64\n".getBytes)
    assert(errors.forall(_ < 0.1), errors)

  /** The two failed reuse tests are of `Volume` cells; the program calls no `set`, the one member that copies an array. */
  test("phantom_cone: the reconstruction of the volume is near the phantom"):
    val errors = results("phantom_cone", "24\n".getBytes)
    assert(errors.forall(_ < 0.12), errors)

  test("ship --cpu=native: the reconstruction is the same to the last bit"):
    val source = Files.readString(Path.of("bench/programs/arrays/phantom_fbp.fixed"))
    val printed = List(None, Some("native")).map { cpu =>
      val exe = dir.resolve(s"fbp-cpu-${cpu.getOrElse("default")}")
      val built = Backend.ship(ir("phantom_fbp", source, Mode.Default), exe, cpu = cpu)
      val file = built.fold(d => fail(d.message), identity).toAbsolutePath
      val (code, out, err) = Native.exec(Seq(file.toString), "64\n".getBytes, file, Map.empty)
      assertEquals(code, 0, String(err, "UTF-8"))
      String(out, "UTF-8")
    }
    assertEquals(printed(1), printed(0))

  /** Air outside the head is black, the skull bright. */
  test("phantom_fbp, filter_chain and phantom_cone write their image as PGM"):
    val images = List("phantom_fbp", "filter_chain", "phantom_cone").map { name =>
      val exe = Backend.ship(
        ir(name, Files.readString(Path.of(s"bench/programs/arrays/$name.fixed")), Mode.Default),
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
    for head <- List(images.head, images(2)) do assert(head(0) < 30 && head.max > 200, head.toList)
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

  /** The input has the data set's shape and nearly its geometry, but holds a ball of radius 8 mm and value 1, whose line
    * integrals are the chords `2 √(r² - t²)`. The ball is off the centre on each axis, so that a turned volume fails.
    * The failed reuse tests are of `Vec` cells, 25 for each place of the source and one more.
    */
  test("walnut_fdk: projections of the data set's shape give back their ball"):
    type Vec = List[Double]
    def plus(a: Vec, b: Vec, t: Double) = a.lazyZip(b).map(_ + _ * t)
    def dot(a: Vec, b: Vec) = a.lazyZip(b).map(_ * _).sum
    val (r, ball) = (8.0, List(4.0, -3.0, 5.0))
    val bytes = java.nio.ByteBuffer.allocate((120 * (12 + 243 * 192) + 100 * 100 * 100) * 4)
      .order(java.nio.ByteOrder.LITTLE_ENDIAN)
    val places = List.tabulate(120) { k =>
      val (c, s) = (math.cos(k * math.Pi / 60), math.sin(k * math.Pi / 60))
      List(List(66 * s, -66 * c, -1), List(-133 * s, 133 * c, 0), List(0.6 * c, 0.6 * s, 0), List(0.0, 0.0, 0.6))
    }
    for p <- places; v <- p; x <- v do bytes.putFloat(x.toFloat)
    for case List(source, middle, right, down) <- places; j <- 0 until 243 do
      val row = plus(plus(middle, down, j - 121), source, -1)
      val away = plus(ball, source, -1)
      for i <- 0 until 192 do
        val ray = plus(row, right, i - 95.5)
        val along = dot(away, ray)
        bytes.putFloat((2 * math.sqrt((r * r - dot(away, away) + along * along / dot(ray, ray)).max(0))).toFloat)
    def cell(i: Int) = (i - 49.5) * 0.4
    for z <- 0 until 100; y <- 0 until 100; x <- 0 until 100 do
      val d = plus(List(cell(x), cell(y), cell(z)), ball, -1)
      bytes.putFloat(if dot(d, d) <= r * r then 1f else 0f)
    val decibels = results("walnut_fdk", bytes.array)
    assert(decibels.forall(_ > 20), decibels)
