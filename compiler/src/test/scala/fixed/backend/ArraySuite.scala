package fixed.backend

import fixed.util.DiagCode

/** The built-in packed array (`docs/plans/phase-5.1-numeric-arrays.md` §4.2): `set` writes in place on an array held
  * alone and copies a shared one once; an index past the end aborts with `OutOfBounds` (Rule S4.16.b); an element
  * the array does not hold is `B005`. `modes/array_basic` runs the members in every mode.
  */
class ArraySuite extends munit.FunSuite, EmitHarness:

  private val ramp =
    header + "fn ramp(n: u64) -> is RandomAccess of (u64, u64) + Updating of (u64, u64) = " +
      "Updating.tabulate(n, (i) -> i)\n\n"

  test("set writes in place on an array held alone and copies a shared one once"):
    val src = ramp + "fn main() -> () with Console + OutOfBounds =\n    let xs = ramp(1000)\n" +
      "    let ys = xs.set(1, 9).set(2, 9).set(3, 9)\n    Console.printLine(ys.at(3).show())\n" +
      "    let zs = ys.set(4, 1)\n    Console.printLine(ys.at(4).show())\n    Console.printLine(zs.at(4).show())\n"
    val counts = check("array_share", src, "9\n4\n1\n")
    counts.foreach { (m, c) =>
      assertEquals(c("reuse_test_pass"), 3L, m)
      assertEquals(c("reuse_test_fail"), 1L, m)
    }

  test("Rule S4.16.b: at and set past the end abort with OutOfBounds at the call, status 101"):
    List("at(2).show()", "set(2, 0).at(0).show()").foreach { call =>
      val src = ramp + s"fn main() -> () with Console + OutOfBounds =\n    Console.printLine(ramp(2).$call)\n"
      modes.foreach { mode =>
        val (code, out, err) = run("array_bounds", src, "", mode)
        assertEquals((code, out), (101, ""), s"$mode $call: $err")
        assert(err.contains("fixed: panic: index out of bounds at array_bounds.fixed:6:23"), s"$mode $call: $err")
      }
    }

  /** `total`, `double`, `guarded` and `local` read with no test; `past`, `shadowed`, `sized` and `through` keep it. */
  test("Rule S4.16.e: a read whose index is proved in range has no test"):
    val src = java.nio.file.Files.readString(
      java.nio.file.Path.of("compiler", "src", "test", "fixed", "modes", "array_in_range.fixed")
    )
    val calls = ir("array_in_range", src, Mode.Default).linesIterator.filter(_.contains(" call ")).toList
    val tested = calls.count(_.contains("@fx_array_at_64"))
    val untested = calls.count(_.contains("@fx_array_get_64"))
    assertEquals((untested, tested), (4, 4))

  test("an array of an element it does not hold is B005"):
    val src = header + "fn names(n: u64) -> is RandomAccess of (String, u64) + Updating of (String, u64) = " +
      "Updating.tabulate(n, (i) -> i.show())\n\nfn main() -> () with Console =\n" +
      "    Console.printLine(names(2).size().show())\n"
    val ds = lowered("array_string", src).fold(identity, _ => fail("lowered"))
    assert(ds.exists(d => d.code == DiagCode.B005 && d.message.contains("`Array of String` is not supported yet")), ds)

  test("Console.readAll reads binary standard input as Bytes; LittleEndian reads u16 and f32 at a byte offset"):
    val src = header +
      "fn ramp(n: u64) -> is RandomAccess of (f32, u64) + Updating of (f32, u64) + LittleEndian = " +
      "Updating.tabulate(n, (i) -> i.toF32() * 0.5)\n\n" +
      "fn main() -> () with Console + OutOfBounds =\n    let raw = Console.readAll()\n" +
      "    Console.printLine(raw.size().show())\n    Console.printLine(raw.u16Le(0).show())\n" +
      "    Console.printLine(raw.u16Le(2).show())\n    Console.printLine(raw.u16Le(4).show())\n" +
      "    Console.printLine(raw.f32Le(6).show())\n" +
      "    Console.printLine(boundsOrNone(() -> raw.f32Le(7)).fold((v) -> v.show(), () -> \"out\"))\n" +
      "    Console.printLine(ramp(3).f32Le(8).show())\n"

    /** 258 and 65535 as u16, a newline byte (`readAll` is not line by line), then 1.5 as f32, little-endian. */
    val input = Array(0x02, 0x01, 0xff, 0xff, 0x0a, 0x00, 0x00, 0x00, 0xc0, 0x3f).map(_.toByte)
    modes.foreach { mode =>
      val exe = Backend.ship(ir("bytes_read", src, mode), dir.resolve(s"bytes_read-$mode"), true, true)
        .fold(d => fail(d.message), identity)
      val (code, out, err) = Native.exec(Seq(exe.toAbsolutePath.toString), input, exe, Map("FIXED_RT_STATS" -> "1"))
      assertEquals(
        (code, String(out, "UTF-8")),
        (0, "10\n258\n65535\n10\n1.5\nout\n1.0\n"),
        s"$mode: ${String(err, "UTF-8")}"
      )
      val counts = Native.counters(String(err, "UTF-8"))
      assertEquals(counts.get("allocs"), counts.get("frees"), s"$mode: leak")
    }
