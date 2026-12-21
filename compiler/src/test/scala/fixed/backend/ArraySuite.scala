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

  test("an array of an element it does not hold is B005"):
    val src = header + "fn names(n: u64) -> is RandomAccess of (String, u64) + Updating of (String, u64) = " +
      "Updating.tabulate(n, (i) -> i.show())\n\nfn main() -> () with Console =\n" +
      "    Console.printLine(names(2).size().show())\n"
    val ds = lowered("array_string", src).fold(identity, _ => fail("lowered"))
    assert(ds.exists(d => d.code == DiagCode.B005 && d.message.contains("`Array of String` is not supported yet")), ds)
