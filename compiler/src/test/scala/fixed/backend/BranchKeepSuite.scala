package fixed.backend

/** A keep inside one branch of an `if` or a guard ends with the branch (`Demands.forward`): the
  * value is exclusive after it, and the test build's `FX_CHECK_EXCL` verifies `rc` is 1 at each
  * reuse taken without a test. An ascribed argument is owned as the plain one.
  */
class BranchKeepSuite extends munit.FunSuite, EmitHarness:

  /** `holds(xs)` keeps `xs` in a box it drops before returning, so `bump(xs)` after the `if` or the
    * guard reuses `xs`'s cell without a test. A counted result (`b`) may hold what its branch kept,
    * so after it `bump` copies and `b` keeps the old head. A guard that aborts with `xs` hands it to
    * the clause: a fresh list is reused there, `d`, which `main` still holds, is copied.
    */
  test("a keep inside one branch of an if or a guard does not outlive the branch"):
    val src = Native.list + "data Box:\n    B(l: L)\n\n" +
      "fn holds(xs: L) -> bool =\n    match Box.B(xs):\n        Box.B(L.C(h, _)) => h > 0\n        _ => false\n\n" +
      "fn viaIf(xs: L, c: bool) -> u64 with Overflow =\n    let ok = if c: holds(xs) else: false\n" +
      "    let ys = bump(xs)\n    if ok: first(ys) else: 0\n\n" +
      "fn viaGuard(xs: L) -> u64 with Overflow =\n    match xs:\n" +
      "        L.C(_, _) if holds(xs) => first(bump(xs))\n        _ => 0\n\n" +
      "fn kept(xs: L, c: bool) -> u64 with Overflow =\n    let b = if c: Box.B(xs) else: Box.B(L.E)\n" +
      "    let ys = bump(xs)\n    match b:\n        Box.B(zs) => first(zs) * 100 + first(ys)\n\n" +
      "fn aborts(xs: L, c: bool) -> u64 with Overflow + Fail of L =\n    match xs:\n" +
      "        L.C(_, _) if c && Fail.fail(xs) => first(bump(xs))\n        _ => first(bump(xs)) + 100\n\n" +
      "fn viaFail(xs: L, c: bool) -> u64 with Overflow =\n    handle aborts(xs, c):\n" +
      "        Fail.fail(p) => first(bump(p)) * 10\n        return(v) => v\n\n" +
      "fn main() -> () with Console + Overflow =\n    Console.printLine(viaIf(L.C(5, L.E), true).show())\n" +
      "    Console.printLine(viaGuard(L.C(7, L.E)).show())\n    Console.printLine(kept(L.C(3, L.E), true).show())\n" +
      "    let d = L.C(4, L.E)\n    Console.printLine(viaFail(d, true).show())\n" +
      "    Console.printLine(viaFail(d, false).show())\n    Console.printLine(first(d).show())\n" +
      "    Console.printLine(viaFail(L.C(2, L.E), true).show())\n" +
      "    Console.printLine(viaFail(L.C(9, L.E), false).show())\n"
    val out = "6\n8\n304\n50\n105\n4\n30\n110\n"
    val counts = unshown(check("keep_in_branch", src, out, in = modes ++ cellModes), out.count(_.isDigit))
    val sites = (m: Mode) => List("reuse_excl", "reuse_test_pass", "reuse_test_fail").map(counts(m)(_))
    assertEquals(sites(cellDefault), List(3L, 1L, 3L), "viaIf's, viaGuard's and a fresh list's untested")
    assertEquals(sites(cellPlain), List(0L, 4L, 3L), "--no-specialise: every reuse tested")

  test("an argument ascribed once or twice is counted as the plain one (Rule 5.11)"):
    val src = Native.list + "fn both(a: L, b: L) -> u64 with Overflow = first(bump(a)) + first(b)\n\n" +
      "fn main() -> () with Console + Overflow =\n    let a = L.C(1, L.C(2, L.E))\n" +
      "    Console.printLine(first(bump(a is L)).show())\n    let b = L.C(5, L.E)\n" +
      "    Console.printLine(both(b is L, b is L).show())\n    let c = L.C(7, L.E)\n" +
      "    Console.printLine(both(c is L, c).show())\n    Console.printLine(first(c).show())\n"
    val ascribed = check("ascribed_args", src, "2\n11\n15\n7\n")
    val plain = check("plain_args", src.replace(" is L", ""), "2\n11\n15\n7\n")
    val ops = (c: Map[Mode, Map[String, Long]]) => c.view.mapValues(_.removed("wall_ns").removed("peak_rss_kb")).toMap
    assertEquals(ops(ascribed), ops(plain))
