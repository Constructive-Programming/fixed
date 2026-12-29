package fixed.backend

/** Runs of `fip` programs under the checked runtime (`spec/memory_management.md` §18): the borrowing copy of a `fip fn`
  * and the closures around it.
  */
class FipRunSuite extends munit.FunSuite, EmitHarness:

  /** Item 72's review: a closure's exclusive entry does not own the closure, which a call through it may share. */
  test("a closure that consumes a capture, called twice, finds it shared each time"):
    val src = Native.listData + Native.first + "rec fn sum(xs: L) -> u64 with Overflow =\n    match xs:\n" +
      "        L.C(h, t) => h + sum(t)\n        L.E => 0\n\n" +
      "rec fn inc(xs: L) -> L with Overflow =\n    match xs:\n" +
      "        L.E => L.E\n        L.C(h, t) => L.C(h + 1, inc(t))\n\n" +
      "fn app(f: L -> u64, n: u64) -> u64 = f(L.C(n, L.E))\n\nfn main() -> () with Console + Overflow =\n" +
      "    let l = L.C(1, L.C(2, L.E))\n    let k = (x: L) -> sum(inc(l)) + first(x)\n" +
      "    Console.printLine(app(k, 10).show())\n    Console.printLine(app(k, 20).show())\n" +
      "    Console.printLine(sum(l).show())\n"
    val _ = check("closure_capture_twice", src, "15\n25\n3\n")

  test("a value a caller keeps goes to the fip fn's borrowing copy with no dup; its last use to the owning body"):
    val src = Native.listData + "rec fn sz(xs: L) -> u64 with Overflow =\n    match xs:\n        L.E => 0\n" +
      "        L.C(h, t) => h + sz(t)\n\nfip fn g(xs: L) -> u64 with Overflow = sz(xs)\n\n" + Native.bump +
      "fn main() -> () with Console + Overflow =\n    let l = bump(L.C(1, L.C(2, L.E)))\n" +
      "    Console.printLine((g(l) + g(l)).show())\n"
    val counts = check("fip_lend", src, "8\n")
    assertEquals(counts(Mode.Default)("dups"), 0L, "no dup at either call")

  /** Item 72b: a function given a part of a value alone gives that field to a `fip fn` as its own. */
  test("a field of a value held alone reaches a fip fn that reuses it, in every mode, the checked runtime silent"):
    val src = Native.listData + Native.first + "rec fn inc(xs: L) -> L with Overflow =\n    match xs:\n" +
      "        L.E => L.E\n        L.C(h, t) => L.C(h + 1, inc(t))\n\nfip " + Native.bump +
      "fn tl(xs: L) -> L with Overflow =\n    match xs:\n        L.C(_, t) => bump(t)\n        L.E => L.E\n\n" +
      "fn main() -> () with Console + Overflow =\n    Console.printLine(first(tl(inc(L.C(1, L.C(5, L.E))))).show())\n"
    val _ = check("field_to_fip", src, "7\n")

  /** Item 72c: the part passes on whole through functions that are not `fip`. */
  test("a value held alone reaches a fip fn through two functions that pass its part on, the checked runtime silent"):
    val src = Native.listData + Native.first + "rec fn inc(xs: L) -> L with Overflow =\n    match xs:\n" +
      "        L.E => L.E\n        L.C(h, t) => L.C(h + 1, inc(t))\n\nfip " + Native.bump +
      "fn tl(xs: L) -> L with Overflow =\n    match xs:\n        L.C(_, t) => bump(t)\n        L.E => L.E\n\n" +
      "fn tl2(xs: L) -> L with Overflow = tl(xs)\n\nfn tl3(xs: L) -> L with Overflow = tl2(xs)\n\n" +
      "fn main() -> () with Console + Overflow =\n    Console.printLine(first(tl3(inc(L.C(1, L.C(5, L.E))))).show())\n"
    val _ = check("part_through_two", src, "7\n")
