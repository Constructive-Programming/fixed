package fixed.backend

import java.nio.file.{Files, Path}

/** Rules PR6.1.a and PR3.2.a of `spec/memory_management.md` on `modes/fip_moves`. */
class MoveSuite extends munit.FunSuite, EmitHarness:

  /** Reused (`bump`, the tail: mask 2) or freed (the fold, both subtrees: mask 5); `again` holds it shared. */
  test("a cell a match takes apart moves its fields where it is unique; a static value is not counted"):
    val src = Files.readString(Path.of("compiler", "src", "test", "fixed", "modes", "fip_moves.fixed"))
    modes.foreach { m =>
      val code = ir("fip_moves", src, m)
      val fns = Native.definitions(code)
      val body = (f: String) => fns.collectFirst { case (n, d) if n.startsWith(s"@\"fx_u_$f") => d._2 }.get
      val ops = (f: String) =>
        "@(fx_(?:dup|drop|drop_moved|reuse_excl_moved|reuse_moved|reuse_excl|reuse))\\(ptr %[^,)]+(?:, i32 (\\d+))?".r
          .findAllMatchIn(body(f)).map(x => Option(x.group(2)).fold(x.group(1))(n => s"${x.group(1)} $n")).toList
      assertEquals(ops("bump"), List("fx_drop_moved 0", "fx_reuse_excl_moved 2"), s"$m: reused in place")
      assertEquals(ops("T.fold[u64]"), List("fx_drop_moved 0", "fx_drop_moved 5"), s"$m: freed, both subtrees moved")
      assertEquals(ops("again"), List("fx_drop"), s"$m: the match borrows a scrutinee live after it")
      assert(!"@fx_(?:dup|drop)\\(ptr @".r.findFirstIn(code).isDefined, s"$m: a count operation on a static object")
    }

  /** A call on a field of a value live after it does not make a callee borrow that keeps parts of it (Rule PR8.2):
    * `cat` goes on moving each head into its result and freeing each cell as it goes, with no `dup`. A callee that only
    * reads it, `len`, borrows it, and the caller counts nothing for the field (Rule PR5.4.b).
    */
  test("a callee that consumes stays owned where only the owner of its argument lives on"):
    val src = "use std.io.Console\n\ndata S:\n    SE\n    SC(h: String, t: S)\n\ndata Z:\n    ZE\n" +
      "    ZC(h: String, n: u64, t: Z)\n\nfn cat(xs: S, n: u64) -> Z =\n    match xs:\n" +
      "        S.SC(h, t) => Z.ZC(h, n, cat(t, n))\n        S.SE => Z.ZE\n\n" +
      "fn len(xs: S) -> u64 with Overflow =\n    match xs:\n        S.SC(_, t) => 1 + len(t)\n        S.SE => 0\n\n" +
      "fn size(z: Z) -> u64 with Overflow =\n    match z:\n        Z.ZC(_, n, t) => n + size(t)\n        Z.ZE => 0\n\n" +
      "fn tailThenAll(xs: S) -> u64 with Overflow =\n    match xs:\n" +
      "        S.SC(_, t) => len(t) + size(cat(t, 2)) + size(cat(xs, 3))\n        S.SE => 0\n\n" +
      "fn main() -> () with Console + Overflow =\n    Console.printLine(tailThenAll(S.SC(\"a\".concat(\"b\"), S.SE)).show())\n"
    val _ = check("cat", src, "3\n")
    modes.foreach { m =>
      val fns = Native.definitions(ir("cat", src, m))
      val List(cat, len) =
        List("cat", "len").map(f => fns.collectFirst { case (n, d) if n == s"@\"fx_u_$f\"" => d._2 }.get): @unchecked
      assert(!len.contains("@fx_d"), s"$m: $len")
      assert(!cat.contains("@fx_dup("), s"$m: $cat")
      assert(cat.contains("@fx_drop_moved("), s"$m: $cat")
    }

  /** A field used while its cell lives on is not moved, but borrowed from it (Rule PR5.4.b): `both` reads the tail and
    * then uses the whole list, so no end names the tail, and it has no `dup`.
    */
  test("a field used before its cell ends is borrowed from it"):
    val src = "use std.io.Console\n\ndata L:\n    E\n    C(h: u64, t: L)\n\n" +
      "fn sum(xs: L) -> u64 with Overflow =\n    match xs:\n        L.C(h, t) => h + sum(t)\n        L.E => 0\n\n" +
      "fn both(xs: L) -> u64 with Overflow =\n    match xs:\n        L.C(_, t) => sum(t) + sum(xs)\n" +
      "        L.E => 0\n\nfn main() -> () with Console + Overflow =\n" +
      "    Console.printLine(both(L.C(1, L.C(2, L.E))).show())\n"
    val _ = check("both", src, "5\n")
    modes.foreach { m =>
      val both =
        Native.definitions(ir("both", src, m)).collectFirst { case (n, d) if n == "@\"fx_u_both\"" => d._2 }.get
      assert(!both.contains("@fx_dup("), s"$m: $both")
      assert(!"_moved\\(ptr %[^,]+, i32 [1-9]".r.findFirstIn(both).isDefined, s"$m: $both")
    }
