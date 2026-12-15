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
      assertEquals(ops("again").take(1), List("fx_dup"), s"$m: shared before the match")
      assert(ops("again").contains("fx_drop_moved 2"), s"$m: shared: the count test duplicates the tail")
      assert(!"@fx_(?:dup|drop)\\(ptr @".r.findFirstIn(code).isDefined, s"$m: a count operation on a static object")
    }
