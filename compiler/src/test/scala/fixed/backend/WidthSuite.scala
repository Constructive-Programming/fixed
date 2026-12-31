package fixed.backend

import java.nio.file.Path

/** Values laid out by their type's witness (Rules CM4.1, CM3.7, [[Accessors]]), run in every mode. */
class WidthSuite extends munit.FunSuite, EmitHarness:

  private def read(n: String, ext: String) =
    java.nio.file.Files.readString(Path.of("compiler", "src", "test", "fixed", "modes", s"$n.$ext"))

  /** `modes/param_imm_loop` at a clone budget of 2 too, and `modes/param_imm_generic` at 16, where
    * clones and baseline versions meet the same instances of parameterised types: one layout
    * everywhere ([[Accessors]]). The loop allocates its printed line only: its 100,000 steps' tuples
    * and `Maybe`s are immediates in every mode, also where its baseline versions run, and no `dup`
    * or `drop` of an immediate calls its witness (`EmitLLVM.count` tests its `kind`).
    * At 4, `isJust` runs as a clone at one call site and as the baseline version at another, and
    * the clone of `unnest` meets values that baseline versions built.
    */
  test("a parameterised immediate crosses between clones and baseline versions with one layout (Rule CM3.7)"):
    val (tight, mixed) = (Mode(budget = 2), Mode(budget = 4))
    val loop =
      check("param_imm_loop", read("param_imm_loop", "fixed"), read("param_imm_loop", "expected"), in = modes :+ tight)
    (modes :+ tight).foreach(m => assertEquals((loop(m)("allocs"), loop(m)("frame_allocs")), (1L, 0L), m))
    (modes :+ tight).foreach(m => assertEquals(loop(m)("wops"), 0L, s"$m: an immediate's witness was called"))
    List(Mode.NoSpecialise, tight).foreach { m =>
      val code = ir("param_imm_loop", read("param_imm_loop", "fixed"), m)
      assert(code.contains("define internal i64 @\"fx_u_bump\"(ptr %w.A"), s"$m: no baseline version of bump")
      assert(code.contains("label %wref."), s"$m: no witness dup or drop, tested by kind, in the baseline versions")
    }
    val generic = read("param_imm_generic", "fixed")
    val _ = check("param_imm_generic", generic, read("param_imm_generic", "expected"), in = List(tight, mixed))
    val defined = Native.definitions(ir("param_imm_generic", generic, mixed)).keySet
    List("unnest[i8,f32]", "isJust", "isJust[i64]").foreach(f =>
      assert(defined(s"@\"fx_u_$f\""), s"$f: ${defined.toList.sorted}")
    )

  /** A reference's `dup` and `drop` through its witness are still called; an immediate's: above. */
  test("one baseline version of a generic function runs at String and at i8, freeing every String (Rule CM3.1)"):
    val src = BaselineSuite.generic
    val counts = check("generic", src, "cd\n-100\nxy-7\n")
    assertEquals(counts(Mode.Default).getOrElse("wops", 0L), 0L)
    assert(counts(Mode.NoSpecialise)("wops") > 0, counts)
    val plain = ir("generic", src, Mode.NoSpecialise)
    assert(plain.contains("call i64 @\"fx_u_last\"(ptr @fx_w_ref,"), plain)
    assert(plain.contains("call i64 @\"fx_u_last\"(ptr @fx_w_imm1,"), plain)

  /** `modes/poly_recursion`'s `leaves` binds `(a, a)`, an open instance its baseline version never
    * reads: it is not built ([[ScalarReplace]]), so `leaves`' 6 calls allocate nothing.
    */
  test("an open instance that is only read is not built (Rule MM3.4)"):
    val counts = check("poly_recursion", read("poly_recursion", "fixed"), read("poly_recursion", "expected"))

    /** The same four heap and 23 frame allocations occur with the unused pair removed. */
    List(Mode.Default, Mode.NoSpecialise).foreach { mode =>
      assertEquals((counts(mode)("allocs"), counts(mode)("frame_allocs")), (4L, 23L), mode)
    }

  /** `modes/param_imm_reuse`: the baseline `swap` reuses its argument's cell after an `rc == 1`
    * test at `(String, u64)`, 4 times, and takes no token at `(u8, u8)`, an immediate (where it
    * would, the checked build stops and valgrind reports a read at the immediate's bits); by
    * default the clones rebuild nothing in place. That is with records as cells: a flat pair has no
    * cell to reuse.
    */
  test("an open instance's cell is reused where its witness says cell, and no token is taken from an immediate"):
    val celled = (modes :+ Mode(budget = 2)).map(_.copy(flat = false))
    val counts = unshown(
      check(
        "param_imm_reuse",
        read("param_imm_reuse", "fixed"),
        read("param_imm_reuse", "expected"),
        in = modes ++ celled
      ),
      8
    )
    val sites = (m: Mode) => List("allocs", "reuse_excl", "reuse_test_pass", "reuse_test_fail").map(counts(m)(_))
    modes.foreach(m => assertEquals(sites(m), List(8L, 0L, 0L, 0L), m))
    assertEquals(sites(celled(0)), List(9L, 0L, 0L, 0L))
    celled.tail.foreach(m => assertEquals(sites(m), List(10L, 0L, 4L, 0L), m))
