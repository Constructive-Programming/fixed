package fixed.backend

import java.nio.file.Path

/** Values whose layout their type's witness decides, built and run in every mode: the witness family
  * `imm1` to `imm8` and `ref` (`spec/compilation_model.md` Rule CM4.1), and instances of
  * parameterised types that cross between clones and baseline versions ([[Accessors]], Rule CM3.7).
  */
class WidthSuite extends munit.FunSuite, EmitHarness:

  /** `modes/param_imm_loop` at a clone budget of 2 too, and `modes/param_imm_generic` at 16, where
    * clones and baseline versions meet the same instances of parameterised types: one layout
    * everywhere ([[Accessors]]). The loop allocates its printed line only: its 100,000 steps' tuples
    * and `Maybe`s are immediates in every mode, also where its baseline versions run (witness calls).
    * At 16, `unnest` and `isJust` run as a clone at one call site and as the baseline version at
    * another, on values the other built.
    */
  test("a parameterised immediate crosses between clones and baseline versions with one layout (Rule CM3.7)"):
    val (tight, mixed) = (Mode(budget = 2), Mode(budget = 16))
    val read = (n: String, ext: String) =>
      java.nio.file.Files.readString(Path.of("compiler", "src", "test", "fixed", "modes", s"$n.$ext"))
    val loop =
      check("param_imm_loop", read("param_imm_loop", "fixed"), read("param_imm_loop", "expected"), in = modes :+ tight)
    (modes :+ tight).foreach(m => assertEquals((loop(m)("allocs"), loop(m)("frame_allocs")), (1L, 0L), m))
    assertEquals(loop(Mode.Default)("wops"), 0L)
    List(Mode.NoSpecialise, tight).foreach(m => assert(loop(m)("wops") > 0, s"$m: no baseline version ran"))
    val generic = read("param_imm_generic", "fixed")
    val _ = check("param_imm_generic", generic, read("param_imm_generic", "expected"), in = List(tight, mixed))
    val defined = Native.definitions(ir("param_imm_generic", generic, mixed)).keySet
    List("unnest", "unnest[i8,f32]", "isJust", "isJust[u8]").foreach(f =>
      assert(defined(s"@\"fx_u_$f\""), s"$f: ${defined.toList.sorted}")
    )

  test("one baseline version of a generic function runs at String and at i8, freeing every String (Rule CM3.1)"):
    val src = BaselineSuite.generic
    val counts = check("generic", src, "cd\n-100\nxy-7\n")
    assertEquals(counts(Mode.Default).getOrElse("wops", 0L), 0L)
    assert(counts(Mode.NoSpecialise)("wops") > 0, counts)
    val plain = ir("generic", src, Mode.NoSpecialise)
    assert(plain.contains("call i64 @\"fx_u_last\"(ptr @fx_w_ref,"), plain)
    assert(plain.contains("call i64 @\"fx_u_last\"(ptr @fx_w_imm1,"), plain)
