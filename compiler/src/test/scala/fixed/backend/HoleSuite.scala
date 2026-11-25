package fixed.backend

import java.nio.file.{Files, Path}

/** Holes (`spec/memory_management.md` §7.1) in the code their builders emit. */
class HoleSuite extends munit.FunSuite, EmitHarness:

  /** F6 and decision 15, in `modes/hole_aborts`: the loops of a list's `unfold` and `map` write each
    * cell into the hole of the one before, and a `map` loop can reuse its cells in place; the
    * builder of a tree, its `unfold` with the step inlined ([[Fusion]]) and its `map`, allocates the
    * node (or takes its reuse token) before it calls itself for a child, and fills a hole after.
    */
  test("a list's unfold and map build front to back; a tree's unfold and map build the node first"):
    val src = Files.readString(Path.of("compiler", "src", "test", "fixed", "modes", "hole_aborts.fixed"))
    modes.foreach { m =>
      val fns = Native.definitions(ir("hole_aborts", src, m)).map((n, d) => n -> d._2)
      val loops = (k: String) => fns.filter((n, _) => n.contains(k)).values
      List("mapLoop", "unfoldLoop").foreach(k =>
        assert(loops(k).nonEmpty && loops(k).forall(_.contains("@fx_fill(")), k)
      )
      assert(loops("mapLoop").exists(_.contains("@fx_reuse")), s"$m: no map reuses its cells in place")
      val tree = (n: String) => n.startsWith("@\"fx_u_fused.") || n.contains("Tree of ") && n.contains(".map[")
      val builders = fns.filter((n, f) => tree(n) && f.contains(s"call ptr $n("))
      List("fused.", ".map[").foreach(k => assert(builders.keys.exists(_.contains(k)), s"$m: no $k: ${fns.keys}"))
      builders.foreach { (n, f) =>
        val (node, self) = ("@fx_alloc".r.findFirstMatchIn(f).fold(-1)(_.start), s"call ptr $n(")
        assert(node >= 0 && node < f.indexOf(self) && f.lastIndexOf("@fx_fill(") > f.lastIndexOf(self), n)
      }
    }
