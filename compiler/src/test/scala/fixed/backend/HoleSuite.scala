package fixed.backend

import java.nio.file.{Files, Path}

import scala.util.matching.Regex

/** Holes (`spec/memory_management.md` §7.1) in the code their builders emit. */
class HoleSuite extends munit.FunSuite, EmitHarness:

  /** F6 and decision 15, in `modes/hole_aborts`: the loops of a list's `unfold` and `map` write each
    * cell into the hole of the one before, and a `map` loop can reuse its cells in place; the
    * builder of a tree, its `unfold` with the step inlined ([[Fusion]]) and its `map`, allocates the
    * node (or takes its reuse token) before it calls itself for a child, and fills a hole with the
    * child after. A fill is `fx_fill`, or a plain store where the builder cannot abort.
    */
  test("a list's unfold and map build front to back; a tree's unfold and map build the node first"):
    modes.foreach { m =>
      val fns = definitions("hole_aborts", m)
      val loops = (k: String) => fns.filter((n, _) => n.contains(k)).values
      List("mapLoop", "unfoldLoop").foreach(k =>
        assert(loops(k).nonEmpty && loops(k).forall(fills(raw"%cell\.\d+").findFirstIn(_).nonEmpty), k)
      )
      assert(loops("mapLoop").exists(_.contains("@fx_reuse")), s"$m: no map reuses its cells in place")
      val tree = (n: String) => n.startsWith("@\"fx_u_fused.") || n.contains("Tree of ") && n.contains(".map[")
      val builders = fns.filter((n, f) => tree(n) && f.contains(s"call ptr $n("))
      List("fused.", ".map[").foreach(k => assert(builders.keys.exists(_.contains(k)), s"$m: no $k: ${fns.keys}"))
      builders.foreach { (n, f) =>
        val (node, self) = ("@fx_(dest_)?alloc".r.findFirstMatchIn(f).fold(-1)(_.start), f.lastIndexOf(s"call ptr $n("))
        val child = f.substring(0, self).split('\n').last.trim.stripSuffix("=").trim
        assert(node >= 0 && node < self && fills(Regex.quote(child)).findFirstIn(f.substring(self)).nonEmpty, n)
      }
    }

  /** The owner's decision of 2026-11-25 (`spec/memory_management.md` §7.1), in `modes/hole_total`,
    * a program that aborts: a builder copied for its step (`Steps`), a list's `map` and its loop
    * and a tree's `map`, writes no hole marker (`fx_hole`) and fills without `fx_fill` exactly
    * where its step cannot abort ([[Aborts.total]]); a step that calls `check`, which performs
    * `Fail`, or `partly`, whose `handle` lets it pass, keeps both, and so does a builder that calls
    * a closure it is passed (its callee unknown). The same for `unfold`: `indices`'s loop, whose
    * step cannot abort, has no marker, and `heap`'s builder, whose step's checked arithmetic
    * aborts to a handler, keeps it. A copy's step is the first `:lambda.N` of its name.
    */
  test("a map whose step cannot abort writes no hole marker; one whose step can keeps it"):
    modes.foreach { m =>
      val fns = definitions("hole_total", m)
      val code = (n: String) => ":(lambda\\.\\d+)".r.findFirstMatchIn(n).map(_.group(1))
      val abortive = List("check", "partly").map(g => s"@\"fx_u_$g\"")
      val aborting = fns.collect {
        case (n, f) if (n.endsWith("@direct\"") || n.endsWith("@explicit\"")) && abortive.exists(f.contains) => n
      }
      val maps = fns.filter((n, _) => n.contains(".map") && code(n).nonEmpty)
      val marked = (f: String) => f.contains("@fx_hole(") || f.contains("@fx_fill(")
      val steps = maps.map((n, f) =>
        (n, abortive.exists(f.contains) || aborting.exists(_.contains(s"_${code(n).get}@")), marked(f))
      )
      steps.foreach((n, aborts, kept) => assertEquals(kept, aborts, s"$m: $n"))
      List("List of", "Tree of").foreach(t => assert(steps.exists((n, a, _) => n.contains(t) && !a), s"$m: $t"))
      assert(steps.exists(_._2), s"$m: no step that aborts: ${maps.keys}")
      val unknown = fns.filter((n, _) => n.contains("List of") && n.contains(".map") && code(n).isEmpty)
      assert(unknown.nonEmpty && unknown.values.forall(marked), s"$m: ${fns.keys}")
      val unfolds = fns.filter((n, _) => n.contains("unfoldLoop") && code(n).nonEmpty)
      assert(unfolds.nonEmpty && !unfolds.values.exists(marked), s"$m: indices's step cannot abort")
      val fused = fns.filter((n, _) => n.startsWith("@\"fx_u_fused.") && !n.contains("#side"))
      assert(fused.nonEmpty && fused.values.forall(marked), s"$m: heap's step overflows under a handler")
    }

  /** A fill of `value` (a pattern): `fx_fill`, or a plain store of its zero-extended slot where the
    * hole holds no marker.
    */
  private def fills(value: String): Regex =
    raw"@fx_fill\(ptr [^,]+, ptr $value\)|= ptrtoint ptr $value to i64\n  store i64 %wd\.\S+, ptr %".r

  private def definitions(name: String, m: Mode): Map[String, String] =
    val src = Files.readString(Path.of("compiler", "src", "test", "fixed", "modes", s"$name.fixed"))
    Native.definitions(ir(name, src, m)).map((n, d) => n -> d._2)
