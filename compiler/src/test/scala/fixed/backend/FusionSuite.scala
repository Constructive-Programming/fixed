package fixed.backend

import java.nio.file.Path

/** Fusion (Rule 7.4.b.1) through generic consumers and transformers, whole pipeline. */
class FusionSuite extends munit.FunSuite, EmitHarness:

  /** `modes/fusion_generic`: every site through a generic consumer or transformer, or a chain of
    * transformers, builds no list in either mode, the clones it needs being built with
    * `--no-specialise` too (Rule CM5.5): 11 cells, the strings printed, against 150 unfused. The two
    * refusals add 20 cells in either mode: their lines' strings, the lists of 4 they build
    * (`refused`'s `upto` and `tripled`, `read`'s `upto` and `same`), and each `upto`'s step closure.
    */
  test("generic consumers and transformers, and chains of transformers, build no list (Rule 7.4.b.1)"):
    val path = Path.of("compiler", "src", "test", "fixed", "modes", "fusion_generic")
    val src = java.nio.file.Files.readString(Path.of(s"$path.fixed"))
    val expected = java.nio.file.Files.readString(Path.of(s"$path.expected"))
    val refusals = List("refused(4)", "read(4)")
    val fusedOnly =
      src.linesIterator.filterNot(l => refusals.exists(r => l.contains(s"printLine($r"))).mkString("", "\n", "\n")
    val shown = expected.linesIterator.toList
    val cells = (c: Map[String, Long]) => c("allocs") + c("frame_allocs")
    val all = check("fusion_generic", src, expected, in = modes :+ unfused)
    val only =
      check("fusion_generic_fused", fusedOnly, shown.dropRight(2).mkString("", "\n", "\n"), in = modes :+ unfused)
    modes.foreach(m => assertEquals(cells(only(m)), 11L, m))
    assertEquals(cells(only(unfused)), 150L)
    modes.foreach(m => assertEquals(cells(all(m)) - cells(only(m)), 20L, m))

  test("a fused unfold allocates no list; a list used twice or kept is built (Rule 7.4.b.1)"):
    val upto = "fn upto(n: u64) -> List of u64 =\n    List.unfold(0, (i) ->\n        if i >= n:\n" +
      "            List.Nil\n        else:\n            List.Cons(i, i + 1)\n    )\n\n"
    val src = header + upto + "fn main() -> () with Console + Overflow =\n    let xs = upto(1000)\n" +
      "    Console.printLine((xs.fold(0, (a, x) -> a + x) + xs.fold(0, (a, _) -> a + 1)).show())\n" +
      "    let ys = upto(1000)\n    let s = ys.fold(0, (a, x) -> a + x)\n" +
      "    Console.printLine((if s > 3: ys.length() else: 0).show())\n" +
      "    Console.printLine(upto(1000).fold(0, (a, x) -> a + x).show())\n"

    /** Each list that must exist: 1,000 `Cons` layers its step returns, 1,000 cells and `upto`'s
      * closure, 2,001; the fused third costs nothing; 3 strings. Unfused, the third is built too.
      * By default the layers are frame cells ([[Steps]]): 1,000 a list.
      */
    val counts = check("fusion_counts", src, "500500\n1000\n499500\n", in = modes :+ unfused)
    val cells = (m: Mode) => (counts(m)("allocs") + counts(m)("frame_allocs"), counts(m)("frame_allocs"))
    assertEquals(cells(Mode.Default), (2 * 2001L + 3, 2 * 1000L))
    assertEquals(cells(Mode.NoSpecialise), (2 * 2001L + 3, 0L))
    assertEquals(cells(unfused), (3 * 2001L + 3, 3 * 1000L))
    modes.foreach { m =>
      val loops = Native.definitions(ir("fusion_counts", src, m)).collect {
        case (n, (_, f)) if n.startsWith("@\"fx_u_fused.") => f
      }
      assert(loops.nonEmpty && loops.forall(_.contains(".in, %entry ]")), s"$m: a fused loop that does not jump back")
    }
