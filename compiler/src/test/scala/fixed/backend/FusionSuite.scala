package fixed.backend

import java.nio.file.Path

import fixed.core.{SymbolId, Type}

/** Fusion (Rule 7.4.b.1) through generic consumers and transformers, whole pipeline. */
class FusionSuite extends munit.FunSuite, EmitHarness:

  /** `modes/fusion_generic`: every site through a generic consumer or transformer, or a chain of
    * transformers, builds no list in either mode, the clones it needs being built with
    * `--no-specialise` too (Rule CM5.5): 13 cells, the strings printed and two failures, against 141 unfused. The two
    * refusals add 18 cells in either mode: their lines' strings and the lists of 4 they build
    * (`refused`'s `upto` and `tripled`, `read`'s `upto` and `same`). The 11 unfused cells removed
    * from the former 150, and the two step closures removed from the former 20, are closures that
    * mandatory derived `unfold` specialisation (Rule 7.4.b.2) now passes as explicit captures in
    * every mode.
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
    modes.foreach(m => assertEquals(cells(only(m)), 13L, m))
    assertEquals(cells(only(unfused)), 141L)
    modes.foreach(m => assertEquals(cells(all(m)) - cells(only(m)), 18L, m))

  test("tailOnly treats a variant with a nested recursive field as recursive, not a leaf"):
    val rose = SymbolId(100)
    val list = SymbolId(101)
    val self = Type.TypeRef(rose, Nil)
    val children = Type.TypeRef(list, List(self))
    val fields = List(List(Type.PrimType("u32"), children), Nil)
    assert(!Fusion.leafVariant(fields, self, rose, 0))
    assert(Fusion.leafVariant(fields, self, rose, 1))

  test("a step that reads an array fuses where every read is proved in range, and only there"):
    def program(guard: String) = header +
      s"""type Labels = RandomAccess of (u64, u64) + Updating of (u64, u64)
         |data Path:
         |    First(at: u64)
         |    Up(rest: Path)
         |fn root(parent: is RandomAccess of (u64, u64), i: u64 is within(parent)) -> u64 with OutOfBounds + Diverge =
         |    Path.unfold(i, (c, build) ->
         |        let p = parent.at(c)
         |        if $guard: Path.Up(build(p)) else: Path.First(c)
         |    ).fold((a) -> a, (a) -> a)
         |fn labels(n: u64) -> Labels = Updating.tabulate(n, (i) -> if i == 0: 0 else: i - 1)
         |fn main() -> () with Console + OutOfBounds + Diverge =
         |    let parent = labels(1000)
         |    Console.printLine((if 999 < parent.size(): root(parent, 999) else: 7).show())
         |""".stripMargin
    val cells = List("p < c", "p != c").map { guard =>
      val counts = check(s"fusion_reads_${guard.length}", program(guard), "0\n")
      counts(Mode.Default)("allocs") + counts(Mode.Default)("frame_allocs")
    }
    assert(cells.head < 10 && cells.last >= 1000, cells)

  test("a fused unfold allocates no list; a list used twice or kept is built (Rule 7.4.b.1)"):
    val upto = "fn upto(n: u64) -> List of u64 =\n    List.unfold(0, (i, build) ->\n        if i >= n:\n" +
      "            List.Nil\n        else:\n            List.Cons(i, build(i + 1))\n    )\n\n"
    val src = header + upto + "fn main() -> () with Console + Overflow =\n    let xs = upto(1000)\n" +
      "    Console.printLine((xs.fold(0, (a, x) -> a + x) + xs.fold(0, (a, _) -> a + 1)).show())\n" +
      "    let ys = upto(1000)\n    let s = ys.fold(0, (a, x) -> a + x)\n" +
      "    Console.printLine((if s > 3: ys.size() else: 0).show())\n" +
      "    Console.printLine(upto(1000).fold(0, (a, x) -> a + x).show())\n"

    /** Each list that must exist: 1,000 `Cons` layers its step returns, 1,000 cells and `upto`'s
      * closure, 2,001; the fused third costs nothing; 3 strings. Unfused, the third is built too.
      * By default the layers ([[Steps]]) and the lists ([[Frames]]) are frame cells.
      */
    val counts = check("fusion_counts", src, "500500\n1000\n499500\n", in = modes :+ unfused)
    val cells = (m: Mode) => (counts(m)("allocs") + counts(m)("frame_allocs"), counts(m)("frame_allocs"))
    assertEquals(cells(Mode.Default), (2 * 2000L + 3, 2 * 2000L))
    assertEquals(cells(Mode.NoSpecialise), (2 * 2000L + 3, 0L))
    assertEquals(cells(unfused), (3 * 2000L + 3, 3 * 2000L))
    modes.foreach { m =>
      val loops = Native.definitions(ir("fusion_counts", src, m)).collect {
        case (n, (_, f)) if n.startsWith("@\"fx_u_fused.") => f
      }
      assert(loops.nonEmpty && loops.forall(_.contains(".in, %entry ]")), s"$m: a fused loop that does not jump back")
    }

  test("a step that skips is fused as one that does not; the report says why another is left (Rule 7.4.b.1)"):
    val odd = "(k, build) -> if k == 0: [] else: if k % 2 == 0: build(k - 1) else: List.Cons(k, build(k - 1))"
    val src = header +
      "data Tree:\n    Leaf\n    Node(l: Tree, r: Tree)\n\n" +
      "fn give(b: (u64) -> List of u64, k: u64) -> List of u64 = b(k)\n\n" +
      s"fn skips(n: u64) -> u64 = List.unfold(n, $odd).fold(0, (a, x) -> a.wrappingAdd(x))\n\n" +
      s"fn limited(n: u64) -> u64 = List.unfoldN(n, 99 is u64, [], $odd).fold(0, (a, x) -> a.wrappingAdd(x))\n\n" +
      "fn nats(n: u64) -> u64 =\n    Nat.unfold(n, (k, build) -> if k == 0: Nat.Zero else: if k % 3 == 0: build(k - 1) " +
      "else: Nat.Succ(build(k - 1))).fold(() -> 0, (a) -> a.wrappingAdd(1))\n\n" +
      "fn trees(n: u64) -> u64 =\n    Tree.unfold(n, (k, build) -> if k == 0: Tree.Leaf else: if k % 2 == 0: build(k - 1) " +
      "else: Tree.Node(build(k - 1), build(k - 1))).fold(() -> 1, (l, r) -> l.wrappingAdd(r))\n\n" +
      "fn ends(n: u64) -> u64 =\n    List.unfold(n, (k, build) -> if k == 0: [9] else: List.Cons(k, build(k - 1)))" +
      ".fold(0, (a, x) -> a.wrappingAdd(x))\n\n" +
      "fn passes(n: u64) -> u64 with Diverge =\n    List.unfold(n, (k, build) -> if k == 0: [] else: give(build, k - 1))" +
      ".fold(0, (a, x) -> a.wrappingAdd(x))\n\n" +
      "fn main() -> () with Console + Diverge =\n" +
      List("skips(99)", "limited(10)", "nats(9)", "trees(5)", "ends(3)", "passes(3)")
        .map(c => s"    Console.printLine($c.show())\n").mkString
    val _ = check("fusion_skips", src, "2500\n475\n6\n8\n15\n0\n", in = modes :+ unfused)
    modes.foreach { m =>
      val fns = ir("fusion_skips", src, m).split("\ndefine ").map(f => f.takeWhile(_ != '(') -> f).toMap
      List("skips", "limited", "nats", "trees").foreach(f =>
        assert(fns.exists((n, b) => n.endsWith(s"@\"fx_u_$f\"") && b.contains("@\"fx_u_fused.")), s"$m: $f")
      )
    }
    val unit = fixed.compileCode(src)
    val report = MemoryReport.text(unit, Backend.analyse(unit).fold(ds => fail(s"lowering failed: $ds"), identity))
    List(
      "reason: a branch of the step returns a finished value without `build`",
      "reason: its `unfold` is a call for each level and no loop (`unfolds` says why)",
      "reason: `build` is passed to `give`"
    ).foreach(r => assert(report.contains(r), report))

  test(
    "Rules 7.4.i & 7.4.i.1: unproved unfold is not fused; unfoldN bounds depth, skips step at 0, and fuses when pure"
  ):
    val src = header +
      "data Tree:\n    Leaf\n    Node(l: Tree, r: Tree)\n\n" +
      "fn treeCount(t: Tree) -> u64 with Overflow = t.fold(() -> 1, (l, r) -> l + r)\n\n" +
      "fn listBuilt(n: u64) -> u64 with Overflow =\n" +
      "    let xs = List.unfoldN(n, 0, List.Nil, (i, build) -> List.Cons(i, build(i)))\n" +
      "    xs.fold(0, (a, x) -> a + x) + xs.size()\n\n" +
      "fn listFused(n: u64) -> u64 with Overflow =\n" +
      "    List.unfoldN(n, 1, List.Nil, (i, build) -> List.Cons(i, build(i))).fold(0, (a, x) -> a + x)\n\n" +
      "fn zeroNoStep() -> u64 with Console =\n" +
      "    let xs = List.unfoldN(0, 0, List.Nil, (i, build) ->\n" +
      "        Console.printLine(\"SHOULD_NOT_RUN\")\n" +
      "        List.Cons(i, build(i))\n" +
      "    )\n" +
      "    xs.fold(42, (a, _) -> a)\n\n" +
      "fn treeBounded(d: u64) -> u64 with Overflow =\n" +
      "    let t = Tree.unfoldN(d, 0, Tree.Leaf, (i, build) -> Tree.Node(build(i), build(i)))\n" +
      "    treeCount(t)\n\n" +
      "fn unprovedNotFused(n: u64) -> u64 with Overflow + Diverge =\n" +
      "    List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i.wrappingAdd(1)))).fold(0, (a, x) -> a + x)\n\n" +
      "fn main() -> () with Console + Overflow + Diverge =\n" +
      "    Console.printLine(listBuilt(4).show())\n" +
      "    Console.printLine(listFused(5).show())\n" +
      "    Console.printLine(zeroNoStep().show())\n" +
      "    Console.printLine(treeBounded(0).show())\n" +
      "    Console.printLine(treeBounded(3).show())\n" +
      "    Console.printLine(unprovedNotFused(4).show())\n"
    val _ = check("unfoldn_and_diverge", src, "4\n5\n42\n1\n8\n6\n", in = modes :+ unfused)
    modes.foreach { m =>
      val fns = ir("unfoldn_and_diverge", src, m).split("\ndefine ").map(f => f.takeWhile(_ != '(') -> f).toMap
      val fusing = (f: String) => fns.find(_._1.endsWith(s"@\"fx_u_$f\"")).exists(_._2.contains("@\"fx_u_fused."))
      assert(fusing("listFused"), s"$m: pure unfoldN should fuse with fold")
      assert(!fusing("unprovedNotFused"), s"$m: unproved unfold with Diverge must not fuse")
      assert(!fusing("zeroNoStep"), s"$m: effectful unfoldN step must not fuse")
    }

  test("Rule 7.4.i.1: unfoldN with non-empty end fuses with fold, preserving fold order and zero-depth semantics"):
    val src = header +
      "data Tree:\n    Leaf\n    Node(l: Tree, r: Tree)\n\n" +
      "fn listNonEmpty(n: u64) -> () with Console =\n" +
      "    let xs = List.unfoldN(n, 1, List.Cons(9, List.Nil), (i, build) -> List.Cons(i, build(i)))\n" +
      "    xs.fold((), (_, x) -> Console.printLine(x.show()))\n\n" +
      "fn listMapped(n: u64) -> u64 with Overflow =\n" +
      "    List.unfoldN(n, 1, List.Cons(9, List.Cons(10, List.Nil)), (i, build) -> List.Cons(i, build(i)))\n" +
      "        .map((x) -> x.wrappingMul(2))\n" +
      "        .fold(0, (a, x) -> a + x)\n\n" +
      "fn natNonEmpty(n: u64) -> u64 with Overflow =\n" +
      "    Nat.unfoldN(n, 0, Nat.Succ(Nat.Succ(Nat.Zero)), (i, build) -> Nat.Succ(build(i)))\n" +
      "        .fold(() -> 1, (a) -> a + 10)\n\n" +
      "fn treeNonEmpty(d: u64) -> u64 with Overflow =\n" +
      "    Tree.unfoldN(d, 0, Tree.Node(Tree.Leaf, Tree.Leaf), (i, build) -> Tree.Node(build(i), build(i)))\n" +
      "        .fold(() -> 1, (l, r) -> l + r)\n\n" +
      "fn main() -> () with Console + Overflow =\n" +
      "    listNonEmpty(2)\n" +
      "    listNonEmpty(0)\n" +
      "    Console.printLine(listMapped(2).show())\n" +
      "    Console.printLine(listMapped(0).show())\n" +
      "    Console.printLine(natNonEmpty(3).show())\n" +
      "    Console.printLine(natNonEmpty(0).show())\n" +
      "    Console.printLine(treeNonEmpty(2).show())\n" +
      "    Console.printLine(treeNonEmpty(0).show())\n"
    val _ = check("unfoldn_nonempty_end", src, "1\n1\n9\n9\n42\n38\n51\n21\n8\n2\n", in = modes :+ unfused)
    modes.foreach { m =>
      val fns = ir("unfoldn_nonempty_end", src, m).split("\ndefine ").map(f => f.takeWhile(_ != '(') -> f).toMap
      val fusing = (f: String) => fns.find(_._1.endsWith(s"@\"fx_u_$f\"")).exists(_._2.contains("@\"fx_u_fused."))
      assert(fusing("listNonEmpty"), s"$m: listNonEmpty should fuse")
      assert(fusing("listMapped"), s"$m: listMapped should fuse")
      assert(fusing("natNonEmpty"), s"$m: natNonEmpty should fuse")
      assert(fusing("treeNonEmpty"), s"$m: treeNonEmpty should fuse")
    }

  test("a panic after one item prevents fusion: a printing fold prints nothing, fused or not"):
    val src = header +
      "fn boom(n: u64) -> List of u64 =\n" +
      "    List.unfold(0, (i, build) ->\n" +
      "        if i >= 2:\n" +
      "            unreachable\n" +
      "        else if i >= n:\n" +
      "            List.Nil\n" +
      "        else:\n" +
      "            List.Cons(i, build(i + 1))\n" +
      "    )\n\n" +
      "fn main() -> () with Console =\n" +
      "    boom(5).fold((), (_, x) -> Console.printLine(x.show()))\n"
    List(Mode.Default, unfused).foreach { mode =>
      val (code, out, err) = run("fusion_panic_print", src, "", mode)
      assertEquals(code, 101, s"$mode: $err")
      assertEquals(out, "", mode)
      assert(err.contains("fixed: panic:"), s"$mode: $err")
      assert(!ir("fusion_panic_print", src, mode).contains("@\"fx_u_fused."), s"$mode: fused an unsafe producer")
    }

  test("provably safe producers fuse with effectful consumers, including proof-discharged panics"):
    val src = header +
      "cap Either of (L, R):\n" +
      "    Self.fn left(value: L) -> Self\n" +
      "    Self.fn right(value: R) -> Self\n\n" +
      "data AlwaysRight of (L, R) (value: R)\n" +
      "AlwaysRight satisfies Either of (L, R):\n" +
      "    AlwaysRight as right\n" +
      "    impossible as left\n\n" +
      "data Pos:\n" +
      "    Pos(k: u64)\n" +
      "    assume prop positive: forall (p: Self) -> p.k > 0\n\n" +
      "fn between(min: N is Ord, max: N) -> cap of N =\n" +
      "    assume prop inRange: min <= Self && Self <= max\n\n" +
      "fn upto(n: u64) -> List of u64 =\n" +
      "    List.unfold(0, (i, build) ->\n" +
      "        if i >= n:\n" +
      "            List.Nil\n" +
      "        else:\n" +
      "            List.Cons(i, build(i + 1))\n" +
      "    )\n\n" +
      "fn mapped(xs: List of u64) -> List of u64 = xs.map((x) -> x).map((x) -> x)\n\n" +
      "fn cleanRef(xs: List of u64, n: u64 is between(1, 10)) -> List of u64 =\n" +
      "    xs.map((x) -> if n == 0: unreachable else: x)\n\n" +
      "fn cleanPos(xs: List of u64, p: Pos) -> List of u64 =\n" +
      "    xs.map((x) -> if p.k == 0: unreachable else: x)\n\n" +
      "fn cleanMap(n: u64, p: Pos) -> List of AlwaysRight of (u64, u64) =\n" +
      "    upto(n).map((x) -> if p.k == 0: Either.left(x) else: Either.right(x))\n\n" +
      "fn main() -> () with Console + Overflow =\n" +
      "    mapped(upto(4)).fold((), (_, x) -> Console.printLine((\"m\".concat(x.show()))))\n" +
      "    cleanRef(upto(2), 7).fold((), (_, x) -> Console.printLine((\"r\".concat(x.show()))))\n" +
      "    cleanPos(upto(2), Pos.Pos(5)).fold((), (_, x) -> Console.printLine((\"p\".concat(x.show()))))\n" +
      "    Console.printLine(cleanMap(2, Pos.Pos(5)).fold(0, (acc, _a) -> acc + 1).show())\n"
    val expected = "m0\nm1\nm2\nm3\nr0\nr1\np0\np1\n2\n"
    val counts = check("fusion_panic_proofs", src, expected, in = modes ++ List(unfused))
    assert(counts(Mode.Default)("allocs") < counts(unfused)("allocs"))
    assert(ir("fusion_panic_proofs", src, Mode.Default).contains("@\"fx_u_fused."))
    assert(!ir("fusion_panic_proofs", src, unfused).contains("@\"fx_u_fused."))
    assert(ir("fusion_panic_proofs", src, Mode.Default).contains("fx_panic_message"))

  test("unfoldN, map chains, builders, known callbacks and transitive calls with panics are not fused"):
    val src = header +
      "fn upto(n: u64) -> List of u64 =\n" +
      "    List.unfold(0, (i, build) ->\n" +
      "        if i >= n: List.Nil else: List.Cons(i, build(i + 1)))\n\n" +
      "fn build(n: u64) -> List of u64 =\n" +
      "    List.unfold(0, (i, build) ->\n" +
      "        if i >= 2: unreachable\n" +
      "        else if i >= n: List.Nil\n" +
      "        else: List.Cons(i, build(i + 1)))\n\n" +
      "fn check(x: u64) -> u64 = if x == 1: unreachable else: x\n\n" +
      "fn via(xs: List of u64, f: u64 -> u64) -> List of u64 = xs.map(f)\n\n" +
      "fn boomBuilder(n: u64) -> u64 with Overflow = build(n).fold(0, (a, x) -> a + x)\n" +
      "fn boomUnfoldN(n: u64) -> u64 with Overflow =\n" +
      "    List.unfoldN(n, 1, List.Nil, (i, build) -> if i == 2: unreachable else: List.Cons(i, build(i + 1)))\n" +
      "        .fold(0, (a, x) -> a + x)\n" +
      "fn boomMaps(n: u64) -> u64 with Overflow =\n" +
      "    upto(n).map((x) -> x).map((x) -> if x == 1: unreachable else: x).fold(0, (a, x) -> a + x)\n" +
      "fn boomCallback(n: u64) -> u64 with Overflow =\n" +
      "    via(upto(n), (x) -> if x == 1: unreachable else: x).fold(0, (a, x) -> a + x)\n" +
      "fn boomTrans(n: u64) -> u64 with Overflow =\n" +
      "    upto(n).map((x) -> check(x)).fold(0, (a, x) -> a + x)\n\n" +
      "fn main() -> () with Overflow =\n" +
      "    let _ = boomBuilder(3)\n" +
      "    let _ = boomUnfoldN(3)\n" +
      "    let _ = boomMaps(3)\n" +
      "    let _ = boomCallback(3)\n" +
      "    let _ = boomTrans(3)\n" +
      "    ()\n"
    val text = ir("fusion_panic_variants", src, Mode.Default)
    assert(text.contains("fx_panic_message"))
    assert(!text.contains("@\"fx_u_fused."), "an unsafe producer or transformation was fused")

  test("open and unrelated props do not discharge producer panics; impossible constructors do not fuse"):
    val src = header +
      "cap Either of (L, R):\n" +
      "    Self.fn left(value: L) -> Self\n" +
      "    Self.fn right(value: R) -> Self\n\n" +
      "data AlwaysRight of (L, R) (value: R)\n" +
      "AlwaysRight satisfies Either of (L, R):\n" +
      "    AlwaysRight as right\n" +
      "    impossible as left\n\n" +
      "data Pos:\n" +
      "    Pos(k: u64)\n" +
      "    assume prop positive: forall (p: Self) -> p.k > 0\n\n" +
      "fn between(min: N is Ord, max: N) -> cap of N =\n" +
      "    prop inRange: min <= Self && Self <= max\n\n" +
      "fn upto(n: u64) -> List of u64 =\n" +
      "    List.unfold(0, (i, build) ->\n" +
      "        if i >= n: List.Nil else: List.Cons(i, build(i + 1)))\n\n" +
      "fn openRef(xs: List of u64, n: u64 is between(1, 10)) -> List of u64 =\n" +
      "    xs.map((x) -> if n == 0: unreachable else: x)\n\n" +
      "fn unrelated(xs: List of u64, n: u64, _pos: Pos) -> List of u64 =\n" +
      "    xs.map((x) -> if n == 0: unreachable else: x)\n\n" +
      "fn mapped(n: u64) -> List of AlwaysRight of (u64, u64) =\n" +
      "    upto(n).map((x) -> Either.left(x))\n\n" +
      "fn badOpen(n: u64) -> u64 with Overflow =\n" +
      "    openRef(upto(n), 7).fold(0, (a, x) -> a + x)\n" +
      "fn badUnrelated(n: u64, pos: Pos) -> u64 with Overflow =\n" +
      "    unrelated(upto(n), 7, pos).fold(0, (a, x) -> a + x)\n" +
      "fn badMapping(n: u64) -> u64 with Overflow =\n" +
      "    mapped(n).fold(0, (a, _x) -> a + 1)\n\n" +
      "fn main() -> () with Overflow =\n" +
      "    let _ = badOpen(3)\n" +
      "    let _ = badUnrelated(3, Pos.Pos(5))\n" +
      "    let _ = badMapping(3)\n" +
      "    ()\n"
    val text = ir("fusion_panic_refusals", src, Mode.Default)
    assert(text.contains("fx_panic_message"))
    assert(!text.contains("@\"fx_u_fused."), "an open/unrelated prop or impossible mapping discharged a panic")

  test("a structurally recursive walk wrapping its callback compiles and runs in both modes"):
    val src = header +
      "rec fn walk(xs: List of u64, f: u64 -> u64) -> u64 =\n" +
      "    match xs:\n" +
      "        List.Nil => f(0)\n" +
      "        List.Cons(_, t) => walk(t, (x) -> f(x))\n" +
      "fn main() -> () with Console =\n" +
      "    let xs = List.Cons(1, List.Nil)\n" +
      "    List.unfoldN(2, 0, List.Nil, (i, build) -> List.Cons(walk(xs, (x) -> x), build(i)))" +
      ".fold((), (_, x) -> Console.printLine(x.show()))\n"
    val _ = check("grow_walk_captures", src, "0\n0\n", in = List(Mode.Default, unfused))

  test("an effectful tail-only unfold crossing a handler bracket does not hoist past a between binding"):
    val src = header +
      "multishot effect Choice:\n    fn choose -> bool\n\n" +
      "data Branches:\n    Answer(value: u32)\n    Split(left: Branches, right: Branches)\n\n" +
      "fn compute(x: u32) -> u32 = x.wrappingMul(3) % 1000\n\n" +
      "fn branches(n: u64, x: u32) -> u32 with Overflow + Choice =\n" +
      "    let xs = Branches.unfoldN(n, x, Branches.Answer(0), (state, build) ->\n" +
      "        if state == 0: Branches.Answer(0)\n" +
      "        else:\n" +
      "            if Choice.choose(): build(state - 1)\n" +
      "            else: Branches.Answer(state + 1)\n" +
      "    )\n" +
      "    let z = compute(x)\n" +
      "    xs.fold((v) -> v + z, (a, b) -> a + b)\n\n" +
      "fn main() -> () with Console + Overflow =\n" +
      "    let answer = handle branches(4, 2 is u32):\n" +
      "        Choice.choose() => resume(true) + resume(false)\n" +
      "    Console.printLine(answer.show())\n"
    val _ = check("fusion_crosses_leave_capture", src, "23\n", in = modes :+ unfused)
    val text = ir("fusion_crosses_leave_capture", src, Mode.Default)
    assert(text.contains("Branches.fold"), "the fold site crossing the bracket and reading `z` must not fuse")

  test("an impossible constructor mapping panics at runtime, directly or through a capability table"):
    val src =
      "cap Either of (L, R):\n" +
        "    Self.fn left(value: L) -> Self\n" +
        "    Self.fn right(value: R) -> Self\n\n" +
        "data AlwaysRight of (L, R) (value: R)\n" +
        "AlwaysRight satisfies Either of (L, R):\n" +
        "    AlwaysRight as right\n" +
        "    impossible as left\n\n" +
        "fn via(_x: T is Either of (u64, u64)) -> T = Either.left(1)\n\n" +
        "fn main() -> () =\n" +
        "    let _ = via(AlwaysRight.right(9))\n" +
        "    ()\n"
    List(Mode.Default, unfused).foreach { mode =>
      val (code, out, err) = run("impossible_mapping", src, "", mode)
      assertEquals(code, 101, s"$mode: $err")
      assertEquals(out, "", mode)
      assert(err.contains("fixed: panic: impossible constructor 'left' invoked on AlwaysRight"), s"$mode: $err")
    }
