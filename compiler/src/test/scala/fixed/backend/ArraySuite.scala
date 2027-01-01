package fixed.backend

import fixed.diagnostics.DiagCode
import fixed.driver.{CompilationUnit, Compiler}
import fixed.source.SourceFile

/** The built-in packed array (`docs/plans/phase-5.1-numeric-arrays.md` §4.2): `set` writes in place on an array held
  * alone and copies a shared one once, with no test; a read past the end aborts with `OutOfBounds` (Rule S4.16.b); an array of a
  * resource is refused. `modes/array_basic` runs the members in every mode.
  */
class ArraySuite extends munit.FunSuite, EmitHarness:

  private val ramp =
    header + "fn ramp(n: u64) -> is RandomAccess of (u64, u64) + Updating of (u64, u64) = " +
      "Updating.tabulate(n, (i) -> i)\n\n"

  test("set writes in place on an array held alone and copies a shared one once"):
    val src = ramp + "fn main() -> () with Console + OutOfBounds =\n    let xs = ramp(1000)\n" +
      "    let ys = xs.set(1, 9).set(2, 9).set(3, 9)\n    Console.printLine(ys.at(3).show())\n" +
      "    let zs = ys.set(4, 1)\n    Console.printLine(ys.at(4).show())\n    Console.printLine(zs.at(4).show())\n"
    val counts = unshown(check("array_share", src, "9\n4\n1\n"), 3)
    counts.foreach { (m, c) =>
      assertEquals((c("reuse_excl"), c("reuse_test_pass"), c("reuse_test_fail")), (3L, 0L, 1L), m)
    }

  /** The array is made, passed on, written in one loop and then in a loop inside another; `kept` is read afterwards. */
  test("a loop that writes an array the program holds alone never asks whether it does, from the first write on"):
    val src = ramp + "fn upto(n: u64) -> List of u64 =\n" +
      "    List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i + 1)))\n\n" +
      "type Own = RandomAccess of (u64, u64) + Updating of (u64, u64)\n\n" +
      "fn same(a: Own) -> Own = a\n\n" +
      "fn once(a: Own, n: u64) -> Own with OutOfBounds =\n" +
      "    upto(n).fold(a, (a, i) ->\n        let c = a.at(i)\n        a.set(i, c.wrappingAdd(7)))\n\n" +
      "fn often(a: Own, n: u64) -> Own with OutOfBounds =\n" +
      "    upto(n).fold(a, (a, i) ->\n        upto(n).fold(a, (a, j) ->\n            let c = a.at(j)\n" +
      "            a.set(j, c.wrappingAdd(a.at(i)))))\n\n" +
      "fn main() -> () with Console + OutOfBounds =\n" +
      "    Console.printLine(often(once(same(ramp(10)), 10), 10).at(9).show())\n" +
      "    let kept = ramp(10)\n    Console.printLine(once(kept, 10).at(9).show())\n" +
      "    Console.printLine(kept.at(9).show())\n"
    val counts = unshown(check("array_loops", src, "295244\n16\n9\n"), 9)
    val of = (m: Mode) => List("reuse_excl", "reuse_test_pass", "reuse_test_fail").map(counts(m))
    assertEquals(of(Mode.Default), List(119L, 0L, 1L))
    assertEquals(of(Mode.NoSpecialise).sum, 120L, "no clones: tested")

  test("Rule S4.16.b: at past the end aborts with OutOfBounds at the call, status 101"):
    List("at(2).show()", "set(1, 0).at(2).show()").foreach { call =>
      val src = ramp + s"fn main() -> () with Console + OutOfBounds =\n    Console.printLine(ramp(2).$call)\n"
      modes.foreach { mode =>
        val (code, out, err) = run("array_bounds", src, "", mode)
        assertEquals((code, out), (101, ""), s"$mode $call: $err")
        assert(err.contains("fixed: panic: index out of bounds at array_bounds.fixed:6:23"), s"$mode $call: $err")
      }
    }

  /** How the code of a read that is tested leaves where the index is past the end. */
  private val boundsAbort = "@fx_abort_arith\\(i64 \\d+, i32 2,".r.unanchored

  /** The reads of `modes/<name>.fixed` in the default mode's code: those with no test, and those with one. */
  private def reads(name: String): (Int, Int) =
    val src = java.nio.file.Files.readString(
      java.nio.file.Path.of("compiler", "src", "test", "fixed", "modes", s"$name.fixed")
    )
    val code = ir(name, src, Mode.Default).linesIterator.toList
    val tested = code.count(boundsAbort.matches)
    (code.count(_.startsWith("  %array.get_64.")) / 2 - tested, tested)

  /** `total`, `double`, `guarded`, `local` and `through` read with no test; `past`, `shadowed` and `sized` keep it. */
  test("Rule S4.16.e: a read whose index is proved in range has no test"):
    assertEquals(reads("array_in_range"), (5, 3))

  test("Rule S4.16.e: a little-endian read whose last byte is proved in range has no test"):
    val path = java.nio.file.Path.of("compiler/src/test/fixed/modes/bytes_in_range.fixed")
    val text = ir("bytes_in_range", java.nio.file.Files.readString(path), Mode.Default)
    def reads(f: String) = text.linesIterator.count(_.startsWith(s"  %array.get_$f.")) / 2
    assertEquals(List(reads("u16le"), reads("f32le"), text.linesIterator.count(boundsAbort.matches)), List(4, 3, 3))

  test("readAll gives every byte, at the sizes where its cell grows"):
    val src = header + "fn main() -> () with Console + Overflow + OutOfBounds =\n    let raw = Console.readAll()\n" +
      "    let last = if raw.size() > 0: raw.at(raw.size() - 1) else: 0\n" +
      "    Console.printLine(raw.size().show().concat(\" \").concat(last.show()))\n"
    List(0, 1, 100, 4095, 4096, 4097, 8192, 20000).foreach { n =>
      val (code, out, err) = run("read_sizes", src, "a" * (n - 1).max(0) + "z" * n.min(1), Mode.Default)
      assertEquals((code, out), (0, s"$n ${if n > 0 then 122 else 0}\n"), err)
    }

  test("Console.writeByte writes every byte as it is, in order with printLine"):
    val src = header +
      "fn upto(n: u64) -> List of u64 = List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i + 1)))\n" +
      "fn main() -> () with Console + Overflow + OutOfBounds =\n    Console.printLine(\"<\")\n" +
      "    let raw = Console.readAll()\n" +
      "    upto(raw.size()).fold((), (_, i) -> Console.writeByte(raw.at(i)))\n    Console.printLine(\">\")\n"
    val input = Array.tabulate(256)(_.toByte)
    modes.foreach { mode =>
      val exe = Backend.ship(ir("write_byte", src, mode), dir.resolve(s"write_byte-$mode"), true, true)
        .fold(d => fail(d.message), identity)
      val (code, out, err) = Native.exec(Seq(exe.toAbsolutePath.toString), input, exe, Map("FIXED_RT_STATS" -> "1"))
      assertEquals((code, out.toList), (0, "<\n".getBytes.toList ++ input ++ ">\n".getBytes), mode)
      val counts = Native.counters(String(err, "UTF-8"))
      assertEquals(counts.get("allocs"), counts.get("frees"), s"$mode: leak")
    }

  test("Rule S4.16.e: an index that is an if's result, a fn's or the read's own, proved on every branch"):
    assertEquals(reads("array_branches"), (3, 4))

  test("Rule S4.16.e: a position in rows, and the quotient and remainder of one"):
    assertEquals(reads("array_products"), (7, 6))

  /** `cell`, `last`, `down`, `even`, `mirror` and `pick` have versions for the calls that prove their reads or sums, `pair` two for
    * its three calls that prove some; the others run the versions with every test.
    */
  test("Rule S4.16.g: a read proved at a call has no test in the version that call runs"):
    val defined = """define [^"]*"fx_u_(\w+)(?:\[[^"]*\])?(![0-9,]+)?"""".r
    val src = java.nio.file.Files.readString(
      java.nio.file.Path.of("compiler", "src", "test", "fixed", "modes", "array_callers.fixed")
    )
    val versions =
      defined.findAllMatchIn(ir("array_callers", src, Mode.Default)).map(m =>
        m.group(1) -> Option(m.group(2)).getOrElse("")
      )
        .filter((f, _) => Set("cell", "last", "down", "even", "odd", "pick", "pair", "nested", "mirror")(f)).toSet
    assertEquals(
      versions.toList.filter(_._2.nonEmpty).sorted,
      List(
        "cell" -> "!0,1,2",
        "cell" -> "!1,2",
        "down" -> "!0,1",
        "even" -> "!0",
        "last" -> "!0",
        "mirror" -> "!0",
        "mirror" -> "!0,1",
        "pair" -> "!0",
        "pair" -> "!0,1",
        "pick" -> "!0"
      )
    )
    assertEquals(
      List("cell", "last", "down", "even", "pick", "pair").filterNot(f => versions(f -> "")),
      List("cell"),
      "tested"
    )

  test("Rule S4.16.g: the body of a member has a version for the calls that prove its reads or operations"):
    val path = java.nio.file.Path.of("compiler", "src", "test", "fixed", "modes", "member_callers.fixed")
    val body = """define [^"]*"fx_u_([\w ]+) satisfies \w+: ([\w.]+)(![0-9,]+)?"""".r
    val made = body.findAllMatchIn(ir("member_callers", java.nio.file.Files.readString(path), Mode.Default))
      .map(m => s"${m.group(1)}.${m.group(2)}${Option(m.group(3)).getOrElse("")}").toSet
    assertEquals(
      made.filter(v => List("One", "Box", "Named").exists(v.startsWith)).toList.sorted,
      List(
        "Box of String.step!0",
        "Box of bool.step",
        "Named.next!0",
        "Named.step!0",
        "One.Self.pick!0",
        "One.next!0",
        "One.step",
        "One.step!0",
        "One.walk",
        "One.walk!0,1"
      )
    )

  test("Rule S4.16.g: the kernels' reads in the neighbourhood of a pixel have no test"):
    def tested(name: String) =
      val src = java.nio.file.Files.readString(java.nio.file.Path.of("bench", "imaging", s"$name.fixed"))
      ir(name, src, Mode.Default).linesIterator.count(boundsAbort.matches)
    assertEquals(
      List("filter_chain", "filter_grid", "phantom_fbp").map(tested),
      List(0, 0, 0),
      "each program states every size"
    )

  test("Rule S4.16.f: a grid's set writes in place held alone, and copies a shared one's cells once"):
    val src = header + "fn grid() -> is Grid of f32 with Arithmetic = Grid.tabulate(9, 9, (x, _y) -> x.toF32())\n\n" +
      "fn main() -> () with Console + Arithmetic + OutOfBounds =\n    let g = grid().set(1, 1, 5.0).set(2, 1, 6.0)\n" +
      "    Console.printLine(g.at(2, 1).show())\n" +
      "    let h = g.set(2, 1, 7.0)\n    Console.printLine(g.at(2, 1).show())\n    Console.printLine(h.at(2, 1).show())\n"
    val counts = check("grid_share", src, "6.0\n6.0\n7.0\n")
    counts.foreach { (m, c) =>
      assertEquals(c("allocs"), c("frees"), m)
      assertEquals(c("reuse_test_fail"), 1L, s"$m: the shared raster's array, once; the raster is its words")
    }

  test("an array too large for the address space is out of memory, not a short cell"):
    val src = ramp + "fn main() -> () with Console + OutOfBounds =\n" +
      "    Console.printLine(ramp(2305843009213693952).at(0).show())\n"
    modes.foreach { mode =>
      val (code, out, err) = run("array_huge", src, "", mode)
      assertEquals((code, out), (102, ""), s"$mode: $err")
    }

  test("Rule S4.16.b: a read that is tested is the prelude's body in its place: no value built, no abort test after"):
    val src = header + "fn sum(xs: RandomAccess of (u64, u64), i: u64, j: u64) -> u64 with OutOfBounds =\n" +
      "    xs.at(i).wrappingAdd(xs.at(j)).wrappingAdd(xs.at(i))\n\n" +
      "fn own() -> is RandomAccess of (u64, u64) + Updating of (u64, u64) = Updating.tabulate(4, (i) -> i.wrappingMul(10))\n\n" +
      "fn main() -> () with Console + OutOfBounds =\n    Console.printLine(sum(own(), 1, 3).show())\n" +
      "    Console.printLine(boundsOrNone(() -> sum(own(), 4, 0)).fold((n) -> n, () -> 7).show())\n" +
      "    Console.printLine(sum(own(), 3, 9).show())\n"
    val code = ir("read_in_place", src, Mode.Default).linesIterator.dropWhile(!_.matches("define [^!]*fx_u_sum[^!]*"))
      .takeWhile(_ != "}").toList
    val counts = List("load i64", " call .*@fx_abort_arith", " call .*@fx_aborting", " call .*alloc", " call .*fx_u_")
      .map(f => code.tail.count(f.r.findFirstIn(_).isDefined))
    assertEquals(counts, List(6, 2, 0, 0, 0), code.mkString("\n"))
    check("read_in_place_ok", src.linesIterator.toList.init.mkString("", "\n", "\n"), "50\n7\n"): Unit
    modes.foreach { mode =>
      val (status, out, err) = run("read_in_place", src, "", mode)
      assertEquals((status, out), (101, "50\n7\n"), s"$mode: $err")
      assert(err.contains("fixed: panic: index out of bounds at read_in_place.fixed:4:26"), s"$mode: $err")
    }

  test("Rule S4.16.c: `set` is a store with no test, after the test that proves it"):
    val src = header + "type Own = RandomAccess of (u64, u64) + Updating of (u64, u64)\n\n" +
      "fn own(n: u64) -> Own = Updating.tabulate(n, (i) -> i)\n\n" +
      "fn stored(xs: Own, i: u64) -> Own = if i < xs.size(): xs.set(i, 7) else: xs\n\n" +
      "fn main() -> () with Console + OutOfBounds =\n    let a = own(3)\n" +
      "    Console.printLine(stored(a, 2).at(2).show())\n    Console.printLine(stored(a, 3).at(2).show())\n"
    val code = ir("set_in_place", src, Mode.Default).linesIterator.dropWhile(!_.matches("define .*fx_u_stored.*"))
      .takeWhile(_ != "}").toList
    val counts =
      List("load i64", " call .*@fx_array_own", "store i64", " call .*@fx_abort_arith", " call .*@fx_aborting")
        .map(f => code.tail.count(f.r.findFirstIn(_).isDefined))
    assertEquals(counts, List(1, 1, 1, 0, 0), code.mkString("\n"))
    check("set_in_place", src, "7\n2\n"): Unit

  test("a loop whose step ends in a second read, or a write, at an index already read keeps no frame for a step"):
    val src = header + "type Own = RandomAccess of (u64, u64) + Updating of (u64, u64)\n\n" +
      "fn upto(n: u64) -> List of u64 = List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i + 1)))\n\n" +
      "fn bumped(a: Own, by: Own) -> Own with OutOfBounds =\n    upto(1000000).fold(a, (a, i) ->\n" +
      "        let l = by.at(i)\n        let c = a.at(l)\n        a.set(l, c.wrappingAdd(1)))\n\n" +
      "fn last(a: Own) -> u64 with OutOfBounds =\n    upto(1000000).fold(0, (s, i) ->\n" +
      "        let c = a.at(i)\n        if c < s: s else: a.at(i))\n\n" +
      "fn main() -> () with Console + OutOfBounds =\n" +
      "    let by = Updating.tabulate(1000000, (i) -> i / 2)\n" +
      "    Console.printLine(last(bumped(Updating.tabulate(1000000, (i) -> i), by)).show())\n"
    check("long_retests", src, "999999\n"): Unit

  test("Rule S4.16.b: a tested read of `Bytes` is that of any array, by its type or by a bound"):
    val src = header + "fn pick(b: Bytes, i: u64) -> u8 with OutOfBounds = b.at(i)\n\n" +
      "fn any(b: C is DenseIndexed of (u8, u64), i: u64) -> u8 with OutOfBounds = b.at(i)\n\n" +
      "fn main() -> () with Console + OutOfBounds =\n    let b = Console.readAll()\n" +
      "    Console.printLine(pick(b, b.size() / 2).show())\n    Console.printLine(any(b, b.size() / 2).show())\n" +
      "    Console.printLine(boundsOrNone(() -> pick(b, 9)).fold((n) -> n, () -> 0).show())\n"
    check("bytes_tested", src, "99\n99\n0\n", "abcd"): Unit

  test("the `size` of an array, by its type or by a bound"):
    val src = header + "fn own(n: u64) -> Array of u64 = Updating.tabulate(n, (k) -> k)\n\n" +
      "fn len(xs: is Sized of (u64, u64)) -> u64 = xs.size()\n\n" +
      "fn main() -> () with Console + Overflow =\n    let a = own(3)\n" +
      "    Console.printLine((a.size() + len(a)).show())\n"
    check("array_length", src, "6\n"): Unit

  test("a branch in which nothing can abort is followed by no abort test"):
    val src = header + "fn inside(x: u64, y: u64) -> u64 with OutOfBounds =\n" +
      "    if x < 3 && y < 4: x else: OutOfBounds.outOfBounds()\n\n" +
      "fn main() -> () with Console + OutOfBounds = Console.printLine(inside(1, 2).show())\n"
    val code = ir("pure_branch", src, Mode.Default).linesIterator.dropWhile(!_.matches("define .*fx_u_inside.*"))
      .takeWhile(_ != "}").toList
    assertEquals(code.count(_.contains("call i1 @fx_aborting()")), 0, code.mkString("\n"))

  test("a branch that ends in an abort leaves the function: what follows the others runs with no abort test"):
    val src = header + "fn inside(x: u64, y: u64) -> u64 with Overflow + OutOfBounds =\n" +
      "    let a = if x < 3: x else: OutOfBounds.outOfBounds()\n" +
      "    let b = if y > 7: OutOfBounds.outOfBounds() else: y / 2\n    a * 3 / (b + 1)\n\n" +
      "fn main() -> () with Console + Overflow + OutOfBounds =\n    Console.printLine(inside(2, 4).show())\n" +
      "    Console.printLine(inside(2, 9).show())\n"
    val code = ir("stopped_branch", src, Mode.Default).linesIterator.dropWhile(!_.matches("define .*fx_u_inside.*"))
      .takeWhile(_ != "}").toList
    assertEquals(code.count(_.contains("call i1 @fx_aborting()")), 0, code.mkString("\n"))
    modes.foreach { mode =>
      val (status, out, err) = run("stopped_branch", src, "", mode)
      assertEquals((status, out), (101, "2\n"), s"$mode: $err")
      assert(err.contains("fixed: panic: index out of bounds at stopped_branch.fixed:5:23"), s"$mode: $err")
    }

  test("a call of a function that cannot abort is followed by no abort test, one that can by one"):
    val src = header + "fn twice(x: u64) -> u64 = if x < 100: x * 2 + x / 3 else: 0\n\n" +
      "fn risky(x: u64) -> u64 with OutOfBounds = if x < 9: twice(x) else: OutOfBounds.outOfBounds()\n\n" +
      "fn both(x: u64) -> u64 with OutOfBounds = if twice(x) < risky(x): twice(x / 2) else: 0\n\n" +
      "fn main() -> () with Console + OutOfBounds = Console.printLine(both(1).show())\n"
    val code = ir("total_call", src, Mode.Default).linesIterator.dropWhile(!_.matches("define .*fx_u_both.*"))
      .takeWhile(_ != "}").toList
    assertEquals(code.count(_.contains("call i1 @fx_aborting()")), 1, code.mkString("\n"))

  test("a function is put in the place of its calls while its copies stay small, not one that calls itself"):
    val src = header + "fn small(x: u64) -> u64 = if x > 3: x / 3 else: x + 1\n\n" +
      "rec fn down(x: u64) -> u64 with Diverge = if x > 3: down(x / 3).wrappingAdd(1) else: x\n\n" +
      "fn often(x: u64) -> u64 = if x > 7: x / 7 else: x + 3\n\n" +
      s"fn large(x: u64) -> u64 = x${List.tabulate(30)(i => s".wrappingAdd(x / ${i + 3})").mkString}\n\n" +
      "fn main() -> () with Console + Diverge =\n" +
      List("small(9)", "small(2)", "down(9)", "down(2)", "large(1)", "large(2)")
        .appendedAll(List.tabulate(4)(i => s"often($i)")).map(e => s"    Console.printLine($e.show())\n").mkString
    val marked = ir("in_place", src, Mode.Default).linesIterator.filter(_.startsWith("define ")).toList
    List("small" -> true, "down" -> false, "often" -> true, "large" -> false).foreach { (f, is) =>
      val defined = marked.filter(_.matches(s"""define [^"]*"fx_u_$f[!@"].*"""))
      assert(defined.nonEmpty && defined.forall(_.contains(" alwaysinline {") == is), s"$f: ${defined.mkString("\n")}")
    }
    check("in_place", src, "3\n3\n4\n2\n1\n2\n3\n4\n5\n6\n")

  test("a program's code has only functions that something in it names"):
    for name <- List("forks_known", "lanes_between", "unfold_build") do
      val source = java.nio.file.Path.of("compiler", "src", "test", "fixed", "modes", s"$name.fixed")
      val code = ir(name, java.nio.file.Files.readString(source), Mode.Default)
      val named = "@\"fx_u_[^\"]*\"".r.findAllIn(code).toList.groupMapReduce(identity)(_ => 1)(_ + _)
      assertEquals(named.filter(_._2 == 1).keySet - "@\"fx_u_main\"", Set.empty[String], name)

  /** The versions of `callee` that `caller`, or the version of it so named, calls in `modes/<name>.fixed`, each by the entries it leaves out. */
  private def called(name: String, callee: String): String => List[String] =
    val src = java.nio.file.Files.readString(
      java.nio.file.Path.of("compiler", "src", "test", "fixed", "modes", s"$name.fixed")
    )
    val calls = s""" call [^"]*"fx_u_$callee(![0-9,]+)?"""".r
    val callers = ir(name, src, Mode.Default).split("\n(?=define )").toList.map(f =>
      (f.linesIterator.next(), calls.findAllMatchIn(f).map(m => Option(m.group(1)).getOrElse("")).toList)
    )
    caller =>
      callers.collect { case (h, cs) if h.contains(s"fx_u_$caller(") || h.contains(s"fx_u_$caller\"") => cs }.flatten

  /** Of `grid_proved`'s calls of `cell`, only those whose caller proves both coordinates run the version with no test. */
  test("Rule S4.16.f: a grid's read proved in range runs the version without a test"):
    val versions = called("grid_proved", "cell")
    assertEquals(versions("inside"), List("!0"))
    List("swapped", "edge", "shadowed").foreach(f => assertEquals(versions(f), List(""), f))

  test("Rule E3.6.e.5: a call proves a read of a field by the argument's fields that only an invariant names"):
    val versions = called("field_callers", "voxel")
    assertEquals(versions("inside"), List("!0,1,2,3,4"))
    assertEquals(versions("through"), List("!0,1,2,3,4", "!0,1,2,3,4"))
    assertEquals(versions("wide"), List("!0,1,3,4"), "the position fits, the read is entry 2")
    List("swapped!0,2", "other!1", "shadowed!1").foreach(f => assertEquals(versions(f), List(""), f))
    assertEquals(called("field_callers", "less")("back"), List(""), "a signed field may be the least value")

  test("Rule E3.6.d: a call with a constant coordinate proves the read as with any other"):
    val versions = called("field_callers", "voxel")
    List("third", "corner").foreach(f => assertEquals(versions(f), List("!0,1,2,3,4"), f))
    List("past", "beyond").foreach(f => assert(!versions(f).exists(_.contains("2")), s"$f: ${versions(f)}"))

  /** A resource with its release, for the arrays that would have to run it. */
  private val res = header + "data Res:\n    Res(n: u64)\n\nRes satisfies Resource of Console:\n" +
    "    fn release = Console.printLine(self.n.show())\n\n"

  test("an array of a resource is refused: B005 where the element is known, also inside a data type"):
    val direct = "Array of Res" -> "Updating.tabulate(3, (i) -> Res.Res(i))"
    val inside = "Array of Maybe of Res" -> "Updating.tabulate(3, (i) -> Maybe.Just(Res.Res(i)))"
    List(direct, inside).foreach { (t, made) =>
      val src = res + s"fn go() -> $t with Console = $made\n\n" +
        "fn main() -> () with Console = Console.printLine(go().size().show())\n"
      val ds = lowered("array_resource", src).fold(identity, _ => fail("lowered"))
      assert(ds.exists(d => d.code == DiagCode.B005 && d.message.contains(s"`$t` is not supported yet")), ds)
    }

  test("an array of a resource is refused: E085 where generic code makes it, through a call and a function value too"):
    val generic = "fn made(f: () -> A) -> Array of A = Updating.tabulate(2, (_i) -> f())\n\n" +
      "fn count(f: () -> A) -> u64 = made(f).size()\n\n"
    val plain = "fn main() -> () with Console =\n"
    List(
      "    Console.printLine(made(() -> Res.Res(2)).size().show())\n",
      "    Console.printLine(count(() -> Res.Res(2)).show())\n"
    ).foreach { call =>
      val source = SourceFile.fromString("array_hidden.fixed", res + generic + plain + call)
      val errors = Compiler.compile(CompilationUnit(source)).diagnostics.filter(_.isError)
      assertEquals(errors.map(_.code).distinct, List(DiagCode.E085), errors)
    }
    val _ = check("array_hidden", res + generic + plain + "    Console.printLine(count(() -> \"a\").show())\n", "2\n")

  test("Rule S4.16.c: tail and cons of an array make one cell, also of a field of a data type"):
    val made = header + "data Box:\n    Box(a: Array of u64)\n\n" +
      "fn made(n: u64) -> Array of u64 = Updating.tabulate(n, (i) -> i)\n\nfn main() -> () with Console =\n"
    val size = check("array_tail_none", made + "    Console.printLine(made(3).size().show())\n", "3\n")
    List("made(3).tail()" -> "2\n", "Box.Box(made(3)).a.tail()" -> "2\n", "Array.cons(7, made(3))" -> "4\n").foreach {
      (e, out) =>
        val counts = check("array_tail", made + s"    Console.printLine(($e).size().show())\n", out)
        counts.foreach((m, c) => assertEquals(c("allocs"), size(m)("allocs") + 1, s"$m: $e"))
    }

  test("Rule S4.7.f: an array has ==, an order and show only where its elements have them, also inside a data type"):
    def refused(body: String, element: String = "f64", value: String = "0.5"): List[String] =
      fixed.driver.Compiler.compile(fixed.driver.CompilationUnit(fixed.source.SourceFile.fromString(
        "array_lacks.fixed",
        "data Box:\n    Box(a: Array of f64)\n\n" +
          s"fn a(n: u64) -> Array of ($element) = Updating.tabulate(n, (i) -> $value)\n\n$body\n\nfn main() -> () = ()\n"
      ))).diagnostics.filter(_.isError).map(_.message.takeWhile(_ != '\n'))
    assertEquals(refused("fn f() -> String = a(2).show()"), Nil)
    assertEquals(refused("fn f() -> bool = a(2) == a(2)"), List("Array of f64 does not satisfy Eq"))
    assertEquals(refused("fn f() -> bool = a(2) < a(2)"), List("Array of f64 does not satisfy StrictPartialOrd"))
    assertEquals(refused("fn f() -> bool = Box.Box(a(2)) == Box.Box(a(2))"), List("Box does not satisfy Eq"))
    assertEquals(
      refused("fn f() -> String = a(2).show()", "u64 -> u64", "(x) -> x.wrappingAdd(i)"),
      List("Array of u64 -> u64 does not satisfy Show")
    )

  test("Rule S4.16.c: an array of bool has one byte for each element"):
    val src = header + "fn mask(n: u64) -> is RandomAccess of (bool, u64) + LittleEndian + Updating of (bool, u64) = " +
      "Updating.tabulate(n, (i) -> i > 1)\n\nfn main() -> () with Console + OutOfBounds =\n" +
      "    let m = mask(3)\n    Console.printLine(m.at(2).show())\n    Console.printLine(m.u16Le(1).show())\n"
    val _ = check("array_bool_bytes", src, "true\n256\n")

  test("Rule S4.16.d: an array whose elements hold references has no bytes to read, known or in generic code"):
    val head = header + "fn names(n: u64) -> Array of String = Updating.tabulate(n, (i) -> i.show())\n\n" +
      "fn word(a: Array of A, i: u64) -> u16 with OutOfBounds = a.u16Le(i)\n\n" +
      "fn main() -> () with Console + OutOfBounds =\n    let a = names(20)\n"
    List("a.u16Le(0)", "word(a, 0)").foreach { read =>
      val src = head + s"    if a.size > 3: Console.printLine($read.show()) else: Console.printLine(\"short\")\n"
      modes.foreach { mode =>
        val (code, out, err) = run("array_no_bytes", src, "", mode)
        assertEquals((code, out), (101, ""), s"$mode $read: $err")
        assert(err.contains("fixed: panic: index out of bounds"), s"$mode $read: $err")
      }
    }

  test("an array of strings: a write drops the element before it, a copy counts each element once more"):
    val src = header + "fn names(n: u64) -> Array of String = Updating.tabulate(n, (i) -> i.show())\n\n" +
      "fn main() -> () with Console + OutOfBounds =\n    let a = names(4)\n" +
      "    let b = if a.size > 1: a.set(1, \"x\".concat(\"y\")) else: a\n" +
      "    let c = if b.size > 2: b.set(2, \"z\") else: b\n" +
      "    Console.printLine(b.at(1).concat(b.at(2)).concat(c.at(1)).concat(c.at(2)))\n"
    val counts = unshown(check("array_names", src, "xy2xyz\n"), 0)
    counts.foreach((m, c) => assertEquals(c("allocs"), c("frees"), m))

  test("Console.readAll reads binary standard input as Bytes; LittleEndian reads u16 and f32 at a byte offset"):
    val src = header +
      "fn ramp(n: u64) -> is RandomAccess of (f32, u64) + Updating of (f32, u64) + LittleEndian with Rounding = " +
      "Updating.tabulate(n, (i) -> i.toF32() * 0.5)\n\n" +
      "fn main() -> () with Console + OutOfBounds + Rounding =\n    let raw = Console.readAll()\n" +
      "    Console.printLine(raw.size().show())\n    Console.printLine(raw.u16Le(0).show())\n" +
      "    Console.printLine(raw.u16Le(2).show())\n    Console.printLine(raw.u16Le(4).show())\n" +
      "    Console.printLine(raw.f32Le(6).show())\n" +
      "    Console.printLine(boundsOrNone(() -> raw.f32Le(7)).fold((v) -> v.show(), () -> \"out\"))\n" +
      "    Console.printLine(ramp(3).f32Le(8).show())\n"

    /** 258 and 65535 as u16, a newline byte (`readAll` is not line by line), then 1.5 as f32, little-endian. */
    val input = Array(0x02, 0x01, 0xff, 0xff, 0x0a, 0x00, 0x00, 0x00, 0xc0, 0x3f).map(_.toByte)
    modes.foreach { mode =>
      val exe = Backend.ship(ir("bytes_read", src, mode), dir.resolve(s"bytes_read-$mode"), true, true)
        .fold(d => fail(d.message), identity)
      val (code, out, err) = Native.exec(Seq(exe.toAbsolutePath.toString), input, exe, Map("FIXED_RT_STATS" -> "1"))
      assertEquals(
        (code, String(out, "UTF-8")),
        (0, "10\n258\n65535\n10\n1.5\nout\n1.0\n"),
        s"$mode: ${String(err, "UTF-8")}"
      )
      val counts = Native.counters(String(err, "UTF-8"))
      assertEquals(counts.get("allocs"), counts.get("frees"), s"$mode: leak")
    }
