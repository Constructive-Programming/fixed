package fixed.backend

import scala.collection.immutable.TreeSet

/** A helper that builds cells in place of its call, where the caller has a cell to give it ([[Rebuilds]],
  * `spec/compilation_model.md` Rule CM5.5).
  */
class RebuildsSuite extends munit.FunSuite with EmitHarness:

  /** A search tree whose insertion ends in a helper: `lean` takes a node apart itself and makes one more. */
  private val tree = header +
    """data T:
      |    E
      |    N(big: bool, l: T, k: u64, r: T)
      |fn lean(l: T, k: u64, r: T) -> T =
      |    match l:
      |        T.E => T.N(false, l, k, r)
      |        T.N(c, a, x, b) => if c: T.N(true, a, x, T.N(false, b, k, r)) else: T.N(true, T.N(c, a, x, b), k, r)
      |fn put(t: T, x: u64) -> T =
      |    t.para(
      |        () -> T.N(true, T.E, x, T.E),
      |        (c, l, left, k, r, right) ->
      |            if x < k: lean(left(), k, r)
      |            else: if x > k: T.N(c, l, k, right()) else: T.N(c, l, k, r)
      |    )
      |fn text(t: T) -> String = t.fold(() -> "", (_, l, k, r) -> l.concat(k.show()).concat(" ").concat(r))
      |""".stripMargin

  private val keys = List.tabulate(60)(i => i * 37 % 41)
  private val filled = keys.mkString("[", ", ", "].fold(T.E, (t, x) -> put(t, x))")
  private def shown(xs: Iterable[Int]) = xs.toList.map(x => s"$x ").mkString

  test("Rule CM5.5: an insertion into a tree that only it holds makes one cell for each new key"):
    val source = tree + s"fn main() -> () with Console = Console.printLine(text($filled))\n"
    val counts = check("rebuild_unique", source, shown(TreeSet.from(keys)) + "\n", in = modes ++ cellModes)
    val apart = Mode.Default.copy(recursiveInline = false)
    val before = check("rebuild_apart", source, shown(TreeSet.from(keys)) + "\n", in = List(apart))
    val saved = before(apart)("allocs") - counts(Mode.Default)("allocs")
    assert(saved >= keys.size, s"$saved cells fewer")

  test("Rule CM5.5: an insertion into a tree that someone else holds too leaves that as it was"):
    val source = tree + "fn both(t: T, x: u64) -> String =\n    let more = put(t, x)\n" +
      "    text(t).concat(\"| \").concat(text(more)).concat(\"| \").concat(text(put(more, x)))\n" +
      s"fn main() -> () with Console =\n    let t = $filled\n" +
      "    Console.printLine(both(t, 100))\n    Console.printLine(both(t, 7))\n    Console.printLine(text(t))\n"
    val old = TreeSet.from(keys)
    def line(x: Int) = s"${shown(old)}| ${shown(old + x)}| ${shown(old + x)}\n"
    val _ = check("rebuild_shared", source, line(100) + line(7) + shown(old) + "\n", in = modes ++ cellModes)

  test("Rule CM5.5: a helper that fails after the cell is taken apart leaks nothing, and the caller's tree lives on"):
    val checked = tree.replace(
      "r: T) -> T =",
      "r: T) -> T with Overflow ="
    ).replace("x: u64) -> T =", "x: u64) -> T with Overflow =")
      .replace("T.E => T.N(false, l, k, r)", "T.E => T.N(false, l, k + 18446744073709551600, r)")
    val source = checked + "fn safe(t: T, x: u64) -> String =\n    handle text(put(t, x)):\n" +
      "        Overflow.overflow() => \"no\"\n" +
      "fn lean2(t: T) -> String =\n    handle text(lean(T.E, 50, t)):\n        Overflow.overflow() => \"no\"\n" +
      "fn main() -> () with Console =\n    let t = T.N(false, T.N(false, T.E, 20, T.E), 50, T.E)\n" +
      "    Console.printLine(safe(t, 30))\n    Console.printLine(safe(t, 10))\n    Console.printLine(lean2(t))\n" +
      "    Console.printLine(text(t))\n"
    val _ = check("rebuild_fails", source, "20 30 50 \n10 20 50 \nno\n20 50 \n", in = modes ++ cellModes)

  test("Rule CM5.5: what the pass puts in a caller, and what it leaves"):
    def calls(source: String, on: Boolean = true): Set[String] =
      val main = "fn main() -> () with Console = Console.printLine(text(put(put(T.E, 3), 2)))\n"
      Backend.analyse(Native.compiled("rebuild_core.fixed", source + main), recursiveInline = on)
        .fold(ds => fail(s"$ds"), _.fns.flatMap(f => f.name :: Core.callees(f.body).toList).toSet)
    assert(calls(tree, on = false)("lean"))
    assert(!calls(tree)("lean"))
    val (turned, kept) = ("T.N(true, a, x, T.N(false, b, k, r))", "T.N(true, T.N(c, a, x, b), k, r)")

    /** One that makes no more cells than it takes apart has a cell for each. */
    val even = tree.replace("T.N(false, l, k, r)\n", "r\n").replace(s"if c: $turned else: $kept", "T.N(c, a, x, b)")
    assert(calls(even)("lean"))

    /** A recursive one stays a function. */
    assert(calls(tree.replace("fn lean(", "rec fn lean(").replace(turned, "lean(a, x, T.N(false, b, k, r))"))("lean"))

  test("Rule CM5.8: a clone whose body took the place of its only call is not unused"):
    val generic = tree.replace("data T:", "data T of A:").replace("k: u64, r: T)", "k: A, r: T of A)")
      .replace("l: T,", "l: T of A,").replace("r: T of A) -> T =", "r: T of A) -> T of A =")
      .replace(
        "(t: T, x: u64) -> T =",
        "(t: T of u64, x: u64) -> T of u64 ="
      ).replace("text(t: T)", "text(t: T of u64)")
    val main = "fn main() -> () with Console = Console.printLine(text(put(put(T.E, 3), 2)))\n"
    val a = Backend.analyse(Native.compiled("rebuild_generic.fixed", generic + main)).fold(ds => fail(s"$ds"), identity)
    assertEquals(a.fns.map(_.name).filter(_.startsWith("lean")), List("lean"))
    assertEquals(a.candidates("lean").map(_.reason), List(""))

  test("Rule CM5.5: a helper given a resource stays a function, and each resource is released once"):
    val source = header +
      """data Handle:
        |    Handle(n: u64)
        |Handle satisfies Resource of Console:
        |    fn release = Console.printLine("release ".concat(self.n.show()))
        |data Held:
        |    Held(h: Handle, k: u64)
        |fn made(consume h: Handle, k: u64) -> Held = if k > 9: Held.Held(h, 0) else: Held.Held(h, k)
        |fn next(consume t: Held) -> Held with Overflow + Console =
        |    match t:
        |        Held.Held(h, k) => made(h, k + 4)
        |fn main() -> () with Console + Overflow =
        |    let a = next(next(Held.Held(Handle.Handle(1), 1)))
        |    Console.printLine(a.k.show())
        |    let b = next(Held.Held(Handle.Handle(2), 7))
        |    Console.printLine(b.k.show())
        |""".stripMargin
    val _ = check("rebuild_resource", source, "9\n0\nrelease 2\nrelease 1\n", in = modes ++ cellModes)
    val a = Backend.analyse(Native.compiled("rebuild_resource.fixed", source)).fold(ds => fail(s"$ds"), identity)
    assert(a.fns.exists(_.name == "made"), a.fns.map(_.name))
