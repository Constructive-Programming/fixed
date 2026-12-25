package fixed.backend

/** Which loops may run in parallel lanes, and that a program cannot tell that they do (`spec/quantities.md` Rule Q5.13,
  * `docs/plans/parallel-lanes.md`). The checked build runs each such loop in lanes, whatever it costs, one position at a
  * time; the plain one those worth it. `modes/lanes_aborts` is about aborts a handler sees.
  */
class LanesSuite extends munit.FunSuite, EmitHarness:

  private val types =
    header + "type Row = RandomAccess of (u64, u64) + Updating of (u64, u64)\n\ndata Q:\n    Q(a: u64, b: u64)\n\n" +
      "data L:\n    E\n    C(h: Q, t: L)\n\n"

  /** Why the array of the step `step`, whose program has the functions `before`, stays sequential; `None` if it does not. */
  private def refused(step: String, before: String = "", effects: String = "", n: String = "n"): Option[String] =
    val row = if effects.isEmpty then "" else s" with $effects"
    val src = types + before + s"fn row(n: u64, q: Q, xs: L) -> Row$row = Updating.tabulate($n, (i) -> $step)\n\n" +
      s"fn main() -> () with Console${if effects.isEmpty then "" else s" + $effects"} =\n" +
      "    Console.printLine(row(20, Q.Q(1, 2), L.C(Q.Q(3, 4), L.E)).size().show())\n"
    val a = Backend.analyse(Native.compiled("<unit>", src)).fold(ds => fail(s"lowering failed: $ds"), identity)
    Lanes.calls(Lending(a, frames = true, Backend.rc)).values.flatten.map(_.refused).toList.distinct match
      case List(why) => why
      case whys      => fail(s"one loop expected: $whys")

  test("Rule Q5.13.a: a step that only reads what the lanes share, and only aborts, may run in lanes"):
    val head = "fn head(xs: L) -> u64 =\n    match xs:\n        L.C(q, _) => q.a\n        L.E => 0\n\n"
    assertEquals(refused("i"), None)
    assertEquals(refused("i * q.a", effects = "Overflow"), None)
    assertEquals(refused("head(xs)", head), None)
    assertEquals(refused("head(L.C(Q.Q(i, i), L.E))", head), None)

  test("Rule Q5.13.a: a step that may diverge, writes, or counts a shared value stays sequential, with the reason"):
    val spin = "fn spin(n: u64) -> u64 with Diverge = if n == 7000: spin(n) else: n\n\n"
    val say = "fn say(n: u64) -> u64 with Console =\n    Console.printLine(\"x\")\n    n\n\n"
    val keep = "fn len(xs: L) -> u64 =\n    match xs:\n        L.C(_, t) => 1.wrappingAdd(len(t))\n        L.E => 0\n\n"
    List(
      refused("spin(i)", spin, "Diverge") -> "may diverge",
      refused("say(i)", say, "Console") -> "`printLine`, which is not for lanes",
      refused("len(L.C(q, L.E))", keep) -> "changes the count of",
      refused("i", n = "1") -> "one element at most"
    ).foreach((why, reason) => assert(why.exists(_.contains(reason)), s"$reason: $why"))

  /** `slow(i)`, slow enough that the plain build shares out the steps that call it too. */
  private val slow = types + "fn upto(n: u64) -> List of u64 =\n" +
    "    List.unfold(0, (i) -> if i >= n: List.Nil else: List.Cons(i, i + 1))\n\n" +
    "fn slow(i: u64) -> u64 = upto(20000).fold(i, (s, x) -> s.wrappingMul(31).wrappingAdd(x))\n\n"

  test("a panic in a lane is the program's: the lowest position's message, status 101"):
    val src = slow + "fn row(n: u64) -> Row with Overflow + DivideByZero =\n" +
      "    Updating.tabulate(n, (i) ->\n        let s = slow(i)\n" +
      "        if i < 90: s else: if i == 90: 5 / (i - 90) else: 0 - i\n    )\n\n" +
      "fn main() -> () with Console + Overflow + DivideByZero =\n    Console.printLine(row(200).size().show())\n"
    runs("lanes_panic", src, "", modes.flatMap(m => List(m -> false, m -> true))).foreach { (code, out, err) =>
      assertEquals((code, out), (101, ""), err)
      assert(err.contains("division by zero at lanes_panic.fixed"), err)
    }

  test("--no-parallel builds the same program without lanes"):
    val src = slow + "fn main() -> () with Console + OutOfBounds =\n" +
      "    let row = Updating.tabulate(200, (i) -> slow(i))\n" +
      "    Console.printLine(row.at(0).wrappingAdd(row.at(150)).wrappingAdd(row.at(199)).show())\n"
    val off = Mode.Default.copy(parallel = false)
    assertEquals(List(Mode.Default, off).map(ir("lanes_off", src, _).contains("@fx_lanes(")), List(true, false))
    assertEquals(
      runs("lanes_off", src, "", List(Mode.Default -> true, off -> true)).map(r => (r._1, r._2)).distinct.map(_._1),
      List(0)
    )
