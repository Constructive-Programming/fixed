package fixed.backend

/** A `fold` of cells that the same function makes ([[Spines]], `spec/compilation_model.md` Rule CM5.5). */
class SpinesSuite extends munit.FunSuite with EmitHarness:

  private val linear = header +
    """fn bytes(s: String) -> u64 = s.bytes().size()
      |data Two of E:
      |    End
      |    More(v: E, k: u64, next: Two of E)
      |fn text(t: Two of String) -> String = t.fold(() -> ".", (v, k, r) -> r.concat(v).concat(k.show()))
      |fn sum(t: Two of u64) -> u64 with Overflow = t.fold(() -> 0, (v, k, n) -> k + v + n)
      |fn most(t: Two of u64) -> u64 = t.fold(() -> 0, (_, k, n) -> if k > n: k else: n)
      |""".stripMargin

  private def two(cells: Int, field: Int => String): String = (0 until cells).foldRight("Two.End")((i, rest) =>
    s"Two.More(${field(i)}, i + $i, $rest)"
  )

  /** A `main` that gives `run` the length of the input. */
  private def main(effects: String): String =
    s"fn main() -> () with $effects + Decode = run(bytes(Console.readLine()))\n"

  private val rounds = 100
  private val apart = Mode.Default.copy(recursiveInline = false)
  private val all = modes ++ cellModes :+ apart

  /** `once(s, i)`, whose body is `body` after a list `t` of `cells`, and `go(n, s, 0)`, its sum for `i` from `n` to 1. */
  private def loop(name: String, field: String, cells: Int, body: String): String =
    s"""fn once$name(s: $field, i: u64) -> u64 with Overflow =
       |    let t = ${two(cells, _ => "s")}
       |    $body
       |rec fn go$name(n: u64, s: $field, acc: u64) -> u64 with Overflow =
       |    if n == 0: acc else: go$name(n - 1, s, acc + once$name(s, n))
       |""".stripMargin

  /** Whether `source` has a loop of a `fold` of known types after all passes on Core. */
  private def folds(source: String): Boolean =
    Backend.analyse(Native.compiled("spine_core.fixed", source))
      .fold(ds => fail(s"$ds"), _.fns.map(_.name).exists(f => f.contains("foldDown") && !f.startsWith("Two of E.")))

  test("Rule CM5.5: a list written out where it is folded makes no cell, for each length and number of folds"):
    val each = (for cells <- 1 to 5; reads <- 1 to 3 yield (cells, reads)).toList
    val fns =
      each.map((c, r) => loop(s"${c}x$r", "u64", c, List("sum(t)", "most(t)", "sum(t)").take(r).mkString(" + ")))
    val source = linear + fns.mkString + "fn run(five: u64) -> () with Console + Overflow =\n" +
      each.map((c, r) => s"    Console.printLine(go${c}x$r($rounds, five, 0).show())\n").mkString +
      main("Console + Overflow")
    val expected = each.map { (cells, reads) =>
      (1 to rounds).map { i =>
        val sum = (0 until cells).map(i + _ + 5).sum
        List(sum, i + cells - 1, sum).take(reads).sum
      }.sum
    }
    val counts = check("spine_each", source, expected.mkString("", "\n", "\n"), "input\n", all)
    assertEquals(counts(Mode.Default)("frame_allocs"), 0L)
    assert(counts(Mode.Default)("allocs") < each.size * 3, s"${counts(Mode.Default)}")
    assert(counts(apart)("allocs") > rounds * each.size, s"${counts(apart)}")
    assert(!folds(source))

  test("Rule CM5.5: a text in the list is shared with its reader and freed once"):
    val body = "bytes(text(t)) + sum2(t)"
    val source = linear +
      "fn sum2(t: Two of String) -> u64 with Overflow = t.fold(() -> 0, (v, k, n) -> bytes(v) + k + n)\n" +
      loop("", "String", 3, body) + "fn main() -> () with Console + Decode + Overflow =\n" +
      "    let s = Console.readLine()\n    Console.printLine(go(9, s, 0).show())\n    Console.printLine(s)\n"
    val shown = (i: Int) => (0 until 3).map(j => s"word${i + j}").mkString.length + 1
    val expected = (1 to 9).map(i => shown(i) + 12 + 3 * i + 3).sum
    val _ = check("spine_text", source, s"$expected\nword\n", "word\n", all)
    assert(!folds(source))

  test("Rule CM5.5: a list that is also kept stays as it is after its folds"):
    val source = linear +
      """fn both(s: String, i: u64) -> (String, Two of String) =
        |    let t = Two.More(s, i, Two.More("b", i, Two.End))
        |    (text(t).concat(text(t)), t)
        |fn main() -> () with Console + Decode =
        |    let s = Console.readLine()
        |    let (now, t) = both(s, 1)
        |    Console.printLine(now)
        |    let more = Two.More("c", 7, t)
        |    Console.printLine(text(more))
        |    Console.printLine(text(t))
        |""".stripMargin
    val _ = check("spine_kept", source, ".b1a1.b1a1\n.b1a1c7\n.b1a1\n", "a\n", all)

  test("Rule 7.4.a: the callbacks run from the last cell, and one that fails is the last to run"):
    val source = linear +
      """fn told(t: Two of u64) -> u64 with Console + Fail of String =
        |    t.fold(
        |        () ->
        |            Console.printLine("end")
        |            0,
        |        (v, k, r) ->
        |            Console.printLine(k.show())
        |            if v == k: Fail.fail("at ".concat(k.show())) else: k + r
        |    )
        |fn once(s: u64) -> String with Console =
        |    handle told(Two.More(s, 1, Two.More(s, 2, Two.More(s, 3, Two.End)))).show():
        |        Fail.fail(e) => e
        |fn run(five: u64) -> () with Console =
        |    Console.printLine(once(five))
        |    Console.printLine(once(five - 3))
        |    Console.printLine(once(five - 2))
        |""".stripMargin.replace(
        "k + r",
        "k.wrappingAdd(r)"
      ).replace("five - 3", "five.wrappingAdd(18446744073709551613)")
        .replace("five - 2", "five.wrappingAdd(18446744073709551614)") + main("Console")
    val expected = "end\n3\n2\n1\n6\nend\n3\n2\nat 2\nend\n3\nat 3\n"
    val _ = check("spine_order", source, expected, "input\n", all)

  test("Rule E3.6.b: a sum in a callback overflows at the cell where it did"):
    val source = linear +
      """fn safe(s: u64, k: u64) -> String =
        |    handle sum(Two.More(s, k, Two.More(s, 1, Two.End))).show():
        |        Overflow.overflow() => "over"
        |fn run(s: u64) -> () with Console =
        |    Console.printLine(safe(s.wrappingAdd(9223372036854775802), 0))
        |    Console.printLine(safe(s.wrappingAdd(9223372036854775802), 1))
        |""".stripMargin + main("Console")
    val half = (BigInt(1) << 63) - 1
    val _ = check("spine_overflow", source, s"${half * 2 + 1}\nover\n", "input\n", all)

  test("a handler that resumes twice from a callback has the rest of the fold each time"):
    val source = linear +
      """multishot effect Choice:
        |    fn choose() -> bool
        |fn some(t: Two of u64) -> u64 with Choice =
        |    t.fold(() -> 0, (v, k, r) -> if Choice.choose(): r.wrappingMul(10).wrappingAdd(k) else: r.wrappingAdd(v))
        |fn run(s: u64) -> () with Console =
        |    let r = handle some(Two.More(s, 1, Two.More(s, 2, Two.End))).show():
        |        Choice.choose() => resume(true).concat(" ").concat(resume(false))
        |    Console.printLine(r)
        |""".stripMargin + main("Console")
    val _ = check("spine_twice", source, "21 7 51 10\n", "input\n", all)

  test("a list whose folds would be too much code is built and folded in the loops"):
    val cells = 300
    val source = linear + loop("", "u64", cells, "sum(t)") +
      "fn run(s: u64) -> () with Console + Overflow = Console.printLine(go(2, s, 0).show())\n" +
      main("Console + Overflow")
    val expected = (1 to 2).map(i => (0 until cells).map(i + _ + 5).sum).sum
    val _ = check("spine_long", source, s"$expected\n", "input\n", all)
    assert(folds(source))

  test("a list that is only in part from this function is folded in the loops"):
    val source = linear +
      """fn on(t: Two of u64, s: u64) -> u64 with Overflow = sum(Two.More(s, 1, Two.More(s, 2, t)))
        |fn run(s: u64) -> () with Console + Overflow =
        |    let t = Two.More(s, 3, Two.End)
        |    Console.printLine(on(t, s).show())
        |    Console.printLine(on(Two.More(s, 4, t), s).show())
        |""".stripMargin + main("Console + Overflow")
    val _ = check("spine_part", source, "21\n30\n", "input\n", all)

  test("a list of lists, `para`, `map` and a function that takes its list apart itself"):
    val source = linear +
      """fn total(t: Two of Two of u64) -> u64 with Overflow = t.fold(() -> 0, (v, k, n) -> sum(v) + k + n)
        |fn tails(t: Two of u64) -> u64 with Overflow = t.para(() -> 0, (_, k, rest, n) -> k + sum(rest) + n())
        |rec fn last(t: Two of u64, or: u64) -> u64 =
        |    match t:
        |        Two.End => or
        |        Two.More(_, k, rest) => last(rest, k)
        |fn once(s: u64) -> u64 with Overflow =
        |    let t = Two.More(s, 1, Two.More(s, 2, Two.End))
        |    let more = t.map((v) -> v + 1)
        |    let all = Two.More(t, 10, Two.More(more, 20, Two.End))
        |    total(all) * 1000 + tails(t) * 100 + last(t, 0) * 10 + last(Two.End, 9) + sum(more)
        |fn run(s: u64) -> () with Console + Overflow =
        |    Console.printLine(once(s).show())
        |""".stripMargin + main("Console + Overflow")
    val expected = (13 + 15 + 30) * 1000 + (1 + 7 + 2) * 100 + 20 + 9 + 15
    val _ = check("spine_nested", source, s"$expected\n", "input\n", all)

  test("a function that fails after its `fold` stays a call, also in a handler that resumes twice"):
    val source = linear +
      """multishot effect Choice:
        |    fn choose() -> bool
        |effect Stuck:
        |    fn stuck() -> !
        |fn stop(t: Two of u64) -> () with Console + Stuck =
        |    Console.printLine(most(t).show())
        |    Stuck.stuck()
        |fn some(s: u64) -> u64 with Choice + Console + Stuck =
        |    if Choice.choose(): s
        |    else:
        |        stop(Two.More(s, 1, Two.More(s, 2, Two.End)))
        |        Console.printLine("not here")
        |        s
        |fn run(s: u64) -> () with Console =
        |    let r = handle some(s).show():
        |        Choice.choose() => resume(true).concat(" ").concat(resume(false))
        |        Stuck.stuck() => "failed"
        |    Console.printLine(r)
        |""".stripMargin + main("Console")
    val _ = check("spine_stops", source, "2\n5 failed\n", "input\n", all)
    assert(folds(source))

  test("nothing is put after a function that always overflows once its `fold` is unfolded"):
    val source = linear +
      """fn stop(t: Two of u64) -> () with Console + Overflow =
        |    Console.printLine(most(t).show())
        |    Overflow.overflow()
        |fn some(s: u64) -> u64 with Console + Overflow =
        |    stop(Two.More(s, 1, Two.More(s, 2, Two.End)))
        |    Console.printLine("not here")
        |    s
        |fn run(s: u64) -> () with Console =
        |    let r = handle some(s).show():
        |        Overflow.overflow() => "over"
        |    Console.printLine(r)
        |""".stripMargin + main("Console")
    val _ = check("spine_overflows", source, "2\nover\n", "input\n", all)
    assert(!folds(source))
    assert(!ir("spine_overflows", source, Mode.Default).contains("not here"))

  test("Rule CM5.8: a clone whose `fold` took the place of its only call is not unused"):
    val source = linear + "fn count(t: Two of E) -> u64 = t.fold(() -> 0, (_, _, n) -> n.wrappingAdd(1))\n" +
      "fn run(s: u64) -> () with Console = Console.printLine(count(Two.More(s, 1, Two.More(s, 2, Two.End))).show())\n" +
      main("Console")
    val _ = check("spine_generic", source, "2\n", "input\n", all)
    val a = Backend.analyse(Native.compiled("spine_generic.fixed", source)).fold(ds => fail(s"$ds"), identity)
    assertEquals(a.fns.map(_.name).filter(_.startsWith("count")), List("count"))
    assertEquals(a.candidates("count").map(_.reason), List(""))
