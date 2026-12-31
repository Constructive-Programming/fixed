package fixed.backend

/** The first round of a loop as a function of its own, with the checks that the later ones do without ([[FirstStep]],
  * `spec/compilation_model.md` Rule CM5.5): each program against a model that checks every round.
  */
class FirstStepSuite extends munit.FunSuite with EmitHarness:

  /** A loop of `n` rounds of `step` from `start`, of integer type `t`, and a `main` that prints what each case gives. */
  private def program(t: String, step: String, main: String, row: String = "Overflow") = header +
    s"""fn steps(n: u64, start: $t) -> $t with $row =
       |    Nat.unfold(n, (k, build) -> if k == 0: Nat.Zero else: Nat.Succ(build(k - 1)))
       |        .fold(() -> start, (acc) -> $step)
       |$main""".stripMargin

  private def caught(t: String, cases: List[(Int, BigInt)]) =
    s"fn safe(n: u64, start: $t) -> String =\n    handle steps(n, start).show():\n        Overflow.overflow() => \"no\"\n" +
      "fn main() -> () with Console =\n" +
      cases.map((n, s) => s"    Console.printLine(safe($n, $s))\n").mkString

  /** `n` rounds from `start`, each result of `step` in `[low, high]` or none at all. */
  private def model(n: Int, start: BigInt, low: BigInt, high: BigInt)(step: List[BigInt => BigInt]): String =
    (1 to n * step.size).foldLeft(Option(start)) { (acc, i) =>
      acc.map(step((i - 1) % step.size)).filter(v => low <= v && v <= high)
    }.fold("no")(_.toString)

  /** Whether the code of `source` has later rounds of their own, and how many checks they keep. */
  private def later(name: String, source: String): Option[Int] =
    val all = Native.definitions(ir(name, source, Mode.Default))
    all.collectFirst { case (f, (_, body)) if FirstStep.isLater(f) => body.split("with.overflow", -1).length - 1 }

  private val max = (BigInt(1) << 64) - 1
  private val last = BigInt("595056260442243600")

  test("Rule CM5.5: an unsigned loop fails in its first round exactly where it did, and never after it"):
    val starts = List(BigInt(0), BigInt(1), BigInt(1000002), BigInt(1000003), last, last + 1, max / 31 + 1, max)
    val cases = for n <- List(0, 1, 2, 3, 50); s <- starts yield (n, s)
    val source = program("u64", "(acc * 31 + 7) % 1000003", caught("u64", cases))
    val expected = cases.map((n, s) => model(n, s, 0, max)(List(_ * 31, _ + 7, _ % 1000003)))
    val _ = check("first_unsigned", source, expected.mkString("", "\n", "\n"), in = modes :+ unfused)
    assertEquals(later("first_unsigned", source), Some(0))

  test("Rule CM5.5: a signed loop, whose remainders have the sign of what is divided"):
    val (low, high) = (-(BigInt(1) << 63), (BigInt(1) << 63) - 1)
    val starts =
      List(BigInt(0), BigInt(-1), BigInt(5), low, low + 7, high, (low + 7) / 31, (low + 7) / 31 - 1, high / 31)
    val cases = for n <- List(0, 1, 2, 7); s <- starts yield (n, s)
    val source = program("i64", "(acc * 31 - 7) % 1009", caught("i64", cases))
    val expected = cases.map((n, s) => model(n, s, low, high)(List(_ * 31, _ - 7, _ % 1009)))
    val _ = check("first_signed", source, expected.mkString("", "\n", "\n"))
    assertEquals(later("first_signed", source), Some(0))

  test("Rule CM5.5: a negative remainder keeps the check that it can fail"):
    val cases = for n <- List(0, 1, 2, 3); s <- List(BigInt(0), BigInt(1), BigInt(-1)) yield (n, s)
    val source = program("i8", "(acc * 14 - 9) % 10", caught("i8", cases))
    val expected = cases.map((n, s) => model(n, s, -128, 127)(List(_ * 14, _ - 9, _ % 10)))
    assertEquals(expected(6), "no", "0, then -9, then -135")
    val _ = check("first_negative", source, expected.mkString("", "\n", "\n"))

  test("Rule CM5.5: a check that a later round can fail stays, in the later rounds too"):
    val main = caught("u8", List(2 -> 1, 3 -> 1, 9 -> 1, 1 -> 255, 1 -> 0, 0 -> 255))
    val wide = program("u8", "(acc * 7 + 5) % 100", main)
    val expected = List(2 -> 1, 3 -> 1, 9 -> 1, 1 -> 255, 1 -> 0, 0 -> 255)
      .map((n, s) => model(n, s, 0, 255)(List(_ * 7, _ + 5, _ % 100)))
    assert(expected.contains("no"), expected.toString)
    val _ = check("first_kept", wide, expected.mkString("", "\n", "\n"))
    assertEquals(later("first_kept", wide), None)
    val half = program("u8", "((acc * 5 + 7) % 11 * 30 + 5) % 100", main)
    val rounds = List[BigInt => BigInt](_ * 5, _ + 7, _ % 11, _ * 30, _ + 5, _ % 100)
    val kept = List(2 -> 1, 3 -> 1, 9 -> 1, 1 -> 255, 1 -> 0, 0 -> 255).map((n, s) => model(n, s, 0, 255)(rounds))
    val _ = check("first_half", half, kept.mkString("", "\n", "\n"))

  test("Rule CM5.5: an unhandled failure of the first round names its operation, after what was printed before"):
    val step = "\n        Console.printLine(\"round\")\n        (acc * 31 + 7) % 1000003\n    "
    val run = "fn main() -> () with Console + Overflow =\n    Console.printLine(steps(2, 5).show())\n" +
      s"    Console.printLine(steps(2, ${last + 1}).show())\n"
    val quiet = program("u64", "(acc * 31 + 7) % 1000003", run)
    val loud = program("u64", step, run, "Console + Overflow")
    for (name, source, before) <- List(("first_quiet", quiet, ""), ("first_loud", loud, "round\n")); mode <- modes do
      val (code, out, err) = run_(name, source, mode)
      assertEquals(code, 101, err)
      assertEquals(out, s"${before * 2}5029\n$before", mode)
      val line = source.linesIterator.indexWhere(_.contains("acc * 31")) + 1
      assert(err.contains(s"arithmetic overflow at $name.fixed:$line:"), err)

  private def run_(name: String, source: String, mode: Mode) = run(name, source, "", mode)

  test("Rule CM5.5: a divisor that is not a constant gives no range, and zero still stops the loop"):
    val source = header +
      """fn steps(n: u64, start: u64, m: u64) -> u64 with Arithmetic =
        |    Nat.unfold(n, (k, build) -> if k == 0: Nat.Zero else: Nat.Succ(build(k - 1)))
        |        .fold(() -> start, (acc) -> (acc * 31 + 7) % m)
        |fn safe(n: u64, start: u64, m: u64) -> String =
        |    handle steps(n, start, m).show():
        |        Overflow.overflow() => "no"
        |        DivideByZero.divideByZero() => "zero"
        |fn main() -> () with Console =
        |    Console.printLine(safe(0, 4, 0))
        |    Console.printLine(safe(1, 4, 0))
        |    Console.printLine(safe(3, 4, 10))
        |    Console.printLine(safe(2, 4, 18446744073709551615))
        |    Console.printLine(safe(1, 18446744073709551615, 0))
        |""".stripMargin
    val _ = check("first_divisor", source, "4\nzero\n5\n4068\nno\n")
    assertEquals(later("first_divisor", source), None)

  test("Rule CM5.4: the later rounds of a loop are as deep as the loop, so their requests weigh the same"):
    val fns = List("main" -> "fused.1", "fused.1" -> FirstStep.later("fused.1"), FirstStep.later("fused.1") -> "one")
      .map((f, g) =>
        Fn(f, Nil, CType.Unit, Expr.Let(Atom.Var("x", CType.Unit), Rhs.Call(g, Nil, false), Expr.Ret(Atom.UnitC)))
      )
    val depth = Versions.depths(fns)
    assertEquals(fns.map(f => depth.get(f.name)), List(Some(0), Some(1), Some(1)))

  test("Rule CM5.5: a long loop is not copied for one check"):
    val long = (1 to 60).map(i => s".wrappingAdd($i)").mkString
    val step = (tail: String) => s"((acc * 31 + 7) % 1000003)$tail"
    val main = caught("u64", List(0 -> 5, 3 -> 5))
    val cases = List(BigInt(5), model(3, 5, 0, max)(List(_ * 31, _ + 7, _ % 1000003, _ + 60 * 61 / 2)))
    val source = program("u64", step(long), main)
    val _ = check("first_long", source, cases.mkString("", "\n", "\n"))
    assertEquals(later("first_long", source), None)
    assertEquals(later("first_short", program("u64", step(".wrappingAdd(1)"), main)), Some(0))
