package fixed.backend

import fixed.diagnostics.DiagCode

/** The arithmetic effects at run time (`spec/effects.md` §3.6): the abort with its position and
  * status at `main`, handlers, members without effects, and fusion of steps proved in range.
  */
class ArithmeticRunSuite extends munit.FunSuite, EmitHarness:

  /** `line:column` of the first `op` in `src`. */
  private def at(src: String, op: String): String =
    val before = src.take(src.indexOf(op))
    s"${before.count(_ == '\n') + 1}:${before.length - before.lastIndexOf('\n')}"

  /** An expected panic (`spec/effects.md` Rule E3.6.j): its kind and the first `op` in the source,
    * the operation that raises it.
    */
  private case class Panic(kind: String, op: String)

  private def overflow(op: String) = Panic("arithmetic overflow", op)

  /** `src` aborts in every mode: status 101, `printed` on standard output and `panic` on standard error. With `plain`,
    * also in the plain build, whose IR differs in the linkage of its functions only: once for each way to panic.
    */
  private def aborts(name: String, src: String, printed: String, panic: Panic, plain: Boolean = false): Unit =
    val builds = modes.map(_ -> false) ++ modes.filter(_ => plain).map(_ -> true)
    val expected = s"fixed: panic: ${panic.kind} at $name.fixed:${at(src, panic.op)}\n"
    builds.zip(runs(name, src, "", builds)).foreach { case (build, (code, out, err)) =>
      assertEquals((code, out), (101, printed), s"$build: $err")
      assert(err.contains(expected), s"$build: $err")
    }

  test("Rule E3.6.j: an unhandled arithmetic effect ends the program with the operation's position, status 101"):
    val call = (fn: String, sig: String, body: String, args: String) =>
      header + s"fn $fn$sig = $body\n\nfn main() -> () with Console + ${sig.split(" with ").last} =\n" +
        s"    Console.printLine($fn($args).show())\n"
    aborts(
      "u8_edge",
      call("add", "(a: u8, b: u8) -> u8 with Overflow", "a + b", "200, 56"),
      "",
      overflow("a + b"),
      plain = true
    )
    aborts("i8_edge", call("dec", "(a: i8) -> i8 with Overflow", "a - 1", "-128"), "", overflow("a - 1"))
    aborts("u32_neg", call("neg", "(a: u32) -> u32 with Overflow", "-a", "1"), "", overflow("-a"))
    val min = "-9223372036854775808, -1"
    aborts("min_div", call("q", "(a: i64, b: i64) -> i64 with Arithmetic", "a / b", min), "", overflow("a / b"))
    aborts("min_rem", call("r", "(a: i64, b: i64) -> i64 with Arithmetic", "a % b", min), "", overflow("a % b"))
    aborts(
      "rem_zero",
      call("r", "(a: u64, b: u64) -> u64 with DivideByZero", "a % b", "7, 0"),
      "",
      Panic("integer division by zero", "a % b")
    )
    val folded = header + "fn sum(xs: List of u8) -> u8 with Overflow = xs.fold(0, (a, x) -> a + x)\n\n" +
      "fn main() -> () with Console + Overflow =\n    Console.printLine(sum([100, 100]).show())\n" +
      "    Console.printLine(sum([200, 100]).show())\n"
    aborts("in_fold", folded, "200\n", overflow("a + x"))

  test("Rule S4.16.b: an unhandled OutOfBounds from `at` ends the program with status 101"):
    val src = header + "data One:\n    One(value: u64)\n\nOne satisfies DenseIndexed of (u64, u64):\n" +
      "    fn size = 1\n    fn get(key: u64) = if key == 0: Optional.some(self.value) else: Optional.none\n" +
      "    assume prop validIndex\n\nfn main() -> () with Console + OutOfBounds =\n    Console.printLine(One.One(5).at(0).show())\n" +
      "    Console.printLine(One.One(5).at(1).show())\n"
    modes.foreach { mode =>
      val (code, out, err) = run("bounds", src, "", mode, false)
      assertEquals((code, out), (101, "5\n"), s"$mode: $err")
      assert(err.contains("fixed: panic: index out of bounds at "), s"$mode: $err")
    }

  test("in generic code the position is the generic operation's, through its table or in a clone"):
    val src = header + "fn twice(x: N is Numeric) -> N with Arithmetic = x + x\n\n" +
      "fn byte(x: u8) -> u8 = x\n\nfn main() -> () with Console + Arithmetic =\n" +
      "    Console.printLine(twice(byte(100)).show())\n    Console.printLine(twice(byte(200)).show())\n"
    aborts("generic_add", src, "200\n", overflow("x + x"))
    val lit = header + "fn more(x: N is Numeric) -> N with Arithmetic = x + 300\n\n" +
      "fn byte(x: u8) -> u8 = x\n\nfn main() -> () with Console + Arithmetic =\n" +
      "    Console.printLine(more(1).show())\n    Console.printLine(more(byte(1)).show())\n"
    aborts("generic_literal", lit, "301\n", overflow("300"))
    val conv = header + "fn conv(n: i64, x: N is Numeric) -> N with Arithmetic = N.fromI64(n)\n\n" +
      "fn byte(x: u8) -> u8 = x\n\nfn word(x: u64) -> u64 = x\n\nfn main() -> () with Console + Arithmetic =\n" +
      "    Console.printLine(conv(255, byte(1)).show())\n    Console.printLine(conv(300, byte(1)).show())\n"
    aborts("narrowing", conv, "255\n", overflow("N.fromI64(n)"))
    val unsigned = conv.replace("conv(300, byte(1))", "conv(-1, word(1))")
    aborts("to_unsigned", unsigned, "255\n", overflow("N.fromI64(n)"))
    val handled = header + "fn twice(x: N is Numeric) -> N with Arithmetic = x + x\n\n" +
      "fn halves(x: N is Numeric, y: N) -> N with Arithmetic = x / y + x % y\n\n" +
      "fn safeTwice(x: u8) -> u8 with Rounding =\n    handle twice(x):\n        Overflow.overflow() => 0\n\n" +
      "fn byte(x: u8) -> u8 = x\n\nfn main() -> () with Console + Arithmetic =\n" +
      "    Console.printLine(halves(byte(255), byte(16)).show())\n" +
      "    Console.printLine(safeTwice(byte(100)).show())\n    Console.printLine(safeTwice(byte(200)).show())\n"
    val _ = check("generic_handled", handled, "30\n200\n0\n")

  test("Rule CM4.6: a table entry checks at the position its caller passes; one level, two, a closure"):
    val twice = header + "fn twice(x: N is Numeric) -> N with Arithmetic = x + x\n\n" +
      "fn outer(x: N is Numeric) -> N with Arithmetic = twice(x) - x\n\n" +
      "fn byte(x: u8) -> u8 = x\n\nfn main() -> () with Console + Arithmetic =\n" +
      "    Console.printLine(outer(byte(100)).show())\n    Console.printLine(outer(byte(200)).show())\n"
    aborts("table_two", twice, "100\n", overflow("x + x"))
    val outer = twice.replace("x + x", "x * 1").replace("twice(x) - x", "twice(x) + x")
    aborts("table_outer", outer, "200\n", overflow("twice(x) + x"))
    val nested = header + "fn f(x: N is Numeric, y: N) -> N with Arithmetic = (x * y) + x\n\n" +
      "fn byte(x: u8) -> u8 = x\n\nfn main() -> () with Console + Arithmetic =\n" +
      "    Console.printLine(f(byte(10), byte(10)).show())\n    Console.printLine(f(byte(20), byte(20)).show())\n"
    aborts("table_nested", nested, "110\n", overflow("x * y"))
    val zero = header + "fn half(x: N is Numeric, y: N) -> N with Arithmetic = x / y\n\n" +
      "fn outer(x: N is Numeric, y: N) -> N with Arithmetic = half(x, y)\n\n" +
      "fn byte(x: u8) -> u8 = x\n\nfn main() -> () with Console + Arithmetic =\n" +
      "    Console.printLine(outer(byte(100), byte(5)).show())\n    Console.printLine(outer(byte(1), byte(0)).show())\n"
    aborts("table_zero", zero, "20\n", Panic("integer division by zero", "x / y"), plain = true)
    val closure = header +
      "fn total(xs: List of N, z: N is Numeric) -> N with Arithmetic = xs.fold(z, (a, b) -> a + b)\n\n" +
      "fn byte(x: u8) -> u8 = x\n\nfn main() -> () with Console + Arithmetic =\n" +
      "    Console.printLine(total([byte(100), byte(100)], byte(0)).show())\n" +
      "    Console.printLine(total([byte(200), byte(100)], byte(0)).show())\n"
    aborts("table_closure", closure, "200\n", overflow("a + b"), plain = true)

    /** A handler no reached code installs (the prelude's `arithmeticOrNone`, lowered for the table of `Numeric`
      * that the clone leaves unused) keeps the checks out of [[Aborts]]: the failing path ends the program itself.
      */
    assert(!ir("table_closure", closure, Mode.Default).contains("call void @fx_abort_arith"))
    val members = header + "fn neg(x: N is Numeric) -> N with Overflow = -x\n\n" +
      "fn sat(x: N is Numeric, y: N) -> N with DivideByZero = x.saturatingDiv(y)\n\n" +
      "fn small(x: i8) -> i8 = x\n\nfn main() -> () with Console + Arithmetic =\n" +
      "    Console.printLine(sat(small(-128), small(-1)).show())\n"
    aborts("table_negate", members + "    Console.printLine(neg(small(-128)).show())\n", "127\n", overflow("-x"))
    val zeroDivisor = members + "    Console.printLine(sat(small(1), small(0)).show())\n"
    aborts("table_saturating", zeroDivisor, "127\n", Panic("integer division by zero", "x.saturatingDiv(y)"))

    /** With a `handle` of `Overflow` in the program, every check aborts (`fx_abort_arith`) with it. */
    val handled = twice.replace(
      "fn byte",
      "fn safe(x: u8) -> u8 with Rounding =\n    handle twice(x):\n        Overflow.overflow() => 0\n\nfn byte"
    )
      .replace(
        "    Console.printLine(outer(byte(100))",
        "    Console.printLine(safe(byte(200)).show())\n    Console.printLine(outer(byte(100))"
      )
    aborts("table_handled", handled, "0\n100\n", overflow("x + x"), plain = true)

    /** Through the tables the position is an argument, never a global; only entries of members whose
      * row has an arithmetic effect take it, last but for the place of a result of unknown size.
      */
    modes.foreach(m => assert(!"store [^,]+, ptr @".r.findFirstIn(ir("table_two", twice, m)).isDefined, m))
    val code = ir("table_two", twice, Mode.NoSpecialise)
    assert(code.contains(s"c\"table_two.fixed:${at(twice, "x + x")}\\00\""), code)
    val params = (m: String) =>
      code.linesIterator.find(l => l.startsWith("define") && l.contains(s"@\"fx_u_u8.$m\"(")).map(_.takeWhile(_ != ')'))
    List("fromI64", "add", "sub", "div", "rem", "negate", "wrappingDiv", "wrappingRem", "saturatingDiv").foreach(m =>
      assert(params(m).exists(_.stripSuffix(", i64 %fx.result").endsWith("i64 %at.s")), s"$m: ${params(m)}")
    )
    List("wrappingAdd", "saturatingMul").foreach(m => assert(params(m).exists(!_.contains("%at")), m))

  test("a handler reached only through a closure or a table entry catches"):
    val src = header + "fn safe(x: u8) -> u8 =\n    handle x + x:\n        Overflow.overflow() => 0\n\n" +
      "fn sum(a: N is Numeric, b: N) -> N with Rounding = a.checkedAdd(b).fold((v) -> v, () -> a)\n\n" +
      "fn byte(x: u8) -> u8 = x\n\nfn each(xs: List of u8) -> u8 = xs.fold(1, (_acc, x) -> safe(x))\n\n" +
      "fn main() -> () with Console + Rounding =\n    Console.printLine(each([200]).show())\n" +
      "    Console.printLine(each([100]).show())\n    Console.printLine(sum(byte(200), byte(100)).show())\n" +
      "    Console.printLine(sum(byte(20), byte(10)).show())\n"
    val _ = check("arith_reached", src, "0\n200\n200\n30\n")
    modes.foreach(m => assert(ir("arith_reached", src, m).contains("call void @fx_abort_arith"), m))

  test("a fused loop's fold function aborts with its position; the loop is fused"):
    val src = header + "fn upto(n: u64) -> List of u64 =\n    List.unfold(0, (i, build) ->\n        if i >= n:\n" +
      "            List.Nil\n        else:\n            List.Cons(i, build(i + 1))\n    )\n\n" +
      "fn main() -> () with Console + Overflow =\n" +
      "    Console.printLine(upto(4).fold(1, (a, x) -> a * 4294967296 + x).show())\n"
    aborts("fused_fold", src, "", overflow("a * 4294967296"), plain = true)
    modes.foreach(m => assert(ir("fused_fold", src, m).contains("@\"fx_u_fused."), m))

  test("a handler turns an arithmetic effect into a value, also inside a fold; no check where proved"):
    val src = header +
      """|fn safe(a: i64, b: i64) -> i64 =
         |    handle a / b:
         |        Overflow.overflow() => -1
         |        DivideByZero.divideByZero() => 0
         |
         |fn total(xs: List of u8) -> u8 =
         |    handle xs.fold(0, (acc, x) -> acc + x):
         |        Overflow.overflow() => 255
         |
         |fn main() -> () with Console =
         |    Console.printLine(safe(7, 2).show())
         |    Console.printLine(safe(1, 0).show())
         |    Console.printLine(safe(-9223372036854775808, -1).show())
         |    Console.printLine(total([1, 2]).show())
         |    Console.printLine(total([200, 100]).show())
         |""".stripMargin
    val _ = check("arith_handled", src, "3\n0\n-1\n3\n255\n")
    val escaped = src.replace("fn main() -> () with Console =", "fn main() -> () with Console + Overflow =") +
      "    Console.printLine((total([1]) + 255).show())\n"
    aborts("arith_escaped", escaped, "3\n0\n-1\n3\n255\n", overflow("total([1]) + 255"))
    val proved = header + "fn dec(n: u64) -> u64 = if n == 0: 0 else: n - 1\n\n" +
      "fn main() -> () with Console = Console.printLine(dec(5).show())\n"
    val unproved = proved.replace(
      "n - 1",
      "n - 2"
    ).replace("dec(5)", "dec(5.saturatingSub(4))").replace("-> u64 =", "-> u64 with Overflow =")
      .replace("with Console =", "with Console + Overflow =")
    modes.foreach { m =>
      assert(!ir("arith_proved", proved, m).contains("with.overflow"), m)
      assert(
        ir("arith_unproved", unproved, m).contains("with.overflow"),
        s"$m: the unproved n - 2 lost its overflow check"
      )
    }

  test("Rule E3.6.e: a parameter's refinement, proved at every call, removes the check of its body; none keeps it"):
    val refined = header +
      "fn between(min: N is Ord, max: N) -> cap of N =\n    prop inRange: min <= Self && Self <= max\n\n" +
      "fn triple(n: u64 is between(0, 1000)) -> u64 = n * 3\n\n" +
      "fn main() -> () with Console = Console.printLine(triple(7).show())\n"
    val unrefined = refined.replace("n: u64 is between(0, 1000)) -> u64 =", "n: u64) -> u64 with Overflow =")
      .replace("triple(7)", "triple(7.saturatingAdd(0))")
      .replace("with Console =", "with Console + Overflow =")
    modes.foreach { m =>
      assert(!ir("refined_triple", refined, m).contains("with.overflow"), m)
      assert(ir("unrefined_triple", unrefined, m).contains("with.overflow"), s"$m: the unrefined n * 3 lost its check")
    }

  test("Rule 7.4.b.1, condition 4: a step proved in range is fused, one that may overflow is not"):
    val src = header + "fn upto(n: u64) -> List of u64 =\n    List.unfold(0, (i, build) ->\n        if i >= n:\n" +
      "            List.Nil\n        else:\n            List.Cons(i, build(i + 1))\n    )\n\n" +
      "fn doubling(n: u64) -> List of u64 with Overflow + Diverge =\n    List.unfold(1, (i, build) ->\n        if i >= n:\n" +
      "            List.Nil\n        else:\n            List.Cons(i, build(i * 2))\n    )\n\n" +
      "fn proved(n: u64) -> u64 with Overflow = upto(n).fold(0, (a, x) -> a + x)\n\n" +
      "fn unproved(n: u64) -> u64 with Overflow + Diverge = doubling(n).fold(0, (a, x) -> a + x)\n\n" +
      "fn halves(n: u64, k: u64) -> List of u64 with DivideByZero =\n    let m = n / k\n" +
      "    List.unfold(0, (i, build) -> if i >= m: List.Nil else: List.Cons(i, build(i + 1)))\n\n" +
      "fn quarters(n: u64) -> List of u64 =\n    let m = n / 4\n" +
      "    List.unfold(0, (i, build) -> if i >= m: List.Nil else: List.Cons(i, build(i + 1)))\n\n" +
      "fn checkedLet(n: u64) -> u64 with Arithmetic = halves(n, 4).fold(0, (a, x) -> a + x)\n\n" +
      "fn provedLet(n: u64) -> u64 with Overflow = quarters(n).fold(0, (a, x) -> a + x)\n\n" +
      "fn main() -> () with Console + Arithmetic + Diverge =\n    Console.printLine(proved(10).show())\n" +
      "    Console.printLine(unproved(100).show())\n" +
      "    Console.printLine(checkedLet(12).show())\n    Console.printLine(provedLet(12).show())\n"

    /** A builder's `let` that may abort (a checked division) would move past the caller's effects,
      * so its site is not fused; a division whose divisor is proved may (`Fusion.plain`).
      */
    val _ = check("fusion_proof", src, "45\n127\n3\n3\n")
    modes.foreach { m =>
      val fns = ir("fusion_proof", src, m).split("\ndefine ").map(f => f.takeWhile(_ != '(') -> f).toMap
      def named(f: String) = fns.find(_._1.matches(s"(?s).*@\"fx_u_$f(![0-9,]+)?\""))
      val fusing = (f: String) => named(f).exists(_._2.contains("@\"fx_u_fused."))
      assert(List("unproved", "checkedLet").forall(named(_).isDefined), m)
      assert(fusing("proved") && !fusing("unproved") && fusing("provedLet") && !fusing("checkedLet"), m)
    }

  test("wrapping and saturating members at every integer width's edges, through a table (Rule E3.6.i); handlers"):
    val members = List("Add" -> "hi one", "Sub" -> "lo one", "Mul" -> "hi two")
      .flatMap((m, a) => List(s"wrapping$m" -> a, s"saturating$m" -> a)) ++
      List(
        "saturatingMul" -> "lo minus",
        "wrappingNegate" -> "lo",
        "wrappingNegate" -> "hi",
        "saturatingNegate" -> "lo"
      ) ++
      List("wrappingDiv", "saturatingDiv", "wrappingRem").map(_ -> "lo minus")
    val calls = members.map((m, a) =>
      a.split(" ") match
        case Array(r, o) => s"$r.$m($o)"
        case _           => s"$a.$m"
    )
    val widths =
      for s <- List(true, false); b <- List(8, 16, 32, 64) yield
        val lo = if s then -(BigInt(1) << (b - 1)) else BigInt(0)
        (s"${if s then "i" else "u"}$b", lo, if s then -lo - 1 else (BigInt(1) << b) - 1, BigInt(if s then -1 else 1))
    val src = header +
      "fn edges(lo: N is Numeric + Show, hi: N, one: N, two: N, minus: N) -> String with DivideByZero =\n" +
      calls.map(c => s"$c.show()").mkString("    ", ".concat(\" \").concat(", ")" * (calls.size - 1) + "\n\n") +
      widths.map((t, _, _, _) => s"fn as_$t(x: $t) -> $t = x\n\n").mkString +
      "data Res of (E, A):\n    Ok(value: A)\n    Err(error: E)\n\nRes satisfies Result:\n    Ok as ok\n    Err as err\n\n" +
      "fn add8(a: u8, b: u8) -> u8 with Overflow = a + b\n\nfn quot(a: i64, b: i64) -> i64 with Console + DivideByZero =\n" +
      "    let r = a.saturatingDiv(b).wrappingRem(b)\n    Console.printLine(\"after\")\n    r\n\n" +
      "fn main() -> () with Console + DivideByZero =\n" +
      widths.map((t, lo, hi, m) => s"    Console.printLine(edges(as_$t($lo), $hi, 1, 2, $m))\n").mkString +
      "    Console.printLine(arithmeticOrNone(() -> add8(200, 56)).fold((v) -> v.show(), () -> \"none\"))\n" +
      "    Console.printLine(arithmeticOrError(() -> quot(7, 0)).fold((v) -> v.show(), (e) -> e.show()))\n" +
      "    Console.printLine(arithmeticOrError(() -> quot(7, 2)).fold((v) -> v.show(), (e) -> e.show()))\n" +
      "    Console.printLine(2.5.wrappingMul(4.0).saturatingAdd(0.5).show())\n"
    val expected = widths.map { (_, lo, hi, m) =>
      val value = Map("lo" -> lo, "hi" -> hi, "one" -> BigInt(1), "two" -> BigInt(2), "minus" -> m)
      members.map { (name, a) =>
        val vs = a.split(" ").toList.map(value)
        val exact = name.dropWhile(_.isLower) match
          case "Add" => vs(0) + vs(1)
          case "Sub" => vs(0) - vs(1)
          case "Mul" => vs(0) * vs(1)
          case "Div" => vs(0) / vs(1)
          case "Rem" => vs(0) % vs(1)
          case _     => -vs(0)
        if name.startsWith("wrapping") then (exact - lo).mod(hi - lo + 1) + lo else exact.max(lo).min(hi)
      }.mkString("", " ", "\n")
    }.mkString + "none\nDividedByZero\nafter\n1\n10.5\n"
    val _ = check("unchecked_members", src, expected)

  /** The two ways a `map` function with arithmetic gets an empty row and fuses (Rule 7.4.b.1,
    * condition 4; owner's decision of 2026-11-23): the prover proves its range, or the function
    * handles the effect itself (`arithmeticOrNone`) or uses a member without it (`wrappingMul`).
    * Fusion leaves the printed string alone: the `Maybe` of a handled element is its words (Rule CM3.9). Both modes specialize the handler callback. Unfused, the
    * list costs one `Cons` layer and cell per element. The specialized step needs no closure and
    * by default the layer is a frame cell ([[Steps]]), so only the cell is on the heap.
    * `run`'s `n` has no bound, so `x * 3` is not proved, though each `x` is below `n`.
    */
  private def arithmeticFusionTests(): Unit =
    val n = 1000L
    val variants = List(
      "x % 1000 * 3" -> Map(Mode.Default -> 1L, Mode.NoSpecialise -> 1L),
      "arithmeticOrNone(() -> x * 3).fold((v) -> v, () -> 0)" -> Map(Mode.Default -> 1L, Mode.NoSpecialise -> 1L),
      "x.wrappingMul(3)" -> Map(Mode.Default -> 1L, Mode.NoSpecialise -> 1L),
      "x * 3" -> Map(Mode.Default -> (n + 1), Mode.NoSpecialise -> (2 * n + 1))
    )
    variants.zipWithIndex.foreach { case ((f, allocs), i) =>
      test(s"a map function or step fuses only for proved, handled or wrapping arithmetic: $f"):
        val src = header + "fn upto(n: u64) -> List of u64 =\n" +
          "    List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i + 1)))\n\n" +
          s"fn run(n: u64) -> u64 with Overflow = upto(n).map((x) -> $f).fold(0, (a, x) -> a + x)\n\n" +
          s"fn main() -> () with Console + Overflow =\n    Console.printLine(run($n).show())\n"
        val counts = check(s"map_row_$i", src, "1498500\n")
        val layers = (m: Mode) => if f == "x * 3" && m == Mode.Default then n else 0L
        modes.foreach(m =>
          assertEquals((counts(m)("allocs"), counts(m)("frame_allocs")), (allocs(m), layers(m)), s"$m: $f")
        )

        /** The same function as an `unfold`'s step, which fuses or not alike, at the same cost; but the list is on the
          * frame by default ([[Frames]]), where the cells of the `map` above are reused in place, on the heap.
          */
        val step = f.replace("x", "i")
        val stepped = header + "fn count(n: u64) -> u64 with Overflow =\n    List.unfold(0, (i, build) -> " +
          s"if i >= n: List.Nil else: List.Cons($step, build(i + 1))).fold(0, (a, x) -> a + x)\n\n" +
          s"fn main() -> () with Console + Overflow =\n    Console.printLine(count($n).show())\n"
        val stepCounts = check(s"step_row_$i", stepped, "1498500\n")
        modes.foreach(m =>
          assertEquals(
            (stepCounts(m)("allocs"), stepCounts(m)("frame_allocs")),
            if f == "x * 3" && m == Mode.Default then (1L, 2 * n) else (allocs(m), layers(m)),
            s"$m: step $step"
          )
        )
    }

  arithmeticFusionTests()

  /** The element range as premise (`spec/effects.md` Rule E3.6.d): an element of `upto(n)` is below
    * `n`, so with `n` bounded by a guard `x * 3` is proved and the site fuses (1 allocation, the
    * printed string); without the guard (`run` above) it is not. `x + 1` needs no guard (`x < n`),
    * also where the list is passed to a consumer that folds it. The guard's other branch performs
    * `Overflow` itself, at its position (decision 8).
    */
  test("an element's range from its builder proves a map function in range, which then fuses"):
    val upto = header + "fn upto(n: u64) -> List of u64 =\n" +
      "    List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i + 1)))\n\n"
    val guarded = upto + "fn run(n: u64) -> u64 with Overflow =\n" +
      "    if n > u64.max / 3:\n        Overflow.overflow()\n    else:\n" +
      "        upto(n).map((x) -> x * 3).map((x) -> x + 1).fold(0, (a, x) -> a + x)\n\n" +
      "fn main() -> () with Console + Overflow =\n    Console.printLine(run(1000).show())\n"
    val counts = check("element_guarded", guarded, "1499500\n")
    modes.foreach(m => assertEquals(counts(m)("allocs"), 1L, m))
    val huge = guarded.replace("run(1000)", "run(u64.max)")
    modes.foreach { m =>
      val (code, out, err) = run("element_guard_aborts", huge, "", m)
      assertEquals((code, out), (101, ""), err)
      assert(
        err.contains(
          s"fixed: panic: arithmetic overflow at element_guard_aborts.fixed:${at(huge, "Overflow.overflow()")}\n"
        ),
        err
      )
    }
    val consumed = upto + "fn sum(xs: List of u64) -> u64 with Overflow = xs.fold(0, (a, x) -> a + x)\n\n" +
      "fn run(n: u64) -> u64 with Overflow = sum(upto(n).map((x) -> x + 1))\n\n" +
      "fn main() -> () with Console + Overflow =\n    Console.printLine(run(1000).show())\n"
    val consumedCounts = check("element_consumed", consumed, "500500\n")
    modes.foreach(m => assertEquals(consumedCounts(m)("allocs"), 1L, m))

  /** A row variable inside a data type (`Box of (() -> u64 with E)`) is not joined to the effects of
    * the function stored there, so its emptiness proves nothing: the `map` function that calls
    * `callBox` is not fused, and its prints all come before the fold's; likewise where a callback
    * of function type also met that row variable and left it empty (`callBoth`).
    */
  test("a row variable no callback can extend does not make a map function pure"):
    val src = header + "data Box of F:\n    Box(f: F)\n\nfn upto(n: u64) -> List of u64 =\n" +
      "    List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i + 1)))\n\n" +
      "fn callBox(b: Box of (() -> u64 with E)) -> u64 with E =\n    match b:\n        Box.Box(f) => f()\n\n" +
      "fn say(i: u64) -> u64 with Console =\n    Console.printLine(\"map \".concat(i.show()))\n    i\n\n" +
      "fn tell(acc: u64, x: u64) -> u64 with Console + Overflow =\n    Console.printLine(\"fold \".concat(x.show()))\n" +
      "    acc + x\n\nfn main() -> () with Console + Overflow =\n" +
      "    Console.printLine(upto(2).map((i) -> callBox(Box.Box(() -> say(i)))).fold(0, (a, x) -> tell(a, x)).show())\n"
    val _ = check("row_in_box", src, "map 0\nmap 1\nfold 0\nfold 1\n1\n")

    /** The same row variable also met, and left empty, by a callback of function type whose
      * effect the function handles (as `arithmeticOrNone` does).
      */
    val both = src.replace("callBox(Box.Box(() -> say(i)))", "guarded(() -> i * 3, Box.Box(() -> say(i)))") +
      "\nfn guarded(f: () -> u64 with Overflow + E, b: Box of (() -> u64 with E)) -> u64 with E =\n" +
      "    handle f():\n        Overflow.overflow() => 0\n        return(_v) => callBox(b)\n"
    val _ = check("row_in_box_met", both, "map 0\nmap 1\nfold 0\nfold 1\n1\n")

  test("a second clause of one operation and a second `return` are unreachable (W092): the first wins"):
    val src = header + "fn twice(x: u8) -> u8 with Overflow = x + x\n\n" +
      "fn pick(x: u8) -> u8 =\n    handle twice(x):\n        Overflow.overflow() => 1\n" +
      "        return(v) => v\n        Overflow.overflow() => 2\n        return(_v) => 9\n\n" +
      "fn main() -> () with Console =\n    Console.printLine(pick(1).show())\n    Console.printLine(pick(200).show())\n"
    val warned = Native.compiled("dup_clauses.fixed", src).diagnostics.map(d => (d.code, d.isError, d.span.start))
    def second(clause: String) = src.indexOf(clause, src.indexOf("return(v)"))
    assertEquals(
      warned,
      List((DiagCode.W092, false, second("return(_v)")), (DiagCode.W092, false, second("Overflow.overflow() => 2")))
    )
    val _ = check("dup_clauses", src, "2\n1\n")

  test("decision 8: `max` and `min` of each integer type (Limits); a value named like a type is the value"):
    val types = List("i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64")
    val lines = types.map(t => s"    Console.printLine($t.min.show().concat(\" \").concat($t.max.show()))\n").mkString
    val expected = types.map { t =>
      val bits = t.tail.toInt
      if t.head == 'i' then s"${-(BigInt(1) << (bits - 1))} ${(BigInt(1) << (bits - 1)) - 1}\n"
      else s"0 ${(BigInt(1) << bits) - 1}\n"
    }.mkString
    val _ = check("limits", header + "fn main() -> () with Console =\n" + lines, expected)
    val shadow = header + "fn twice(u64: String) -> String = u64.concat(u64)\n\n" +
      "fn main() -> () with Console =\n    Console.printLine(twice(\"ab\"))\n"
    val _ = check("limits_shadowed", shadow, "abab\n")
    val bad = fixed.driver.Compiler.compile(fixed.driver.CompilationUnit(fixed.source.SourceFile.fromString(
      "g.fixed",
      "fn g() -> f64 = f64.max\n"
    )))
    assertEquals(bad.diagnostics.map(d => (d.code, d.message)), List((DiagCode.T001, "not found: member max of f64")))

  test("Rule E3.6.e.4: a removal changes no code; a call one past the table's bound panics at the callee's site"):
    val src = header + "fn triple(n: u64) -> u64 with Overflow = n * 3\n\n" +
      "fn small(n: u64) -> u64 = if n < 1000: triple(n) else: 0\n\n" +
      "fn edge(n: u64) -> u64 with Overflow = if n <= 6148914691236517206: triple(n) else: 0\n\n" +
      "fn main() -> () with Console + Overflow =\n    Console.printLine(small(999).show())\n" +
      "    Console.printLine(edge(6148914691236517205).show())\n" +
      "    Console.printLine(edge(6148914691236517206).show())\n"
    aborts("table_edge", src, "2997\n18446744073709551615\n", overflow("n * 3"))

  test("Rule E3.6.e.4: a let's equality removes nothing at run time; one past the bound panics in the callee"):
    val src = header + "fn shadow(n: u8) -> u8 with Overflow =\n    let m = n + 100\n    m + 100\n\n" +
      "fn small(x: u8) -> u8 = if x <= 55: shadow(x) else: 0\n\n" +
      "fn main() -> () with Console + Overflow =\n    Console.printLine(small(55).show())\n" +
      "    Console.printLine(shadow(56).show())\n"
    aborts("table_let", src, "255\n", overflow("m + 100"))

  test("decision 8: an arithmetic operation performed by name panics at its position, with its kind"):
    val guard = (effect: String, op: String) =>
      header + s"fn check(n: u64) -> u64 with $effect =\n    if n > u64.max / 2:\n        $effect.$op()\n" +
        s"    else:\n        n\n\nfn main() -> () with Console + $effect =\n" +
        "    Console.printLine(check(5).show())\n    Console.printLine(check(u64.max).show())\n"
    aborts("named_overflow", guard("Overflow", "overflow"), "5\n", overflow("Overflow.overflow()"))
    val handled = guard("Overflow", "overflow").replace(
      "Console.printLine(check(u64.max).show())",
      "Console.printLine((handle check(u64.max):\n        Overflow.overflow() => 7\n    ).show())"
    )
    val _ = check("named_handled", handled, "5\n7\n")
    aborts(
      "named_zero",
      guard("DivideByZero", "divideByZero"),
      "5\n",
      Panic("integer division by zero", "DivideByZero.divideByZero()")
    )

  /** A program type's `Numeric` block over the field `n` of `data M: M(n: i64)`; [[generic]] makes it `W of A`'s. */
  private val numeric =
    val binary = List("add", "sub", "mul").map(m => s"fn $m(other: M) -> M with Overflow = M.M(self.n.$m(other.n))") ++
      List("div", "rem").map(m => s"fn $m(other: M) -> M with Arithmetic = M.M(self.n.$m(other.n))") ++
      List("Add", "Sub", "Mul").flatMap(m =>
        List("wrapping", "saturating").map(k => s"fn $k$m(other: M) -> M = M.M(self.n.$k$m(other.n))")
      ) ++ List("wrappingDiv", "wrappingRem", "saturatingDiv")
        .map(m => s"fn $m(other: M) -> M with DivideByZero = M.M(self.n.$m(other.n))")
    val unary = List("negate -> M with Overflow", "wrappingNegate -> M", "saturatingNegate -> M")
      .map(m => s"fn $m = M.M(self.n.${m.takeWhile(_ != ' ')}())")
    "M satisfies Numeric:\n    Self.fn fromI64(n: i64) -> M with Overflow = M.M(n)\n" +
      (binary ++ unary).map("    " + _ + "\n").mkString + "\n"

  private val generic = numeric.replace("M satisfies", "W satisfies").replace("other: M", "other: Self")
    .replace("-> M", "-> Self").replace(
      "M.M(n)",
      "W.W(lift(n))"
    ).replace("M.M(", "W.W(").replace("self.n.", "self.a.").replace("other.n)", "other.a)")

  test("§4.9: a program's Numeric type runs: an immediate, a generic one, in generic code and in guards"):
    val use = "fn twice(a: T is Numeric) -> T with Arithmetic = a + a * 2\n\n"
    val m = header + "data M:\n    M(n: i64)\n\n" + numeric + use +
      "fn f(m: M) -> u8 with Overflow =\n    match m:\n        x if x - 1 == (3 is M) => 2\n" +
      "        x if (x + x * 2).n > 10 => 1\n        M.M(k) if -m == M.M(k) => 3\n        _ => 0\n\n" +
      "fn main() -> () with Console + Overflow + Arithmetic =\n    let x = 5 is M\n" +
      "    Console.printLine((twice(x) - -x / (3 is M) % x).n.show())\n" +
      "    let c = match x.checkedAdd(M.M(9223372036854775807)):\n" +
      "        Maybe.Just(v) => v.n.show()\n        Maybe.Nothing => \"none\"\n    Console.printLine(c)\n" +
      "    Console.printLine(f(5 is M).show().concat(f(4 is M).show()).concat(f(0 is M).show()))\n" +
      "    Console.printLine(f(M.M(1)).show())\n"
    val _ = check("numeric_immediate", m, "16\nnone\n123\n0\n")
    assert(ir("numeric_immediate", m, Mode.Default).contains("@\"fx_u_M satisfies Numeric: add\"(i64"), "M is an i64")
    val w = header + "data W of (A is Numeric):\n    W(a: A)\n\n" + generic + use +
      "fn lift(n: i64) -> T is Numeric with Arithmetic = T.fromI64(n)\n\n" +
      "fn main() -> () with Console + Overflow + Arithmetic =\n    let x = W.W(5 is i32)\n" +
      "    Console.printLine((twice(x) - -x / W.W(3) % x).a.show())\n    let u = (7 is W of u8) + 1\n" +
      "    Console.printLine(u.a.show())\n    let c = match u.checkedMul(W.W(200)):\n" +
      "        Maybe.Just(v) => v.a.show()\n        Maybe.Nothing => \"none\"\n    Console.printLine(c)\n"
    val _ = check("numeric_generic", w, "16\n8\nnone\n")
    aborts(
      "numeric_guard",
      m.replace("f(M.M(1))", "f(M.M(4611686018427387904))"),
      "16\nnone\n123\n",
      overflow("self.n.mul")
    )

  test("Rule E3.6.d: a Parsed pattern's premise on a let the program's own Result type represents, as run"):
    val src = header + "data Outcome of (E, A):\n    Failure(error: E)\n    Success(value: A)\n\n" +
      "Outcome satisfies Result:\n    Success as ok\n    Failure as err\n\n" +
      "fn h(s: String) -> u8 =\n    let r = u8.parse(s)\n    match r:\n        Parsed.Err(_) => 0\n" +
      "        Parsed.Ok(v) if v > 250 => v - 251\n        Parsed.Ok(v) => v + 5\n\n" +
      "fn main() -> () with Console =\n    Console.printLine(h(\"255\").show())\n" +
      "    Console.printLine(h(\"7\").show())\n    Console.printLine(h(\"x\").show())\n"
    val _ = check("parsed_premise", src, "4\n12\n0\n")
