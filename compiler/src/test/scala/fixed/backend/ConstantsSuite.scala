package fixed.backend

import fixed.diagnostics.DiagCode

/** Constants as static data (`spec/compilation_model.md` Rule CM5.9, `spec/memory_management.md` Rule PR3.2.b); the
  * program `modes/constants` covers what each kind of value prints.
  */
class ConstantsSuite extends munit.FunSuite, EmitHarness:

  private val head = "use std.io.Console\n\ndata P:\n    P(x: f64, k: u64)\n\n"

  test("a table of records is static data: a program that reads it allocates and counts nothing"):
    val src = head + "let table: is Sequencing + Folding of P = [P.P(1.5, 2), P.P(-0.5, 3)]\n" +
      "fn main() -> () with Console + Rounding = Console.printLine((table.fold(0.0, (a, p) -> a + p.x * p.k.toF64()) > 1.0).show())\n"
    val counts = check("constant_table", src, "true\n")
    modes.foreach(m => assertEquals(List("allocs", "dups", "drops").map(counts(m)), List(0L, 0L, 0L), m))
    val text = ir("constant_table", src, Mode.Default)
    assertEquals("(?m)^@static\\.\\d+ = private unnamed_addr constant ".r.findAllIn(text).size, 3)

  test("Rule 5.1.2: the body fixes the type of a constant or a `fn` whose type is a bound"):
    val src = """use std.io.Console
      |
      |data Time:
      |    Time(m: u64)
      |
      |Time satisfies Show:
      |    fn show -> String = self.m.show().concat("m")
      |
      |let limit: is Show = 120
      |let on: is Show = true
      |let ratio: is Show = 1.5
      |let city: is Show = "Wien"
      |let time: is Show = Time.Time(5)
      |let same: is Show = limit
      |let both: is Show + Eq = 7
      |let some: is Folding of (is Show) = [1, 2, 3]
      |let times: is Folding of (is Show) = [Time.Time(1), Time.Time(2)]
      |let sums: is Folding of u64 = [1, 2, 3]
      |
      |fn small(b: bool) -> is Show = if b: 1 else: 2
      |fn given(x: T is Show) -> is Show = x
      |
      |fn main() -> () with Console =
      |    let shown = [limit.show(), on.show(), ratio.show(), city.show(), time.show(), same.show(), both.show()]
      |    Console.printLine(shown.fold("", (s, t) -> s.concat(t).concat(" ")))
      |    Console.printLine(some.fold("", (s, t) -> s.concat(t.show())))
      |    Console.printLine(times.fold("", (s, t) -> s.concat(t.show())))
      |    Console.printLine(sums.fold(0, (a, b) -> a.wrappingAdd(b)).show())
      |    Console.printLine(small(true).show().concat(given(5).show()).concat(given("a").show()))
      |""".stripMargin
    check("constant_bounds", src, "120 true 1.5 Wien 5m 120 7 \n123\n1m2m\n6\n15a\n")

  test("a value of another type than the one a bound is given is B005, never code that misreads it"):
    val cap = "cap Named:\n    fn named -> is Show\n\nu64 satisfies Named:\n    fn named -> is Show = self\n\n"
    val places = List(
      "data B:\n    B(x: is Show)\n\nfn v() -> String = match B.B(120): B.B(x) => x.show()\n" -> "i64",
      cap + "fn v() -> String = (3 is u64).named().show()\n" -> "u64",
      "fn v() -> String =\n    fn g(n: u64) -> is Show = n\n    g(3).show()\n" -> "u64"
    )
    places.foreach { (code, t) =>
      val src = s"use std.io.Console\n\n$code\nfn main() -> () with Console = Console.printLine(v())\n"
      val problems = Backend.build(Native.compiled("<unit>", src)).fold(identity, _ => Nil).filter(_.isError)
      assertEquals(problems.map(_.code).distinct, List(DiagCode.B005), code)
      assert(problems.head.message.startsWith(s"a value of type $t where the type is `is Show`"), problems.head.message)
    }

  test("Rule 6.5.5.a: a Json number is the decimal the program builds it from, and E064 where nothing chooses"):
    val show = "fn show(j: Json) -> String = match j:\n    Json.Number(n) => n.show()\n    _ => \"other\"\n\n"
    val main = "fn main() -> () with Console + Arithmetic = Console.printLine(show(%s))\n"
    def src(body: String, arg: String) = s"use std.io.Console\n\n$show$body${main.format(arg)}"
    val text =
      "match Decimal64.parse(\"0.12345678901234567890\"):\n    Parsed.Ok(v) => v\n    Parsed.Err(_) => Decimal64.fromI64(0)"
    check(
      "json_decimal64",
      src(s"fn d() -> Decimal64 with Rounding = $text\n\n", "Json.Number(d())"),
      "0.1234567890123457\n"
    )
    val e064 = (body: String, arg: String) =>
      Backend.build(Native.compiled("<unit>", src(body, arg))).fold(identity, _ => Nil).filter(_.isError)
    val unchosen = List(
      "" -> "Json.Null",
      "fn b() -> Json = Json.Number(BigDecimal.fromI64(2))\n\n" -> "Json.Number(Decimal64.fromI64(1))",
      "fn s() -> is Decimal + Show with Rounding = Decimal.fromU64(7)\n\n" -> "Json.Null"
    )
    unchosen.foreach { (body, arg) =>
      val problems = e064(body, arg)
      assertEquals(problems.map(_.code).distinct, List(DiagCode.E064), body + arg)
      assert(problems.head.message.contains("(BigDecimal, Decimal64)"), problems.head.message)
    }
    val exact = "fn s() -> is ExactDecimal + Show with Rounding = ExactDecimal.fromU64(7)\n\n"
    check("exact_decimal", src(exact, "Json.Number(BigDecimal.fromU64(s().toU64().fold((n) -> n, () -> 0)))"), "7\n")

  test("equal cells of two constants are one"):
    val src = head + "let a: List of P = [P.P(1.0, 1), P.P(1.0, 1)]\nlet b: List of P = [P.P(1.0, 1)]\n" +
      "fn main() -> () with Console =\n    Console.printLine(a.size().show())\n    Console.printLine(b.size().show())\n"
    val text = ir("constant_shared", src, Mode.Default)
    assertEquals("(?m)^@static\\.\\d+ = ".r.findAllIn(text).size, 3)

  test("a constant that the compiler cannot compute is W115 with the reason, and only where the program uses it"):
    def warnings(constants: String, use: String) =
      val u = Native.compiled(
        "<unit>",
        s"use std.io.Console\n\n$constants\nfn main() -> () with Console = Console.printLine($use)\n"
      )
      Backend.build(u).fold(ds => fail(ds.toString), _._1).map(d => (d.code, d.message))
    assertEquals(
      warnings("let a: String = \"x\".concat(\"y\")\nlet b: String = \"x\".concat(\"z\")\n", "a"),
      List((DiagCode.W115, "`a` is evaluated at each use, not once: it calls `concat`"))
    )
    val long = "rec fn count(n: u64, a: u64) -> u64 = if n == 0: a else: count(n - 1, a.wrappingAdd(n))\n"
    assertEquals(
      warnings(long + "let a: u64 = count(10000000, 0)\n", "a.show()").map(_._2),
      List("`a` is evaluated at each use, not once: it takes more than 5000000 steps")
    )
    assertEquals(warnings(long + "let a: u64 = count(1000, 0)\n", "a.show()"), Nil)
    val shared = "data T:\n    L\n    N(l: T, r: T)\n" +
      "rec fn full(n: u64) -> T =\n    if n == 0: T.L\n    else:\n        let t = full(n - 1)\n        T.N(t, t)\n" +
      "rec fn left(t: T) -> u64 = match t:\n    T.L => 0\n    T.N(l, _) => left(l).wrappingAdd(1)\n"
    assertEquals(
      warnings(shared + "let a: T = full(60)\n", "left(a).show()").map(_._2),
      List("`a` is evaluated at each use, not once: it has more than 10000 cells")
    )

  test("a long list is one constant"):
    val src = head +
      "rec fn down(n: u64) -> List of u64 = if n == 0: List.Nil else: List.Cons(n, down(n - 1))\n" +
      "let a: List of u64 = down(9999)\n" +
      "fn main() -> () with Console =\n    Console.printLine(a.fold(0, (s, i) -> s.wrappingAdd(i)).show())\n"
    val (_, counts) = check("constant_long", src, "49995000\n").head
    assertEquals(counts("allocs"), 1L)

  test("the compiler computes what the program does: each operation in a constant and in a function"):
    val floats = List("x + y", "x - y", "x * y", "x / y", "-x", "x.sqrt()", "y.floor()", "y.abs()", "x.ieeeLt(y)")
    val integers = List("x.wrappingAdd(y)", "x.wrappingSub(y)", "x.wrappingMul(y)", "x < y", "x >= y", "x / 7", "x % 7")
    val truths = Set("x.ieeeLt(y)", "x < y", "x >= y")
    val rounds = Set("x + y", "x - y", "x * y", "x / y", "x.sqrt()")
    val numbers = List("f64" -> "0.7, -2.45", "f32" -> "0.7, -2.45").map(floats -> _) ++
      List("u8" -> "200, 77", "i8" -> "-128, 77", "i64" -> "-9223372036854775808, 3", "u64" -> "3, 5").map(integers ->
        _)
    val cases = for case (ops, (t, args)) <- numbers; op <- ops yield (op, t, args)
    val (code, prints) = cases.zipWithIndex.map { case ((op, t, args), i) =>
      val result = if truths(op) then "bool" else t
      (
        s"fn f$i(x: $t, y: $t) -> $result${if rounds(op) then " with Rounding" else ""} = $op\nlet c$i: $result = f$i($args)\n",
        s"    Console.printLine(c$i.show())\n    Console.printLine(f$i($args).show())\n"
      )
    }.unzip
    val src = s"use std.io.Console\n\n${code.mkString}\nfn main() -> () with Console + Rounding =\n${prints.mkString}"
    val (warnings, _) = Backend.build(Native.compiled("<unit>", src)).fold(ds => fail(ds.toString), identity)
    assertEquals(warnings, Nil)
    val (exit, out, err) = run("constant_ops", src, "", Mode.Default)
    assertEquals(exit, 0, err)
    val pairs = out.linesIterator.grouped(2).toList
    assertEquals(pairs.size, cases.size)
    pairs.zip(cases).foreach((lines, c) => assertEquals(lines.head, lines.last, c.toString))

  test("an array is computed, read, written and kept as static data"):
    val src = """use std.io.Console
      |
      |let squares: Array of u64 = Updating.tabulate(6, (i) -> i.wrappingMul(i))
      |let sines: Array of f64 = Updating.tabulate(4, (i) -> i.toF64().sin())
      |let halves: Array of f32 = Updating.tabulate(3, (i) -> i.toF32() / 2.0)
      |let flags: Array of bool = Updating.tabulate(10, (i) -> i % 3 == 0)
      |let small: Array of i8 = Updating.tabulate(3, (i) -> if i == 0: -128 else: 7)
      |let nine: u64 = squares.at(3)
      |data T:
      |    T(k: u64, a: Array of u16)
      |let boxed: T = T.T(4, Updating.tabulate(3, (i) -> if i == 2: 65535 else: 1))
      |
      |rec fn cross(a: Array of bool, i: u64, p: u64) -> Array of bool with Diverge + Overflow =
      |    if i < a.size(): cross(a.set(i, false), i + p, p) else: a
      |rec fn sieve(a: Array of bool, p: u64) -> Array of bool with Diverge + Overflow + OutOfBounds =
      |    if p * p >= a.size(): a
      |    else if a.at(p): sieve(cross(a, p * p, p), p + 1)
      |    else: sieve(a, p + 1)
      |rec fn count(a: Array of bool, i: u64, n: u64) -> u64 with Diverge + Overflow + OutOfBounds =
      |    if i < a.size(): count(a, i + 1, if a.at(i): n + 1 else: n) else: n
      |let primes: Array of bool = sieve(Updating.tabulate(10000, (i) -> i > 1), 2)
      |let many: u64 = count(primes, 0, 0)
      |fn low(n: u64) -> cap of u64 =
      |    prop small: Self < n
      |fn cell(i: u64 is low(many)) -> u64 = i
      |
      |fn main() -> () with Console + OutOfBounds =
      |    Console.printLine(squares.at(5).show())
      |    Console.printLine(sines.at(1).show())
      |    Console.printLine(halves.at(1).show())
      |    Console.printLine(flags.at(9).show())
      |    Console.printLine(flags.at(8).show())
      |    Console.printLine(small.at(0).show())
      |    Console.printLine(nine.show())
      |    Console.printLine(cell(1228).show())
      |    Console.printLine(primes.at(9973).show())
      |    Console.printLine(squares.set(1, 77).at(1).show())
      |    Console.printLine(squares.at(1).show())
      |    Console.printLine(boxed.a.at(2).show())
      |""".stripMargin
    val out = "25\n0.8414709848078965\n0.5\ntrue\nfalse\n-128\n9\n1228\ntrue\n77\n1\n65535\n"
    val counts = check("constant_arrays", src, out)
    assertEquals(counts(Mode.Default)("allocs") > 0, true)
    val text = ir("constant_arrays", src, Mode.Default)
    assert(text.contains("i64 6, [6 x i64] [i64 0, i64 1, i64 4, i64 9, i64 16, i64 25], i8 0 }>"), "static array")

  test("an array too large for the program's data is left to each use"):
    val src = "use std.io.Console\nlet a: Array of u64 = Updating.tabulate(200000, (i) -> i)\n" +
      "fn main() -> () with Console = Console.printLine(a.size().show())\n"
    assertEquals(
      Backend.build(Native.compiled("<unit>", src)).fold(ds => fail(ds.toString), _._1).map(_.message),
      List("`a` is evaluated at each use, not once: it has an array of more than 1048576 bytes")
    )
