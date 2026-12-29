package fixed.backend

import fixed.util.DiagCode

/** Constants as static data (`spec/compilation_model.md` Rule CM5.9, `spec/memory_management.md` Rule PR3.2.b); the
  * program `modes/constants` covers what each kind of value prints.
  */
class ConstantsSuite extends munit.FunSuite, EmitHarness:

  private val head = "use std.io.Console\n\ndata P:\n    P(x: f64, k: u64)\n\n"

  test("a table of records is static data: a program that reads it allocates and counts nothing"):
    val src = head + "let table: is Sequencing + Folding of P = [P.P(1.5, 2), P.P(-0.5, 3)]\n" +
      "fn main() -> () with Console = Console.printLine((table.fold(0.0, (a, p) -> a + p.x * p.k.toF64()) > 1.0).show())\n"
    val counts = check("constant_table", src, "true\n")
    modes.foreach(m => assertEquals(List("allocs", "dups", "drops").map(counts(m)), List(0L, 0L, 0L), m))
    val text = ir("constant_table", src, Mode.Default)
    assertEquals("(?m)^@static\\.\\d+ = private unnamed_addr constant ".r.findAllIn(text).size, 3)

  test("equal cells of two constants are one"):
    val src = head + "let a: List of P = [P.P(1.0, 1), P.P(1.0, 1)]\nlet b: List of P = [P.P(1.0, 1)]\n" +
      "fn main() -> () with Console =\n    Console.printLine(a.length().show())\n    Console.printLine(b.length().show())\n"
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
    val numbers = List("f64" -> "0.7, -2.45", "f32" -> "0.7, -2.45").map(floats -> _) ++
      List("u8" -> "200, 77", "i8" -> "-128, 77", "i64" -> "-9223372036854775808, 3", "u64" -> "3, 5").map(integers ->
        _)
    val cases = for case (ops, (t, args)) <- numbers; op <- ops yield (op, t, args)
    val (code, prints) = cases.zipWithIndex.map { case ((op, t, args), i) =>
      val result = if truths(op) then "bool" else t
      (
        s"fn f$i(x: $t, y: $t) -> $result = $op\nlet c$i: $result = f$i($args)\n",
        s"    Console.printLine(c$i.show())\n    Console.printLine(f$i($args).show())\n"
      )
    }.unzip
    val src = s"use std.io.Console\n\n${code.mkString}\nfn main() -> () with Console =\n${prints.mkString}"
    val (warnings, _) = Backend.build(Native.compiled("<unit>", src)).fold(ds => fail(ds.toString), identity)
    assertEquals(warnings, Nil)
    val (exit, out, err) = run("constant_ops", src, "", Mode.Default)
    assertEquals(exit, 0, err)
    val pairs = out.linesIterator.grouped(2).toList
    assertEquals(pairs.size, cases.size)
    pairs.zip(cases).foreach((lines, c) => assertEquals(lines.head, lines.last, c.toString))
