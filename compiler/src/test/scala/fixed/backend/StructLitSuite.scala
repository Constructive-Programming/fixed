package fixed.backend

import fixed.diagnostics.DiagCode

/** Typing, invariant checking, evaluation order and code generation for struct literals (`T { a: x, b: y }`)
  * and trailing field defaults on `satisfies` constructor mappings (Rule 8.1.a).
  */
class StructLitSuite extends munit.FunSuite, EmitHarness:

  private def errorCodes(src: String): List[DiagCode] =
    fixed.compileCode(src).diagnostics.filter(_.isError).map(_.code)

  test("struct literal constructs single-variant data in order and out of order preserving evaluation order"):
    val src =
      """use std.io.Console
        |
        |data Point of N(x: N, y: N)
        |data Box of A(inner: A)
        |
        |fn say(tag: String, v: u64) -> u64 with Console =
        |    Console.printLine(tag)
        |    v
        |
        |fn main() -> () with Console =
        |    let x = 3
        |    let y = 4
        |    let p1 = Point { x: x, y: y }
        |    let b = Box { inner: p1 }
        |    let p3 = Point { y: say("first", 20), x: say("second", 10) }
        |    Console.printLine(b.inner.x.show().concat(",").concat(b.inner.y.show()))
        |    Console.printLine(p3.x.show().concat(",").concat(p3.y.show()))
        |""".stripMargin
    check("struct_lit", src, "first\nsecond\n3,4\n10,20\n")

  test("struct literal reports unknown data, multi-variant data, unknown/duplicate/missing fields, and invariants"):
    val point = "data Point(x: u64, y: u64)\n"
    assertEquals(errorCodes("fn f() -> u64 = Nope { x: 1 }.x\n"), List(DiagCode.T001))
    assertEquals(
      errorCodes("data Two:\n    A(x: u64)\n    B\nfn f() -> Two = Two { x: 1 }\n"),
      List(DiagCode.T001)
    )
    assertEquals(errorCodes(point + "fn f() -> Point = Point { x: 1, y: 2, z: 3 }\n"), List(DiagCode.T001))
    assertEquals(errorCodes(point + "fn f() -> Point = Point { x: 1, x: 2, y: 3 }\n"), List(DiagCode.E099))
    assertEquals(errorCodes(point + "fn f() -> Point = Point { x: 1 }\n"), List(DiagCode.T006))
    val pos = "data Pos:\n    Pos(k: u64)\n    prop pos: forall (p: Self) -> p.k > 0\n"
    assertEquals(errorCodes(pos + "fn bad() -> Pos = Pos { k: 0 }\n"), List(DiagCode.E111))
    assertEquals(errorCodes(pos + "fn ok() -> Pos = Pos { k: 1 }\n"), Nil)

  test("Rule 8.1.a: omitted trailing field defaults are lowered in satisfies constructor mappings"):
    val src =
      """use std.io.Console
        |
        |cap Box:
        |    Self.fn empty -> Self
        |    fn read -> u64
        |
        |data Store(value: u64 = 42)
        |
        |Store satisfies Box:
        |    Store as empty
        |    fn read = self.value
        |
        |fn readBox(b: is Box) -> u64 = b.read()
        |
        |fn main() -> () with Console =
        |    let b = Box.empty
        |    Console.printLine(readBox(b).show())
        |""".stripMargin
    check("default_field", src, "42\n")
