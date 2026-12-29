package fixed.typer

import fixed.ast.Trees
import fixed.util.{DiagCode, SourceFile}
import fixed.{CompilationUnit, Compiler}

/** Constants, the top-level `let`s (`spec/type_system.md` Rule 5.13): what a use of one is, and what one may hold. */
class ConstantSuite extends munit.FunSuite:

  private def checked(code: String): CompilationUnit =
    Compiler.compile(CompilationUnit(SourceFile.fromString("<unit>", code)))

  /** The errors of `code`, each with the line it is on. */
  private def errors(code: String): List[(DiagCode, Int)] =
    checked(code).diagnostics.filter(_.isError).map(d => (d.code, code.take(d.span.start).count(_ == '\n') + 1))

  private def body(code: String, f: String) =
    checked(code).items.collectFirst { case d: Trees.FnDecl if d.name == f => d.body.map(Trees.bare) }.flatten

  test("a use of a literal constant is its literal, of the constant's type; one of another constant is a call"):
    val code = "let a: u8 = 8 * 2 - 17 / 2\nlet b: i64 = -a7\nlet a7: i64 = 7\nlet c: List of u64 = [1]\n" +
      "fn f() -> u8 = a\nfn g() -> i64 = b\nfn h() -> List of u64 = c\n"
    assertEquals(errors(code), Nil)
    assertEquals(body(code, "f").collect { case Trees.IntLit(v, _) => v }, Some(BigInt(8)))
    assertEquals(
      body(code, "g").collect { case Trees.UnaryOp(Trees.UnaryOperator.Neg, Trees.IntLit(v, _), _) => v },
      Some(BigInt(7))
    )
    assertEquals(body(code, "h").collect { case Trees.Apply(Trees.Ident(n, _), Nil, _) => n }, Some("c"))

  test("a name bound nearer than the constant is that binding: parameters, `let`, nested `fn`, patterns, lambdas"):
    val constant = "let a: List of u64 = [1]\ndata O:\n    S(v: u64)\n"
    List(
      "fn f(a: u64) -> u64 = a\n",
      "fn f() -> u64 =\n    let a = 3\n    a\n",
      "fn f() -> u64 =\n    fn a(n: u64) -> u64 = n\n    a(2)\n",
      "fn f(o: O) -> u64 = match o:\n    O.S(a) => a\n",
      "fn f(xs: List of u64) -> List of u64 = xs.map((a) -> a / 2)\n",
      "data D:\n    D(a: u64)\n    prop small: self.a < 9\n",
      "prop same: forall (a: u64) -> a == a\n"
    ).foreach(code => assertEquals(errors(constant + code), Nil, code))
    assertEquals(
      errors(constant + "fn f() -> u64 =\n    let b = a\n    let a = 3\n    b\n").map(_._1).distinct,
      List(DiagCode.T002)
    )

  test("a proof and the argument of a refinement see the number of a literal constant"):
    val code = "let width: u64 = 4 * 4\nfn below(n: u64) -> cap of u64 =\n    prop small: Self < n\n" +
      "fn cell(i: u64 is below(width)) -> u64 = i + width\n"
    assertEquals(errors(code + "fn f() -> u64 = cell(width - 1)\n"), Nil)
    assertEquals(errors(code + "fn f() -> u64 = cell(width)\n"), List((DiagCode.E107, 5)))

  test("a prop, an invariant and a proof about a quotient or a recursion see it too"):
    val code = "let width: u64 = 16\nprop inside: forall (x: u64) -> x < width - 1 implies x < width\n" +
      "data Row:\n    Row(at: u64)\n    prop small: self.at < width\n" +
      "fn below(n: u64) -> cap of u64 =\n    prop small: Self < n\n" +
      "fn cell(i: u64 is below(16)) -> u64 = i\nlet one: u64 = 1\nlet none: u64 = 0\n"
    List(
      "fn row(x: u64) -> Row = Row.Row(x % width)\n",
      "fn part(x: u64) -> u64 = if x < 256: cell(x / width) else: 0\n",
      "rec fn down(n: u64) -> u64 = if n == none: 0 else: down(n - one)\n"
    ).foreach(f => assertEquals(errors(code + f), Nil, f))
    assertEquals(errors(code + "fn row(x: u64) -> Row = Row.Row(x % 17)\n").map(_._1), List(DiagCode.E111))
    val verdicts = checked(code).props.filter(_.name == "inside").map(_.status)
    assertEquals(verdicts, List(fixed.prover.PropStatus.Proved))

  test("the lemmas of a program with a constant prove what they prove in one without"):
    val code = java.nio.file.Files.readString(java.nio.file.Path.of("bench/imaging/phantom_cone.fixed"))
    assertEquals(errors(code + "\nlet unused: u64 = 1\n"), Nil)

  test("a constant has no effect, does not depend on itself, is no function and has one type and one value"):
    assertEquals(
      errors("use std.io.Console\nlet a: () = Console.printLine(\"x\")\nfn main() -> () = a\n"),
      List((DiagCode.E080, 2))
    )
    val cycle = checked("let a: u64 = b\nlet b: u64 = a\nfn main() -> () = ()\n").diagnostics
    assertEquals(cycle.map(_.code), List(DiagCode.T027))
    assert(cycle.exists(_.suggestion.exists(_.contains("is a constant"))), cycle)
    assertEquals(errors("let a: List of u64 = [1]\nfn f() -> List of u64 = a()\n"), List((DiagCode.T007, 2)))
    assertEquals(errors("let a: u64 = 1\nlet a: u64 = 2\n"), List((DiagCode.T003, 2)))
    assertEquals(errors("let a: u64 = \"x\"\nfn f() -> u64 = a\n"), List((DiagCode.T002, 1)))

  test("a literal its type does not have is reported once, at the constant"):
    assertEquals(errors("let a: u8 = 300\nfn f() -> u8 = a\nfn g() -> u8 = a\n"), List((DiagCode.T023, 1)))
    assertEquals(errors("let a: u8 = 200 + 100\nfn f() -> u8 = a\n"), List((DiagCode.T025, 1)))
    assertEquals(errors("let a: u64 = 5 / 0\nfn f() -> u64 = a\n"), List((DiagCode.T025, 1)))
