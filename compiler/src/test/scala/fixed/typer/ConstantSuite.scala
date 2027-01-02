package fixed.typer

import fixed.SlowTests
import fixed.ast.Trees
import fixed.diagnostics.DiagCode
import fixed.driver.{CompilationUnit, Compiler}
import fixed.source.SourceFile

/** Constants, the top-level `let`s (`spec/type_system.md` Rule 5.13): what a use of one is, and what one may hold. */
class ConstantSuite extends SlowTests:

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
    val code = java.nio.file.Files.readString(java.nio.file.Path.of("bench/programs/arrays/phantom_cone.fixed"))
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

  test("Rule 5.1.2: the values of an anonymous result have one type; a named type parameter is the caller's"):
    assertEquals(errors("fn f(b: bool) -> is Show = if b: 1 else: 2\nlet a: is Show = 120\n"), Nil)
    assertEquals(errors("fn f(b: bool) -> is Show = if b: 1 else: \"a\"\n"), List((DiagCode.T002, 1)))
    assertEquals(errors("let a: is Folding of (is Show) = [1, 2]\n"), Nil)
    assertEquals(errors("let a: is Folding of (T is Show) = [1, 2]\n"), List((DiagCode.T010, 1)))
    assertEquals(errors("let a: is Show = 120\nfn f() -> u64 = a\n"), List((DiagCode.T002, 2)), "it stays opaque")

  test("a literal its type does not have is reported once, at the constant"):
    assertEquals(errors("let a: u8 = 300\nfn f() -> u8 = a\nfn g() -> u8 = a\n"), List((DiagCode.T023, 1)))
    assertEquals(errors("let a: u8 = 200 + 100\nfn f() -> u8 = a\n"), List((DiagCode.T025, 1)))
    assertEquals(errors("let a: u64 = 5 / 0\nfn f() -> u64 = a\n"), List((DiagCode.T025, 1)))

  private val loops =
    """rec fn gcd(a: u64, b: u64) -> u64 with Diverge + DivideByZero = if b == 0: a else: gcd(b, a % b)
      |rec fn spin(n: u64) -> u64 with Diverge = spin(n)
      |rec fn deep(n: u64) -> u64 with Diverge = deep(n.wrappingAdd(1)).wrappingAdd(1)
      |fn part(a: u64, b: u64) -> u64 with DivideByZero = a / b
      |fn plus(a: u8, b: u8) -> u8 with Overflow = a + b
      |fn low(n: u64) -> cap of u64 =
      |    prop small: Self < n
      |""".stripMargin

  /** The errors of `code` after [[loops]], each with its line in `code`, from 1. */
  private def after(code: String) = errors(loops + code).map((c, line) => (c, line - loops.count(_ == '\n')))

  test("a constant may loop and do arithmetic that aborts: the compiler runs it, and its value is a literal"):
    val code =
      "let step: u64 = gcd(48, 36)\nlet twice: u64 = step * 2 + gcd(9, 6)\nlet big: bool = twice > gcd(100, 75)\n" +
        "fn cell(i: u64 is low(twice)) -> u64 = i\nfn f() -> u64 = step\nfn g() -> bool = big\n"
    assertEquals(after(code + "fn h() -> u64 = cell(26)\n"), Nil)
    assertEquals(after(code + "fn h() -> u64 = cell(27)\n"), List((DiagCode.E107, 7)))
    assertEquals(body(loops + code, "f").collect { case Trees.IntLit(v, _) => v }, Some(BigInt(12)))
    assertEquals(body(loops + code, "g").collect { case Trees.BoolLit(v, _) => v }, Some(true))

  test("a constant that has no value is E114 at the constant, used or not, with the reason"):
    def why(constant: String) = checked(loops + constant).diagnostics.filter(_.isError).map(d => (d.code, d.message))
    List(
      "let a: u64 = part(1, 0)\n" -> "`a` has no value: it divides by zero",
      "let a: List of u64 = [part(1, 0)]\n" -> "`a` has no value: it divides by zero",
      "let a: u8 = plus(200, 100)\n" -> "`a` has no value: its arithmetic overflows",
      "let a: u64 = spin(1)\n" -> "`a` has no value: it takes more than 5000000 steps",
      "let a: u64 = deep(1)\n" -> "`a` has no value: its calls are nested more than 100000 deep"
    ).foreach((constant, message) => assertEquals(why(constant), List((DiagCode.E114, message))))

  test("a constant is computed beside a call that drops a value of a type that a bound alone names"):
    val code =
      """let table: Array of u64 = multiples(6)
        |fn multiples(n: u64) -> Array of u64 with Overflow = Updating.tabulate(n, (i) -> i * n)
        |fn swap(a: C is Updating of (A, u64), i: u64, j: u64) -> C with OutOfBounds =
        |    let x = a.at(i)
        |    let y = a.at(j)
        |    a.set(i, y).set(j, x)
        |fn main() -> u64 with OutOfBounds = swap(table, 0, 2).at(0)
        |""".stripMargin
    assertEquals(errors(code), Nil)

  test("a refinement needs the value of a constant that does not need the refinement"):
    val f = "fn f(x: u64 is low(a)) -> u64 = x\n"
    assertEquals(
      after("let a: u64 = gcd(4, 2)\n" + f + "let b: u64 = f(gcd(2, 2) - 1)\n").map(_._1),
      List(DiagCode.E107)
    )
    assertEquals(after("let a: u64 = gcd(4, 2)\n" + f + "let b: u64 = f(1)\n"), Nil)
    assertEquals(after(f + "let a: u64 = f(3)\n"), List((DiagCode.E114, 1)))
    assertEquals(after("let a: u64 = part(3, 0)\n" + f), List((DiagCode.E114, 2)))
    assertEquals(after("let a: u64 = part(true, 0)\n" + f), List((DiagCode.T002, 1)))

  test("a satisfaction that a constant needs is there when it is computed, one that needs the constant is not"):
    val code = """cap Weight:
      |    fn weight -> u64
      |data A:
      |    A(k: u64)
      |data B:
      |    B(k: u64)
      |A satisfies Weight:
      |    fn weight -> u64 = self.k.wrappingMul(3)
      |B satisfies Weight:
      |    fn weight -> u64 = heavy
      |fn mass(w: is Weight) -> u64 = w.weight
      |let heavy: u64 = mass(A.A(5))
      |let both: u64 = mass(B.B(1)).wrappingAdd(1)
      |fn f(x: u64 is low(both)) -> u64 = x
      |""".stripMargin
    assertEquals(after(code + "fn g() -> u64 = f(15)\n"), Nil)
    assertEquals(after(code + "fn g() -> u64 = f(16)\n").map(_._1), List(DiagCode.E107))

  test("the limit of steps is the program's to set"):
    val unit = CompilationUnit(SourceFile.fromString("<unit>", loops + "let a: u64 = gcd(48, 36)\n"), constantSteps = 5)
    assertEquals(
      Compiler.compile(unit).diagnostics.filter(_.isError).map(_.message),
      List("`a` has no value: it takes more than 5 steps")
    )
