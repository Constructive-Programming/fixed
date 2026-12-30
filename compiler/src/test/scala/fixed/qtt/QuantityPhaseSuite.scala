package fixed.qtt

import java.nio.file.{Files, Path}

import fixed.compileCode
import fixed.diagnostics.{DiagCode, Severity}
import fixed.driver.{CompilationUnit, Compiler}
import fixed.source.SourceFile

/** Quantity inference (`docs/plans/phase-3.4-qtt.md` 3.4.M1), through what it reports: an unused
  * binder (`W021`, Rule Q5.1), which rules Q5.2, Q5.7 and Q5.8 and the scaling of §9 decide, and two
  * resumes on one path (`E072`, Rule Q5.11, counted by Rules Q5.9 and Q5.10) of `spec/quantities.md`.
  * No pass reads whether a binder is 1 or ω, so nothing here asserts it (spec §4).
  */
class QuantityPhaseSuite extends munit.FunSuite:

  private def codes(code: String): List[DiagCode] = compileCode(code).diagnostics.map(_.code)

  /** The binders `code`, which must have no error, warns are unused (W021), by their offset in `code`. */
  private def unused(code: String): List[Int] =
    val unit = compileCode(code)
    assert(!unit.hasErrors, unit.diagnostics)
    unit.diagnostics.filter(_.code == DiagCode.W021).map(_.span.start)

  test(
    "§9: a call scales each argument by the callee's parameter quantity, so an argument a 0 parameter takes is unused"
  ):
    val code = "fn k(x: i64, _y: i64) -> i64 = x\nfn c(z: i64) -> i64 = k(1, z)\n"
    assertEquals(unused(code), List(code.indexOf("z:")))
    assertEquals(unused(code.replace("k(1, z)", "k(z, 1)")), Nil)

  test("Rule Q5.10.a: a value a block drops warns (W070); a unit, a diverging call, the last and a `let _` do not"):
    def dropped(code: String): List[Int] =
      val unit = compileCode(code)
      assert(!unit.hasErrors, unit.diagnostics)
      unit.diagnostics.filter(_.code == DiagCode.W070).map(_.span.start)
    val code = "fn f(a: i64) -> i64 with Overflow =\n    let g = a * 2\n    - 1\n    a + 3\n    let _ = a + 4\n    g\n"
    assertEquals(dropped(code), List(code.indexOf("- 1"), code.indexOf("a + 3")))
    assertEquals(dropped("fn f(a: i64) -> i64 with Overflow =\n    let g = a * 2\n        - 1\n    g\n"), Nil)
    assertEquals(dropped("fn u() -> () = ()\n\nfn f() -> i64 =\n    u()\n    1\n"), Nil)
    val made = "fn from(n: u64) -> cap of u64 =\n    prop above: n <= Self\n"
    assertEquals(dropped(made + "fn small() -> cap of u64 =\n    prop under: Self < 5\n    from(1)\n"), Nil)

  test("Rule 5.11: an ascribed callee and an ascribed let-bound lambda are counted as the plain ones"):
    val code = "fn k(x: i64, _y: i64) -> i64 = x\nfn c(z: i64) -> i64 = (k is (i64, i64) -> i64)(1, z)\n"
    assertEquals(unused(code), List(code.indexOf("z:")), "the callee's 0 parameter")
    val lambda = "fn f(y: i64) -> i64 with Overflow =\n    let _g = ((x: i64) -> x + y) is i64 -> i64\n    1\n"
    assertEquals(unused(lambda), List(lambda.indexOf("y:")), "the unused closure's capture")
    val arg = "fn k(x: i64, _y: i64) -> i64 = x\nfn c(z: i64) -> i64 = k(1, z is i64)\n"
    assertEquals(unused(arg), List(arg.indexOf("z:")), "an ascribed argument the 0 parameter takes")
    assertEquals(unused(arg.replace("k(1, z is i64)", "k(z is i64, z is i64)")), Nil, "once to x, once to the 0")

  test("Rule Q5.2 and §9: a parameter a recursive local fn only passes to itself is unused"):
    val code =
      "fn f(n: i64) -> i64 with Diverge + Overflow =\n    rec fn go(i: i64, a: i64) -> i64 with Diverge + Overflow =\n" +
        "        if i == 0:\n            0\n        else:\n            go(i - 1, a)\n    go(n, 1)\n"
    assertEquals(unused(code), List(code.indexOf("a: i64")))
    assertEquals(unused(code.replace("0\n        else", "a\n        else")), Nil)

  test("Rule Q5.7: a let-bound lambda's captures scale by the closure's own quantity, so an unused closure uses none"):
    val code = "fn f(y: i64) -> i64 with Overflow =\n    let _g = (x: i64) -> x + y\n    1\n"
    assertEquals(unused(code), List(code.indexOf("y:")))
    assertEquals(unused(code.replace("let _g", "let g").replace("    1\n", "    g(1)\n")), Nil)

  test("Rule Q5.8: match binders are counted within their case"):
    val code =
      "data P:\n    P(a: i64, b: i64)\nfn f(p: P) -> i64 with Overflow =\n    match p:\n        P.P(a, b) => a + a\n"
    assertEquals(unused(code), List(code.indexOf("b) =>")))
    assertEquals(unused(code.replace("a + a", "a + b")), Nil)

  test("Rule Q5.1: an unused binder warns (W021) unless named with a leading underscore"):
    val src = "fn f(x: i64) -> i64 = 1\n"
    assertEquals(
      compileCode(src).diagnostics.map(d => (d.severity, d.code, d.span.start)),
      List((Severity.Warning, DiagCode.W021, src.indexOf("x:")))
    )
    assertEquals(codes("fn f() -> i64 =\n    let y = 1\n    2\n"), List(DiagCode.W021))
    assertEquals(codes("fn f(_x: i64) -> i64 = 1\n"), Nil)

  private val ask = "effect Ask:\n    fn ask -> u64\n"

  test("Rule Q5.11: two resumes on one path are E072; one per branch is fine"):
    val twice = ask +
      "fn f() -> u64 with Overflow =\n    handle Ask.ask + 1:\n        Ask.ask => resume(1) + resume(2)\n"
    assertEquals(
      compileCode(twice).diagnostics.map(d => (d.severity, d.code, d.span.start)),
      List((Severity.Error, DiagCode.E072, twice.indexOf("resume(1)")))
    )
    val branches = ask + "fn f(c: bool) -> u64 with Overflow =\n    handle Ask.ask + 1:\n" +
      "        Ask.ask => if c: resume(1) else: resume(2)\n"
    val branched = compileCode(branches)
    assert(branched.quantities.isDefined)
    assertEquals(branched.diagnostics, Nil)

  test("Rule Q5.9.a: a false guard falls through, so its resume and the next case's are two on one path (E072)"):
    val code = "effect Ask:\n    fn ask -> bool\nfn f() -> bool =\n    handle Ask.ask:\n        Ask.ask =>\n" +
      "            match true:\n                _ if resume(false) => true\n                _ => resume(true)\n"
    assertEquals(codes(code), List(DiagCode.E072))

  test("Rule Q5.9.a: a resume in a guard and one in its body are two on one path (E072)"):
    val code = "effect Ask:\n    fn ask -> bool\nfn f() -> bool =\n    handle Ask.ask:\n        Ask.ask =>\n" +
      "            match true:\n                _ if resume(false) => resume(true)\n                _ => true\n"
    assertEquals(codes(code), List(DiagCode.E072))

  test("Rule Q5.9.a: a guard that does not resume leaves the body and the suffix mutually exclusive"):
    val code = ask + "fn f(c: bool) -> u64 with Overflow =\n    handle Ask.ask + 1:\n        Ask.ask =>\n" +
      "            match c:\n                true if c => resume(1)\n                _ => resume(2)\n"
    assertEquals(codes(code), Nil)

  test("Rule Q5.9.a: a guard's and a later case's uses of an outer binder are both counted, in their scopes"):
    val data = "data S:\n    A(n: i64)\n    B\n"
    val used = data + "fn f(s: S, x: i64) -> i64 =\n    match s:\n" +
      "        S.A(n) if n > 0 => 0\n        _ => x\n"
    assertEquals(unused(used), Nil, "the guard uses the case binder; the suffix uses the parameter")
    val nUnused = data + "fn f(s: S, x: i64) -> i64 =\n    match s:\n" +
      "        S.A(n) if true => 0\n        _ => x\n"
    assertEquals(unused(nUnused), List(nUnused.indexOf("n) if")), "a case binder the guard does not use")
    val xUnused = data + "fn f(s: S, x: i64) -> i64 =\n    match s:\n" +
      "        S.A(n) if n > 0 => 0\n        _ => 1\n"
    assertEquals(unused(xUnused), List(xUnused.indexOf("x:")), "an outer binder no case uses")

  test("Rule M5.5.b with Rule Q5.9.a: an or-pattern's guard carries the suffix"):
    val data = "data A:\n    X(t: u64)\n    Y(t: u64)\n"
    val positive = data + "fn f(a: A, u: u64) -> u64 =\n    match a:\n" +
      "        A.X(t) | A.Y(t) if t > 0 => 0\n        _ => u\n"
    assertEquals(unused(positive), Nil, "the guard uses each alternative's binder; the suffix uses u")
    val negative = ask + data + "fn f(a: A) -> u64 with Overflow =\n    handle Ask.ask + 1:\n        Ask.ask =>\n" +
      "            match a:\n                A.X(t) | A.Y(t) if t > 0 && resume(1) == 1 => 0\n" +
      "                _ => resume(2)\n"
    assertEquals(codes(negative), List(DiagCode.E072), "the guard resumes and so does the suffix")

  test("Rules Q5.9 and Q5.10 in the resume count of Rule Q5.11: match cases join, block statements sum"):
    val head = ask +
      "data S:\n    A\n    B\nfn f(s: S) -> u64 with Overflow =\n    handle Ask.ask + 1:\n        Ask.ask =>\n"
    val inCases = head + "            match s:\n                S.A => resume(1)\n                S.B => resume(2)\n"
    assertEquals(codes(inCases), Nil)
    assertEquals(codes(inCases.replace("=> resume(1)", "=> resume(1) + resume(3)")), List(DiagCode.E072))
    val inBlock = head.replace("(s: S)", "()") + "            let v = resume(1)\n            resume(v)\n"
    assertEquals(codes(inBlock), List(DiagCode.E072))
    assertEquals(codes(inBlock.replace("resume(1)", "1")), Nil)

  /** `code` with a `bool` `Ask` handler whose clause body is `lines`, each at the clause's indent. */
  private def captured(params: String = "")(lines: String*): String =
    "effect Ask:\n    fn ask -> bool\n" + s"fn f($params) -> bool =\n    handle Ask.ask:\n        Ask.ask =>\n" +
      lines.map("            " + _ + "\n").mkString

  test("Rule Q5.11.a: a capture called twice resumes the continuation twice (E072)"):
    val code = captured()(
      "let r = () -> resume(true)",
      "let x = r()",
      "r()"
    )
    assert(codes(code).contains(DiagCode.E072), "the review's reproducer")
    assert(codes(code).contains(DiagCode.W021), "x is unused; the warning does not hide the error")

  test("Rule Q5.11.a: one delayed call is allowed, and so are mutually exclusive calls"):
    assertEquals(codes(captured()("let r = () -> resume(true)", "r()")), Nil)
    val branches =
      "effect Ask:\n    fn ask -> bool\nfn f(c: bool) -> bool =\n    handle Ask.ask:\n        Ask.ask =>\n" +
        "            let r = () -> resume(true)\n            if c:\n                r()\n            else:\n                r()\n"
    assertEquals(codes(branches), Nil)

  test("Rule Q5.11.a: sequential uses sum, so two calls or a call plus a direct resume are E072"):
    assertEquals(codes(captured()("let r = () -> resume(true)", "r()", "r()")), List(DiagCode.E072))
    assertEquals(codes(captured()("let r = () -> resume(true)", "resume(false)", "r()")), List(DiagCode.E072))

  test("Rule Q5.11.a: an alias denotes the same capture, so calls through either name count"):
    assertEquals(codes(captured()("let r = () -> resume(true)", "let s = r", "s()")), Nil)
    assertEquals(codes(captured()("let r = () -> resume(true)", "let s = r", "r()", "s()")), List(DiagCode.E072))

  test("Rule Q5.11.a: a nested closure carries the capture; one call is fine, two are E072"):
    assertEquals(codes(captured()("let r = () -> resume(true)", "let s = () -> r()", "s()")), Nil)
    assertEquals(
      codes(captured()("let r = () -> resume(true)", "let s = () -> r()", "s()", "s()")),
      List(DiagCode.E072)
    )

  test("Rule Q5.11.a: a local function that calls a capture is a capture; one call is fine, two are E072"):
    assertEquals(codes(captured()("let r = () -> resume(true)", "fn g() -> bool = r()", "g()")), Nil)
    assertEquals(
      codes(captured()("let r = () -> resume(true)", "fn g() -> bool = r()", "g()", "g()")),
      List(DiagCode.E072)
    )

  test("Rule Q5.11.a: a capture passed to a callback or stored in a value escapes (E072)"):
    val callback = "effect Ask:\n    fn ask -> bool\nfn apply(g: () -> bool) -> bool = g()\n" +
      "fn f() -> bool =\n    handle Ask.ask:\n        Ask.ask =>\n" +
      "            let r = () -> resume(true)\n            apply(r)\n"
    assertEquals(codes(callback), List(DiagCode.E072))
    val stored = captured()("let r = () -> resume(true)", "let p = (r, 1)", "resume(true)")
    assert(codes(stored).contains(DiagCode.E072), "a capture stored in a tuple")

  test("Rule Q5.11.a with Rule Q5.9.a: a guard's capture and the next case's are two on one path"):
    val fallThrough =
      "effect Ask:\n    fn ask -> bool\nfn f(c: bool) -> bool =\n    handle Ask.ask:\n        Ask.ask =>\n" +
        "            let r = () -> resume(true)\n            match c:\n" +
        "                true if r() => true\n                _ => r()\n"
    assertEquals(codes(fallThrough), List(DiagCode.E072))
    val exclusive =
      "effect Ask:\n    fn ask -> bool\nfn f(c: bool) -> bool =\n    handle Ask.ask:\n        Ask.ask =>\n" +
        "            let r = () -> resume(true)\n            match c:\n" +
        "                true if c => r()\n                _ => true\n"
    assertEquals(codes(exclusive), Nil)

  test("Rule Q5.11.a: a nested handler's resume is its own; an outer capture in its clause is unbounded"):
    val own = "effect Ask:\n    fn ask -> bool\nfn f() -> bool =\n    handle Ask.ask:\n        Ask.ask =>\n" +
      "            handle Ask.ask:\n                Ask.ask => resume(true)\n"
    assertEquals(codes(own), Nil)
    assertEquals(
      codes(captured()("let r = () -> resume(true)", "handle Ask.ask:", "    Ask.ask => r()")),
      List(DiagCode.E072)
    )

  test("Rule Q5.11.a: creating and calling an ordinary closure is not a continuation use"):
    val plain = "effect Ask:\n    fn ask -> bool\nfn apply(g: (i64) -> i64) -> i64 = g(1)\n" +
      "fn f() -> bool with Overflow =\n    handle Ask.ask:\n        Ask.ask =>\n" +
      "            let g = (x: i64) -> x + 1\n            apply(g) == 2\n"
    assertEquals(codes(plain), Nil)

  test("Rule Q5.11.a: a capture created but never called uses the continuation zero times"):
    assertEquals(codes(captured()("let r = () -> resume(true)", "true")), List(DiagCode.W021))
    assertEquals(codes(captured()("let _ = () -> resume(true)", "true")), Nil)

  /** The binders the walk reports unused in `code`, run past the typer's errors, by their offset in `code`. */
  private def unusedPast(code: String): List[Int] =
    val typed =
      Compiler.phases.takeWhile(_ ne Compiler.quantified).foldLeft(CompilationUnit(SourceFile.fromString(
        "t.fixed",
        code
      ))) {
        (u, phase) => phase(u)
      }
    Compiler.quantified(
      typed
    ).diagnostics.drop(typed.diagnostics.size).filter(_.code == DiagCode.W021).map(_.span.start)

  test("Rule M5.5.b: a case's or-pattern counts each alternative's binders, joined; an unused name is reported once"):
    val data = "data A:\n    X(t: u64)\n    Y(t: u64)\n"
    val both = data + "rec fn f(a: A) -> u64 = match a:\n    A.X(t) | A.Y(t) => 0\n"
    assertEquals(unused(both), List(both.indexOf("t) |")))
    assertEquals(unused(data + "rec fn f(a: A) -> u64 = match a:\n    A.X(t) | A.Y(t) => t\n"), Nil)

  test("Rule M5.5.b where alternatives bind different names (E095): the walk would read each alternative alone"):
    val data = "data A:\n    X(t: u64)\n    Y(u: u64)\n"
    val shadowed = data + "rec fn f(a: A) -> u64 =\n    let t = 5\n    match a:\n        A.X(t) | A.Y(_) => t\n"
    assert(codes(shadowed).contains(DiagCode.E095))
    assertEquals(unusedPast(shadowed), Nil, "under A.Y the body's `t` is the `let`'s, which is used")
    val other = data + "rec fn f(a: A) -> u64 = match a:\n    A.X(t) | A.Y(u) => t\n"
    assertEquals(unusedPast(other), List(other.indexOf("u) =>")), "`u` is unused in its alternative")
    val inner = other.replace("=> t\n", "=>\n        let z = 1\n        t\n")
    assertEquals(unusedPast(inner).sorted, List(inner.indexOf("u) =>"), inner.indexOf("z =")), "each reported once")

  test("every example that reaches the walk gets quantities and no new errors"):
    val examples = Files.list(Path.of("examples")).toArray.map(_.toString).filter(_.endsWith(".fixed")).sorted
    val beforeWalk = Compiler.phases.takeWhile(_ ne Compiler.quantified)
    val reached = examples.map { f =>
      val unit = CompilationUnit(SourceFile.fromString(f, Files.readString(Path.of(f))))
      beforeWalk.foldLeft(unit)((u, phase) => if u.hasErrors then u else phase(u))
    }.filterNot(_.hasErrors)
    assertEquals(reached.size, 8, "examples 01 to 06, 09 and 10 reach the walk")
    reached.foreach { before =>
      val after = Compiler.quantified(before)
      assert(after.quantities.isDefined, before.source.path)
      assertEquals(after.diagnostics.drop(before.diagnostics.size).filter(_.isError), Nil, before.source.path)
    }
