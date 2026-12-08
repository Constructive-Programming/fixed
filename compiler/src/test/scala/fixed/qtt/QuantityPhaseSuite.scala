package fixed.qtt

import java.nio.file.{Files, Path}

import fixed.util.{DiagCode, Severity, SourceFile}
import fixed.{CompilationUnit, Compiler, compileCode}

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
      "fn f(n: i64) -> i64 with Diverge + Overflow =\n    fn go(i: i64, a: i64) -> i64 with Diverge + Overflow =\n" +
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

  test("Rules Q5.9 and Q5.10 in the resume count of Rule Q5.11: match cases join, block statements sum"):
    val head = ask +
      "data S:\n    A\n    B\nfn f(s: S) -> u64 with Overflow =\n    handle Ask.ask + 1:\n        Ask.ask =>\n"
    val inCases = head + "            match s:\n                S.A => resume(1)\n                S.B => resume(2)\n"
    assertEquals(codes(inCases), Nil)
    assertEquals(codes(inCases.replace("=> resume(1)", "=> resume(1) + resume(3)")), List(DiagCode.E072))
    val inBlock = head.replace("(s: S)", "()") + "            let v = resume(1)\n            resume(v)\n"
    assertEquals(codes(inBlock), List(DiagCode.E072))
    assertEquals(codes(inBlock.replace("resume(1)", "1")), Nil)

  /** The binders the walk reports unused in `code`, run past the typer's errors, by their offset in `code`. */
  private def unusedPast(code: String): List[Int] =
    val typed =
      Compiler.phases.takeWhile(_ != QuantityPhase).foldLeft(CompilationUnit(SourceFile.fromString("t.fixed", code))) {
        (u, phase) => phase.run(u)
      }
    QuantityPhase.run(typed).diagnostics.drop(typed.diagnostics.size).filter(_.code == DiagCode.W021).map(_.span.start)

  test("Rule M5.5.b: a case's or-pattern counts each alternative's binders, joined; an unused name is reported once"):
    val data = "data A:\n    X(t: u64)\n    Y(t: u64)\n"
    val both = data + "fn f(a: A) -> u64 = match a:\n    A.X(t) | A.Y(t) => 0\n"
    assertEquals(unused(both), List(both.indexOf("t) |")))
    assertEquals(unused(data + "fn f(a: A) -> u64 = match a:\n    A.X(t) | A.Y(t) => t\n"), Nil)

  test("Rule M5.5.b where alternatives bind different names (E095): the walk would read each alternative alone"):
    val data = "data A:\n    X(t: u64)\n    Y(u: u64)\n"
    val shadowed = data + "fn f(a: A) -> u64 =\n    let t = 5\n    match a:\n        A.X(t) | A.Y(_) => t\n"
    assert(codes(shadowed).contains(DiagCode.E095))
    assertEquals(unusedPast(shadowed), Nil, "under A.Y the body's `t` is the `let`'s, which is used")
    val other = data + "fn f(a: A) -> u64 = match a:\n    A.X(t) | A.Y(u) => t\n"
    assertEquals(unusedPast(other), List(other.indexOf("u) =>")), "`u` is unused in its alternative")
    val inner = other.replace("=> t\n", "=>\n        let z = 1\n        t\n")
    assertEquals(unusedPast(inner).sorted, List(inner.indexOf("u) =>"), inner.indexOf("z =")), "each reported once")

  test("every example that reaches the walk gets quantities and no new errors"):
    val examples = Files.list(Path.of("examples")).toArray.map(_.toString).filter(_.endsWith(".fixed")).sorted
    val beforeWalk = Compiler.phases.takeWhile(_ != QuantityPhase)
    val reached = examples.map { f =>
      val unit = CompilationUnit(SourceFile.fromString(f, Files.readString(Path.of(f))))
      beforeWalk.foldLeft(unit)((u, phase) => if u.hasErrors then u else phase.run(u))
    }.filterNot(_.hasErrors)
    assertEquals(reached.size, 8, "examples 01 to 06, 09 and 10 reach the walk")
    reached.foreach { before =>
      val after = QuantityPhase.run(before)
      assert(after.quantities.isDefined, before.source.path)
      assertEquals(after.diagnostics.drop(before.diagnostics.size).filter(_.isError), Nil, before.source.path)
    }
