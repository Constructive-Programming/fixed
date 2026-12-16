package fixed.typer

import fixed.util.{DiagCode, Diagnostic, SourceFile}
import fixed.{CompilationUnit, Compiler}

/** `E091` and `E093` (`spec/pattern_matching.md` Rules M6.1, M6.4.c; `spec/effects.md` §5.3; the owner's decision of
  * 2026-12-16, "point 3: A"): the specs' numbers, their messages, and suggestions that compile once pasted.
  */
class CoverageSuite extends munit.FunSuite:

  private val header = "data L:\n    E\n    C(h: u64, t: L)\n    D(x: u64)\n\n" +
    "effect Log:\n    fn log(msg: String, level: u64) -> ()\n    fn flush() -> ()\n\n"

  private def errors(src: String): List[Diagnostic] =
    Compiler.compile(CompilationUnit(SourceFile.fromString("t", src))).diagnostics.filter(_.isError).toList

  /** `src` with the suggestion of `d` pasted after the line holding `after`, at that line's indentation, each `...`
    * body written as `body`.
    */
  private def pasted(src: String, after: String, d: Diagnostic, body: String = "=> unreachable"): String =
    val lines = src.linesIterator.toList
    val at = lines.indexWhere(_.contains(after))
    val indent = lines(at).takeWhile(_ == ' ')
    val added =
      d.suggestion.getOrElse(fail(s"no suggestion: $d")).linesIterator.map(indent + _.replace("=> ...", body)).toList
    (lines.take(at + 1) ++ added ++ lines.drop(at + 1)).mkString("", "\n", "\n")

  test("a match that is not exhaustive is E091 naming a missing value, with one case per missing constructor"):
    val src = header + "fn f(l: L) -> u64 =\n    match l:\n        L.E => 0\n\nfn main() -> () = ()\n"
    val List(d) = errors(src): @unchecked
    assertEquals((d.code, d.message), (DiagCode.E091, "non-exhaustive match: missing case L.C(_, _)"))
    assertEquals(d.suggestion, Some("L.C(_, _) => ...\nL.D(_) => ..."))
    assertEquals(errors(pasted(src, "L.E => 0", d)), Nil)

  test("a pasted case whose body is not written does not parse"):
    val src = header + "fn f(l: L) -> u64 =\n    match l:\n        L.E => 0\n\nfn main() -> () = ()\n"
    val List(d) = errors(src): @unchecked
    assertEquals(
      errors(pasted(src, "L.E => 0", d, "=> ...")).map(e => (e.code, e.message)),
      List.fill(2)((DiagCode.P007, "expected an expression: write the body in place of `...`"))
    )

  test("below the top the suggestion is the value the check names; pasted, the error moves to the next one"):
    val src = header +
      "fn g(b: bool, l: L) -> u64 =\n    match (b, l):\n        (true, _) => 1\n        (false, L.E) => 2\n\n" +
      "fn main() -> () = ()\n"
    val List(d) = errors(src): @unchecked
    assertEquals(d.suggestion, Some("(false, L.C(_, _)) => ..."))
    val List(next) = errors(pasted(src, "(false, L.E) => 2", d)): @unchecked
    assertEquals((next.code, next.message), (DiagCode.E091, "non-exhaustive match: missing case (false, L.D(_))"))

  test("a number's other values are `_`; a guarded case counts for nothing"):
    val numbers = header + "fn n(x: u64) -> u64 =\n    match x:\n        0 => 1\n\nfn main() -> () = ()\n"
    val List(d) = errors(numbers): @unchecked
    assertEquals(d.suggestion, Some("_ => ..."))
    assertEquals(errors(pasted(numbers, "0 => 1", d)), Nil)
    val guarded = header + "fn h(l: L) -> u64 =\n    match l:\n        L.E => 0\n        L.D(x) if x > 0 => x\n" +
      "        L.C(_, _) => 1\n\nfn main() -> () = ()\n"
    assertEquals(errors(guarded).flatMap(_.suggestion), List("L.D(_) => ..."))

  test("a handler that misses an operation is E093 with its clause head, parameters named as declared"):
    val src = header +
      "fn noisy() -> u64 with Log =\n    Log.flush()\n    3\n\nfn h() -> u64 =\n    handle noisy():\n" +
      "        Log.flush() => resume(())\n        return(v) => v\n\nfn main() -> () = ()\n"
    val List(d) = errors(src): @unchecked
    assertEquals((d.code, d.message), (DiagCode.E093, "handler does not cover operations Log.log"))
    assertEquals(d.suggestion, Some("Log.log(msg, level) => ..."))
    assertEquals(errors(pasted(src, "Log.flush() => resume", d)), Nil)
