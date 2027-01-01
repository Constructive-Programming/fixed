package fixed.typer

import fixed.compileCode
import fixed.diagnostics.DiagCode
import fixed.prover.PropStatus

/** Derivations with `self.foldFields` and `self.foldFieldsWith` (`spec/type_system.md` Rule 7.4.k). What they compute
  * is in `modes/field_folds.fixed`.
  */
class FieldFoldsSuite extends munit.FunSuite, TyperTestSupport:

  private val same = "cap Same:\n    fn same(other: Self) -> bool =\n" +
    "        fn field(a: F is Same, b: F, rest: () -> bool) -> bool = if a.same(b): rest() else: false\n" +
    "        self.foldFieldsWith(other, field, () -> true, (_, _) -> false)\n" +
    "u64 satisfies Same:\n    fn same(other: u64) = self == other\n"
  private val pair = "data P:\n    P(x: u64, y: u64)\n"
  private val use = "fn main() -> u64 = if P.P(1, 2).same(P.P(1, 3)): 1 else: 0\n"

  private def errors(code: String): List[(DiagCode, String)] =
    compileCode(code).diagnostics.filter(_.isError).map(d => (d.code, d.message))

  test("a type asks for a derivation, and one that does not has no such member"):
    assertEquals(errors(same + pair + "P satisfies Same\n" + use), Nil)
    assertEquals(errors(same + pair + use).map(_._1).distinct, List(DiagCode.T001))

  test("a field that lacks what the step needs is an error where the type asks for the derivation"):
    val asks = "P satisfies Same\n"
    val code = same + "data P:\n    P(x: u64, y: f64)\n" + asks
    val found = compileCode(code + "fn main() -> u64 = 0\n").diagnostics.filter(_.isError)
    assertEquals(found.map(d => (d.code, d.message)), List((DiagCode.T010, "f64 does not satisfy Same")))
    assertEquals(found.map(_.span.start), List(code.length - "Same\n".length))

  test("a derivation needs a data type of the program, a satisfaction of it and the arguments of its member"):
    assertEquals(errors(same + "String satisfies Same\nfn main() -> u64 = 0\n").map(_._1).distinct.size, 1)
    val outside = pair +
      "fn f(p: P) -> bool = p.foldFieldsWith(p, (a, b, rest) -> rest(), () -> true, (_, _) -> false)\n"
    assertEquals(errors(outside).map(_._1), List(DiagCode.T001))
    val few = pair + "P satisfies Eq:\n    fn eq(other: P) = self.foldFieldsWith(other, () -> true, (_, _) -> false)\n"
    assertEquals(errors(few).map(_._1), List(DiagCode.T001))
    val step = pair + "P satisfies Eq:\n" +
      "    fn eq(other: P) = self.foldFieldsWith(other, (a, b) -> a == b, () -> true, (_, _) -> false)\n"
    assertEquals(errors(step).map(_._1).distinct, List(DiagCode.T006))

  test("a literal of the step, whose code is typed at each field's type, performs what one of them does"):
    val step = "(a: is Same + Numeric, b, rest: () -> bool) ->\n            let k = 1\n            let j = [k, a]\n" +
      "            rest()"
    val derived = "cap Same:\n    fn same(other: Self) -> bool =\n" +
      s"        self.foldFieldsWith(other, $step, () -> true, (_, _) -> false)\n"
    val types = "u64 satisfies Same:\n    fn same(other: u64) = self == other\n" +
      "M satisfies Same:\n    fn same(other: M) = self.n == other.n\ndata P:\n    P(v: u64, m: M)\nP satisfies Same\n"
    val found = errors(numericData + derived + types + "fn main() -> u64 = 0\n")
    assertEquals(
      found,
      List("Rounding", "Overflow").map(e => (DiagCode.E080, s"effect $e is not declared by same"))
    )

  test("a body the type writes is taken before the derivation"):
    val own = "P satisfies Same:\n    fn same(other: P) = true\n"
    assertEquals(errors(same + pair + own + use), Nil)

  test("the laws of `==` are proved of a step written as a lambda, and a wrong step is refuted"):
    def laws(step: String, end: Boolean): Set[PropStatus] =
      val eq =
        s"P satisfies Eq:\n    fn eq(other: P) = self.foldFieldsWith(other, $step, () -> $end, (_, _) -> false)\n"
      val main = "fn main() -> u64 = if P.P(1, 2) == P.P(1, 3): 1 else: 0\n"
      compileCode(pair + eq + main).props.map(_.status).toSet
    assertEquals(laws("(a, b, rest) -> if a == b: rest() else: false", end = true), Set(PropStatus.Proved))
    assert(laws("(a, b, rest) -> if a == b: true else: rest()", end = false).exists(_ == PropStatus.Failed))
