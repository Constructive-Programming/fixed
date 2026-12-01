package fixed.prover

import fixed.compileCode
import fixed.util.DiagCode

/** The laws of `PartialOrd` and `Ord` (`spec/stdlib.md` §4.8): premises where a bound has them (`spec/properties.md`
  * Rule P7.2), and discharged by each satisfaction that declares an order of its own.
  */
class LawsSuite extends munit.FunSuite:

  /** The status and the premises of each prop of `code`, by qualified name. */
  private def verdicts(code: String): Map[String, (PropStatus, List[String])] =
    val unit = compileCode(code + "fn main() -> () = ()\n")
    assertEquals(unit.diagnostics.filter(_.isError), Nil, code)
    unit.props.map(v => v.name -> (v.status, v.premises)).toMap

  private def ranked(bound: String, props: String*): String =
    s"cap Ranked of (N is $bound):\n    fn rank -> N\n" + props.map("    " + _ + "\n").mkString

  test("a type parameter bounded by Ord has the laws as premises; a claim they do not imply stays open"):
    val v = verdicts(
      ranked(
        "Ord",
        "prop trans: forall (a: N, b: N, c: N) -> a <= b && b <= c implies a <= c",
        "prop total: forall (a: N, b: N) -> a <= b || a >= b",
        "prop antisym: forall (a: N, b: N) -> a != b implies !(a <= b && b <= a)",
        "prop wrong: forall (a: N, b: N) -> a <= b implies b <= a",
        "prop strict: forall (a: N, b: N) -> a < b || b <= a",
        "prop gt: forall (a: N, b: N) -> a > b implies b < a"
      )
    )
    assertEquals(v("Ranked.trans"), (PropStatus.Proved, List("PartialOrd.transitive[N]")))
    assertEquals(v("Ranked.total"), (PropStatus.Proved, List("Ord.total[N]")), "`a >= b` is `b <= a`")
    assertEquals(v("Ranked.antisym"), (PropStatus.Proved, List("PartialOrd.antisymmetric[N]")), "`!=` is not `==`")
    assertEquals(v("Ranked.wrong")._1, PropStatus.Open)
    assertEquals(v("Ranked.strict")._1, PropStatus.Open, "no law relates `<` to `<=`")
    assertEquals(v("Ranked.gt"), (PropStatus.Proved, Nil), "`a > b` is `b < a` without a law")

  test("a bound of PartialOrd has no totality, and a bound of Eq no law"):
    val partial = verdicts(ranked("PartialOrd", "prop total: forall (a: N, b: N) -> a <= b || b <= a"))
    assertEquals(partial("Ranked.total")._1, PropStatus.Open)
    val eq = verdicts(ranked("Eq", "prop refl: forall (a: N) -> a == a"))
    assertEquals(eq("Ranked.refl"), (PropStatus.Open, Nil))

  private val rev = "data Rev:\n    Rev(n: u8)\nRev satisfies Ord:\n    fn compare(other: Rev) = Order.Less\n"

  test("a data type with a derived order has the laws; one with a declared order discharges them as assumed"):
    val code = "data Pt:\n    Pt(x: u8, y: u8)\n" + rev +
      "cap Holds:\n    fn pt -> Pt\n    prop pt: forall (a: Pt, b: Pt) -> a <= b || b <= a\n" +
      "    prop rev: forall (a: Rev, b: Rev) -> a <= b || b <= a\n"
    val v = verdicts(code)
    assertEquals(v("Holds.pt"), (PropStatus.Proved, List("Ord.total[Pt]")))
    assertEquals(v("Holds.rev")._1, PropStatus.Open, "Rev's compare is not total: its laws are no premise")
    assertEquals(
      v.keySet.filter(_.startsWith("Rev.")),
      Set("Rev.PartialOrd.reflexive", "Rev.PartialOrd.transitive", "Rev.PartialOrd.antisymmetric", "Rev.Ord.total")
    )
    assert(v.filter(_._1.startsWith("Rev.")).values.forall(_ == (PropStatus.Assumed, Nil)), "no law proves itself")
    val unit = compileCode(code + "fn main() -> () = ()\n")
    assertEquals(unit.diagnostics.map(_.code).filter(_ == DiagCode.W108), Nil, "the compiler's `assume` is no W108")

  /** The props whose names start with `prefix`, and whether each is `assumed`. */
  private def own(v: Map[String, (PropStatus, List[String])], prefix: String): Map[String, Boolean] =
    v.collect { case (n, (st, _)) if n.startsWith(prefix) => n -> (st == PropStatus.Assumed) }

  test("a declared eq, a PartialOrd alone, a capability that extends Ord: each discharges what it satisfies"):
    val e = "data E:\n    E(n: u8)\nE satisfies Eq:\n    fn eq(other: E) = true\n"
    val g = "data G:\n    G(f: u8 -> u8)\nG satisfies Eq:\n    fn eq(other: G) = true\n" +
      "G satisfies PartialOrd:\n    fn lt(other: G) = false\n    fn le(other: G) = false\n"
    val r = "cap Ranks extends Ord:\n    fn rank -> u8\ndata R:\n    R(n: u8)\n" +
      "R satisfies Ranks:\n    fn compare(other: R) = Order.Less\n    fn rank = self.n\n"
    val holds = "cap Holds:\n    fn e -> E\n    prop e: forall (a: E, b: E) -> a <= b || b <= a\n" +
      "    prop r: forall (a: R, b: R) -> a <= b || b <= a\n"
    val v = verdicts(e + g + r + holds)
    val laws = List("reflexive", "transitive", "antisymmetric").map("PartialOrd." + _)
    assertEquals(own(v, "E."), (laws :+ "Ord.total").map(n => s"E.$n" -> true).toMap, "E derives its order")
    assertEquals(own(v, "G."), laws.map(n => s"G.$n" -> true).toMap, "G has no Ord")
    assertEquals(own(v, "R."), (laws :+ "Ord.total").map(n => s"R.$n" -> true).toMap)
    assertEquals(v("Holds.e")._1, PropStatus.Open, "E's order rests on its declared eq")
    assertEquals(v("Holds.r")._1, PropStatus.Open, "R declares compare through Ranks")

  test("a derived order over a field with a declared one offers no laws"):
    val wrap = "data Wrap:\n    Wrap(r: Rev)\ncap Holds:\n    fn w -> Wrap\n" +
      "    prop w: forall (a: Wrap, b: Wrap) -> a <= b || b <= a\n"
    assertEquals(verdicts(rev + wrap)("Holds.w")._1, PropStatus.Open)

  test("a written le that breaks a law is assumed: no counterexample of a data value is confirmed (author's choice)"):
    val code = "data B:\n    B(n: u8)\nB satisfies PartialOrd:\n    fn lt(other: B) = false\n" +
      "    fn le(other: B) = false\n"
    assertEquals(verdicts(code)("B.PartialOrd.reflexive")._1, PropStatus.Assumed)
