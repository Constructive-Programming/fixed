package fixed.props

import fixed.compileCode
import fixed.diagnostics.DiagCode
import fixed.prover.PropStatus

/** Props of members that return data values, which the prover reads by their bodies (`spec/properties.md` Rule P4.2.b),
  * on the laws of `Monoid` (`spec/stdlib.md` Rule S4.18.b).
  */
class MonoidSuite extends fixed.SlowTests:
  private val sum = "data Sum:\n    Sum(n: u64)\nSum satisfies Monoid:\n    Self.fn zero = Sum.Sum(0)\n" +
    "    fn combine(o: Sum) = Sum.Sum(self.n.wrappingAdd(o.n))\n"

  /** A monoid on the data type `name` declared with `variants`. */
  private def monoid(name: String, variants: String, zero: String, combine: String): String =
    s"data $name:\n    $variants\n$name satisfies Monoid:\n    Self.fn zero = $zero\n    ${
        if combine.contains(".combine(o)") then "rec " else ""
      }fn combine(o: $name) = $combine\n"

  /** The status of each law of the monoid `name` in `code`: `associates`, `zeroLeft`, `zeroRight`. */
  private def laws(name: String, code: String): List[PropStatus] =
    val unit = compileCode(code + "fn main() -> () = ()\n")
    val expected = Set(DiagCode.E102, DiagCode.E112, DiagCode.W117)
    assertEquals(unit.diagnostics.filterNot(d => expected(d.code)), Nil, code)
    List("associates", "zeroLeft", "zeroRight").map(l => unit.props.find(_.name == s"$name.Monoid.$l").get.status)

  private val (proved, open, failed) = (PropStatus.Proved, PropStatus.Open, PropStatus.Failed)

  test("the laws of a monoid are proved from the bodies: a choice, a match, a wrapping sum, records of them"):
    assertEquals(laws("Sum", sum), List(proved, proved, proved))
    val max = monoid("M", "M(n: u64)", "M.M(0)", "if self.n < o.n: o else: self")
    assertEquals(laws("M", max), List(proved, proved, proved))
    val range = "match self:\n        R.No => o\n        R.In(a, b) => match o:\n            R.No => self\n" +
      "            R.In(c, d) => R.In(if a < c: a else: c, if b < d: d else: b)"
    assertEquals(laws("R", monoid("R", "No\n    In(a: i64, b: i64)", "R.No", range)), List(proved, proved, proved))
    val order = "By.By(match self.o:\n        Order.Equal => o.o\n        _ => self.o)"
    assertEquals(laws("By", monoid("By", "By(o: Order)", "By.By(Order.Equal)", order)), List(proved, proved, proved))
    val stats = "T.T(self.s.combine(o.s), self.any || o.any, self.p.wrappingMul(o.p))"
    val record = monoid("T", "T(s: Sum, any: bool, p: i16)", "T.T(Sum.zero, false, 1)", stats)
    assertEquals(laws("T", sum + record), List(proved, proved, proved))

  test("the laws of a monoid with a type parameter are proved"):
    val last = "data L of A:\n    No\n    Is(a: A)\nL satisfies Monoid:\n    Self.fn zero = L.No\n" +
      "    fn combine(o: L of A) = match o:\n        L.Is(_) => o\n        L.No => self\n"
    assertEquals(laws("L", last), List(proved, proved, proved))

  test("a law that the bodies break is refuted with values that break it"):
    val start = monoid("M", "M(n: u64)", "M.M(5)", "if self.n < o.n: o else: self")
    assertEquals(laws("M", start), List(proved, failed, failed))
    val shown = compileCode(start + "fn main() -> () = ()\n").diagnostics.map(_.message)
    assert(shown.exists(_.endsWith("counterexample: a = M(0)")), shown)
    assertEquals(
      laws("P", monoid("P", "P(a: u8, b: u8)", "P.P(0, 0)", "P.P(self.a, o.b)")),
      List(proved, failed, failed)
    )
    val mean = monoid("A", "A(n: i32)", "A.A(0)", "A.A(self.n / 2 + o.n / 2)")
    assertEquals(laws("A", mean), List(failed, failed, failed))

  test("a body that calls itself has its laws by induction"):
    def list(rest: String) = monoid(
      "W",
      "N\n    C(h: u8, t: W)",
      "W.N",
      s"match self:\n        W.N => o\n        W.C(h, t) => W.C(h, $rest)"
    )
    assertEquals(laws("W", list("t.combine(o)")), List(proved, proved, proved))
    assertEquals(laws("W", list("t")), List(proved, proved, proved), "the first list that is not empty")
    assertEquals(laws("W", list("o")), List(failed, proved, failed), "the rest is lost")

  test("a law stays open where a body calls a member that no law speaks of"):
    assertEquals(laws("Sum", sum.replace("wrappingAdd", "wrappingSub")), List(open, open, open))

  test("a body is that of the member itself, whatever name a capability gives it"):
    val both = "cap Both extends {Monoid combine -> plus}:\n    fn combine(o: Self) -> Self\n"
    val code = both + sum.replace("Monoid", "Both").replace("combine", "plus").replace("Add", "Sub") +
      "    fn combine(o: Sum) = Sum.Sum(self.n.wrappingAdd(o.n))\n"
    assertEquals(laws("Sum", code), List(open, open, open))
    assertEquals(laws("Sum", code.replace("Sub", "Add")), List(proved, proved, proved))

  test("a declared `==` is the one the laws speak of"):
    val eq = "M satisfies Eq:\n    fn eq(o: M) = self.n == o.n\n"
    val code = monoid("M", "M(n: u8, note: u8)", "M.M(0, 7)", "if self.n < o.n: o else: self")
    assertEquals(laws("M", code + eq), List(proved, proved, proved))
    assertEquals(laws("M", code), List(proved, failed, proved))

  test("the prelude's `Order` is a monoid by its body"):
    val text = scala.io.Source.fromResource("stdlib/prelude.fixed").mkString.linesIterator.toList
    val body = text.dropWhile(_ != "Order satisfies Monoid:").drop(1).takeWhile(_.startsWith(" "))
    val own = "data O:\n    Less\n    Equal\n    Greater\nO satisfies Monoid:\n" + body.mkString("", "\n", "\n")
    assertEquals(laws("O", own.replace("Order", "O")), List(proved, proved, proved))
