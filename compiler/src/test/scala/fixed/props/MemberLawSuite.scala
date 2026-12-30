package fixed.props

import fixed.compileCode
import fixed.diagnostics.DiagCode
import fixed.diagnostics.DiagCode.*
import fixed.prover.PropStatus

/** The props that a capability states of its members (`spec/properties.md` Rule P3.1.a): shown for each satisfaction,
  * and facts of the calls on a type that upholds them.
  */
class MemberLawSuite extends munit.FunSuite:
  private def compiled(props: String, one: String, code: String) =
    compileCode(
      s"""data One:
         |    One
         |
         |cap Mk:
         |    fn mk(i: u64) -> u64
         |    $props
         |
         |One satisfies Mk:
         |    fn mk(i: u64) -> u64 = $one
         |
         |$code
         |fn main() -> () = ()
         |""".stripMargin
    )

  private def codes(props: String, one: String, code: String): List[DiagCode] =
    compiled(props, one, code).diagnostics.map(_.code).toList

  private val positive = "prop big: forall (x: Self, i: u64) -> 0 < x.mk(i)"
  private val rising = "prop up: forall (x: Self, i: u64, j: u64) -> i <= j implies x.mk(i) <= x.mk(j)"
  private val least = "if i < 5: 5 else: i"
  private def by(on: String) = s"fn f(x: $on, i: u64, n: u64) -> u64 = n / x.mk(i)\n"
  private val two = "data Two:\n    Two\n\nTwo satisfies Mk:\n    fn mk(i: u64) -> u64 = i\n\n"

  test("a prop that every satisfaction upholds is `proved`, and a fact through a bound"):
    assertEquals(codes(positive, least, by("is Mk")), Nil)
    assertEquals(compiled(positive, least, "").props.map(v => v.name -> v.status), List("Mk.big" -> PropStatus.Proved))
    val apart = "fn f(x: is Mk, i: u64, j: u64) -> u64 = if i < j: x.mk(j) - x.mk(i) else: 0\n"
    assertEquals(codes(rising, least, apart), Nil, "two calls")
    assertEquals(codes(rising, least, apart.replace("i < j", "j < i")), List(E080), "the wrong order")

  test("a satisfaction that leaves the prop open is W116, and only calls on the types that uphold it use it"):
    val out = compiled(positive, least, s"$two${by("One")}")
    assertEquals(out.diagnostics.map(_.code).toList, List(W116))
    assert(out.diagnostics.head.message.contains("Mk.big is open for Two"), out.diagnostics)
    assertEquals(out.props.map(_.status), List(PropStatus.Open))
    assertEquals(codes(positive, least, s"$two${by("is Mk")}").toSet, Set(E080))
    assertEquals(codes(positive, "i", by("One")).toSet, Set(E080))

  test("`assume prop` trusts it for every type, and a public capability's is no fact of a bound"):
    assertEquals(codes(s"assume $positive", least, s"$two${by("is Mk")}"), Nil)
    val public = compileCode(
      s"pub cap Mk:\n    fn mk(i: u64) -> u64\n    $positive\n\n${by("is Mk")}fn main() -> () = ()\n"
    )
    assertEquals(public.diagnostics.map(_.code).toList, List(E080))

  test("a capability that no type satisfies has no fact, so a false prop hides no E103 of another"):
    val props = List("plusOne: forall (d: Self) -> d.g + 1 == d.g", "noWrap: forall (d: Self) -> d.g + 1 > d.g")
    val out =
      compileCode(s"cap EP:\n    fn g -> u8\n${props.map(p => s"    prop $p\n").mkString}fn main() -> () = ()\n")
    assertEquals(out.diagnostics.map(_.code).toList, List(E103, E103))

  test("no proof in what a body runs rests on the prop that the body is to uphold"):
    val over = "fn over() -> cap of u64 =\n    prop ok: 0 < Self\n\n"
    val via = s"${over}fn via(x: is Mk, i: u64) -> u64 is over() = if i == 0: 1 else: x.mk(i - 1)\n"
    assertEquals(codes(positive, "via(self, i)", via).filter(_ == E107), List(E107))
