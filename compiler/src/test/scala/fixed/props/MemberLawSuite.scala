package fixed.props

import fixed.diagnostics.DiagCode
import fixed.diagnostics.DiagCode.*
import fixed.prover.PropStatus
import fixed.{SlowTests, compileCode}

/** The props that a capability states of its members (`spec/properties.md` Rule P3.1.a): shown for each satisfaction,
  * and facts of the calls on a type that upholds them.
  */
class MemberLawSuite extends SlowTests:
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
    val two = this.two.replace("= i\n", "= i.or(1)\n")
    val out = compiled(positive, least, s"$two${by("One")}")
    assertEquals(out.diagnostics.map(_.code).toList, List(W116))
    assert(out.diagnostics.head.message.contains("Mk.big is open for Two"), out.diagnostics)
    assertEquals(out.props.map(_.status), List(PropStatus.Open))
    assertEquals(codes(positive, least, s"$two${by("is Mk")}").toSet, Set(E080))
    assertEquals(codes(positive, "i.or(1)", by("One")).toSet, Set(E080))

  test("a satisfaction that breaks the prop is E102 there with the counterexample, and the prop is `failed`"):
    val out = compiled(positive, least, two)
    assertEquals(
      out.diagnostics.map(d => d.code -> d.message).toList,
      List(E102 -> "prop failed: Mk.big for Two; counterexample: x = Two, i = 0")
    )
    assertEquals(out.source.content.substring(out.diagnostics.head.span.start).takeWhile(_ != ':'), "Two satisfies Mk")
    assertEquals(out.props.map(v => v.status -> v.counterexample), List(PropStatus.Failed -> Some("x = Two, i = 0")))
    val small = "prop small: forall (x: Self, i: u64) -> x.mk(i) < 9"
    assertEquals(codes(s"$positive\n    $small", "i", ""), List(E102, E102), "one for each law")
    assertEquals(codes(s"$positive\n    $small", "3", s"${two.replace("= i\n", "= i.or(1)\n")}"), List(W116, W116))

  test("a prop that names a value parameter is shown for the value that each satisfaction gives it"):
    val lib =
      "data One:\n    One\n\ndata Two:\n    Two\n\ncap Fix of (n: u64, A):\n    fn pick -> A\n    fn count -> u64\n" +
        "    prop exact: forall (c: Self) -> c.count() == n\n\ncap Three extends Fix of (3, u8)\n\n" +
        "cap Mid of (m: u64) extends Fix of (m, u8)\n\n"
    def found(code: String) = compileCode(s"$lib$code\nfn main() -> () = ()\n")
    def fixes(one: String, clause: String, count: Int) =
      s"$one satisfies $clause:\n    fn pick = 1\n    fn count = $count\n\n"
    for clause <- List("Fix of (3, u8)", "Three", "Mid of (3)") do
      val out = found(fixes("One", clause, 3))
      assertEquals(out.diagnostics.toList, Nil, clause)
      assertEquals(out.props.map(_.status), List(PropStatus.Proved), clause)
      assertEquals(
        found(fixes("One", clause, 4)).diagnostics.map(d => d.code -> d.message).toList,
        List(E102 -> "prop failed: Fix.exact for One; counterexample: n = 3, c = One"),
        clause
      )

    /** The prop is no fact of a call: the two values here have different `n`. */
    val both = fixes("One", "Fix of (3, u8)", 3) + fixes("Two", "Fix of (5, u8)", 5)
    val mixed =
      "fn low() -> cap of u64 =\n    prop low: Self < 1\n\nfn f(b: is Fix of (3, u8), c: is Fix of (5, u8)) -> " +
        "u64 is low() = if b.count() == c.count(): 0 else: 1\n"
    assertEquals(found(both).diagnostics.toList, Nil)
    assertEquals(found(both + mixed).diagnostics.map(_.code).toList, List(E107))

    val hidden = lib.replace("forall (c: Self) -> c.count() == n", "forall (n: Self) -> n.count() == 3")
    val out = compileCode(s"$hidden${fixes("One", "Fix of (9, u8)", 3)}fn main() -> () = ()\n")
    assertEquals(out.diagnostics.toList, Nil, "a binder hides the parameter")

  test("`assume prop` in a satisfaction trusts the prop for its type only"):
    val open = two.replace("= i\n\n", "= i.or(1)\n")
    val trusted = s"$open    assume prop big\n\n"
    val out = compiled(positive, least, s"$trusted${by("is Mk")}${by("Two").replace("fn f", "fn g")}")
    assertEquals(out.diagnostics.toList, Nil)
    assertEquals(out.props.map(v => v.name -> v.status), List("Mk.big" -> PropStatus.Assumed))
    assertEquals(codes(positive, least, trusted.replace("prop big", "prop Mk.big")), Nil, "named by its capability")
    val three = s"$open\n".replace("Two", "Three")
    val left = compiled(positive, least, s"$trusted$three")
    assertEquals(left.diagnostics.map(_.code).toList, List(W116), "the others are still checked")
    assert(left.diagnostics.head.message.contains("open for Three"), left.diagnostics)
    assertEquals(codes(positive, "i", trusted), List(E102))
    assertEquals(codes(positive, least, s"$trusted$three${by("is Mk")}").toSet, Set(E080))

  test("`assume prop` in a satisfaction covers no prop that the prover decides, and names one that is stated"):
    val trust = "\n    assume prop big"
    val broken = compiled(positive, s"i$trust", "")
    assertEquals(broken.diagnostics.map(_.code).toList, List(E102))
    assertEquals(broken.props.map(_.status), List(PropStatus.Failed))
    val proved = compiled(positive, s"$least$trust", "")
    assertEquals(proved.diagnostics.map(_.code).toList, List(W108))
    assertEquals(proved.props.map(_.status), List(PropStatus.Proved))
    assertEquals(codes(positive, s"$least${trust}ger", ""), List(T001))
    assertEquals(codes(s"assume $positive", s"$least$trust", ""), List(T001), "the capability trusts it already")
    val more = "cap More extends Mk:\n    fn more -> u64\n\ndata Two:\n    Two\n\nTwo satisfies More:\n"
    val through = s"$more    fn more -> u64 = 0\n    fn mk(i: u64) -> u64 = i.or(1)\n    assume prop big\n\n"
    assertEquals(codes(positive, least, through), Nil, "through `extends`")

  test("a satisfaction through `extends` answers for the prop, and a data invariant refutes nothing that it excludes"):
    val more = "cap More extends Mk:\n    fn more -> u64\n\nTwo satisfies More:\n    fn more -> u64 = 0\n"
    assertEquals(codes(positive, least, s"data Two:\n    Two\n\n$more    fn mk(i: u64) -> u64 = i\n\n"), List(E102))
    val some = "data Pos:\n    Pos(k: u64)\n    prop pos: forall (d: Self) -> 0 < d.k\n\nPos satisfies Mk:\n"
    assertEquals(codes(positive, least, s"$some    fn mk(i: u64) -> u64 = self.k\n\n"), Nil)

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
