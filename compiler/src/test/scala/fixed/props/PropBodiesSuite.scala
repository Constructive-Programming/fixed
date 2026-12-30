package fixed.props

import fixed.compileCode
import fixed.diagnostics.DiagCode
import fixed.prover.PropStatus

/** The bodies of the functions and members that a prop calls (`spec/properties.md` Rule P4.2.b). */
class PropBodiesSuite extends fixed.SlowTests:
  private def statuses(code: String): Map[String, PropStatus] =
    val unit = compileCode(s"$code\nfn main() -> () = ()\n")
    assertEquals(unit.diagnostics.filter(d => d.isError && !d.message.startsWith("prop failed")).map(_.message), Nil)
    unit.props.map(v => v.name -> v.status).toMap

  private def are(code: String)(proved: String*)(failed: String*)(open: String*): Unit =
    val found = statuses(code)
    val expected = proved.map(_ -> PropStatus.Proved) ++ failed.map(_ -> PropStatus.Failed) ++
      open.map(_ -> PropStatus.Open)
    expected.foreach((n, s) => assertEquals(found.get(n), Some(s), n))

  test("a function of the file is its body, one that a body calls too, whatever the names of the parameters"):
    are(
      """fn top(a: u64, b: u64) -> u64 =
        |    let c = a < b
        |    if c: b else: a
        |fn top3(a: u64, b: u64, c: u64) -> u64 = top(top(a, b), c)
        |fn even(x: u64) -> bool = x % 2 == 0
        |prop bound: forall (a: u64, b: u64, c: u64) -> a <= top3(a, b, c) && c <= top3(a, b, c)
        |prop last: forall (a: u64, b: u64, c: u64) -> top3(a, b, c) == top(a, b)
        |prop sum: forall (a: u64, b: u64) -> a < 100 implies top(a + 1, b) > a
        |prop evens: forall (x: u64) -> even(x) implies x % 2 == 0
        |prop odd: forall (x: u64) -> even(x)""".stripMargin
    )("bound", "sum", "evens")("last", "odd")()

  test("a `bool` argument and a `bool` result are truth values"):
    are(
      """data P:
        |    P(x: u64, y: bool)
        |fn neg(b: bool) -> bool = !b
        |fn pick(c: bool, x: u64, y: u64) -> u64 = if c: x else: y
        |fn same(a: P, b: P) -> bool = a.x == b.x && a.y == b.y
        |prop twice: forall (b: bool) -> neg(neg(b)) == b
        |prop swap: forall (b: bool, x: u64, y: u64) -> pick(!b, x, y) == pick(b, y, x)
        |prop keep: forall (b: bool, x: u64, y: u64) -> pick(!b, x, y) == pick(b, x, y)
        |prop sym: forall (a: P, b: P) -> same(a, b) == same(b, a)""".stripMargin
    )("twice", "swap", "sym")("keep")()

  test("a function that calls itself is its body at each value the prop names"):
    are(
      """data L:
        |    N
        |    C(h: u64, t: L)
        |rec fn has(l: L, x: u64) -> bool = match l:
        |    L.N => false
        |    L.C(h, t) => h == x || has(t, x)
        |fn front(l: L, x: u64) -> L = L.C(x, l)
        |prop head: forall (l: L, x: u64) -> has(front(l, x), x)
        |prop kept: forall (l: L, x: u64, y: u64) -> has(l, y) implies has(L.C(x, l), y)
        |prop none: forall (l: L, x: u64) -> !has(l, x)""".stripMargin
    )("head", "kept")("none")()

  test("a function that is passed is read where it is called"):
    are(
      """fn step(x: u64, y: u64, rest: () -> bool) -> bool = if x == y: rest() else: false
        |fn twice(f: (u64) -> u64, x: u64) -> u64 = f(f(x))
        |prop sym: forall (x: u64, y: u64, b: bool) -> step(x, y, () -> b) == step(y, x, () -> b)
        |prop trans: forall (x: u64, y: u64, z: u64, b: bool, c: bool) ->
        |    step(x, y, () -> b) && step(y, z, () -> c) implies step(x, z, () -> b && c)
        |prop wrong: forall (x: u64, y: u64, b: bool) -> step(x, y, () -> b) == b
        |prop same: forall (x: u64) -> twice((a) -> a, x) == x""".stripMargin
    )("sym", "trans", "same")("wrong")()

  test("a function that some arguments make abort or that a type's invariant bounds is not its body"):
    are(
      """fn between(min: N is Ord, max: N) -> cap of N =
        |    prop inRange: min <= Self && Self <= max
        |data Small:
        |    Small(n: u64)
        |    prop low: forall (s: Self) -> s.n < 10
        |fn part(x: u64, y: u64 is between(1, 10)) -> u64 = x / y
        |fn read(s: Small) -> bool = s.n < 10
        |prop zero: forall (x: u64) -> part(x, 0) == 7
        |prop small: forall (s: Small) -> read(s)""".stripMargin
    )()()("zero", "small")

  private val cap =
    """cap Same:
      |    fn same(other: Self) -> bool
      |    prop refl: forall (a: Self) -> a.same(a)
      |    prop sym: forall (a: Self, b: Self) -> a.same(b) == b.same(a)
      |data P:
      |    P(x: u64, y: bool)
      |P satisfies Same:
      |""".stripMargin

  test("a prop of a capability is shown of each type by the body of its member"):
    def open(body: String) =
      compileCode(s"$cap    fn same(other: P) = $body\nfn main() -> () = ()\n").diagnostics.map(d =>
        (d.code, d.message)
      )
    assertEquals(open("self.x == other.x && self.y == other.y"), Nil)
    assertEquals(
      open("self.x <= other.x"),
      List(DiagCode.W116 -> "prop Same.sym is open for P: the prover does not show it of the bodies that P gives")
    )

  test("no function removes a check of its own by a prop that its body shows"):
    val code =
      """cap K:
        |    fn k -> u64
        |    prop low: forall (a: Self) -> g(a.k()) >= 0 implies a.k() <= 5
        |data T:
        |    T(x: u64)
        |T satisfies K:
        |    fn k = self.x
        |fn g(n: u64) -> u64 = 5 - n
        |fn main() -> () = ()
        |""".stripMargin
    assertEquals(compileCode(code).diagnostics.filter(_.isError).map(_.code), List(DiagCode.E080))

  /** The prelude's step `name` of a derivation, and which of its `laws` hold with another `body`, that of `step`. */
  private def step(name: String, body: String, laws: List[String]): String => List[String] =
    val text = scala.io.Source.fromResource("stdlib/prelude.fixed").mkString.replace(name, "step")
    val written = text.substring(text.indexOf("fn step("), text.indexOf("\n\n", text.indexOf("fn step(")))
    assert(written.contains(body), written)
    are(written)(laws*)()()
    other =>
      val held = statuses(written.replace(body, other)).collect { case (n, PropStatus.Proved) => n }
      laws.filterNot(held.toSet)

  /** The induction from these props to the laws of `Eq` on every data type is `formal/Fixed/Derivation.lean`. */
  test("the prover shows the laws of the prelude's step of `==`, and not those of a wrong step (Rule S4.7.d)"):
    val laws = List("sameReflexive", "sameSymmetric", "sameTransitive", "sameEach")
    val broken = step("sameField", "if a == b: rest() else: false", laws)
    assertEquals(broken("if a == b: false else: rest()"), List("sameReflexive", "sameTransitive", "sameEach"))
    assertEquals(broken("if a == b: true else: rest()"), List("sameTransitive", "sameEach"))
    assertEquals(broken("a == b"), List("sameEach"), "an equivalence that forgets the other fields")

  private val orderLaws = List("orderReversed", "orderTransitive", "orderEach")

  private def brokenOrder: String => List[String] =
    step("orderField", "a.compare(b).fold(() -> Order.Less, () -> rest(), () -> Order.Greater)", orderLaws)

  test("the prover shows the laws of the prelude's step of `compare`, and not those of a wrong step (Rule S4.8.b)"):
    val broken = brokenOrder
    assertEquals(broken("a.compare(b).fold(() -> Order.Less, () -> rest(), () -> rest())"), orderLaws)
    assertEquals(
      broken("a.compare(b).fold(() -> Order.Less, () -> Order.Less, () -> Order.Greater)"),
      List("orderReversed", "orderEach")
    )
    assertEquals(broken("if a == b: rest() else: Order.Less"), orderLaws)

  test("a step of `compare` that orders in another way has the laws of an order, and not that of each field"):
    val broken = brokenOrder
    val orders = List(
      "a.compare(b).fold(() -> Order.Greater, () -> rest(), () -> Order.Less)" -> "the largest first",
      "rest().fold(() -> Order.Less, () -> a.compare(b), () -> Order.Greater)" -> "the last field first",
      "a.compare(b)" -> "the first field alone"
    )
    orders.foreach((body, what) => assertEquals(broken(body), List("orderEach"), what))

  test("a value of `Order` is folded by its variants, at `bool`, an integer and `Order`; a type of the program is not"):
    are(
      """fn back(o: Order) -> Order = o.fold(() -> Order.Greater, () -> Order.Equal, () -> Order.Less)
        |fn sign(o: Order) -> i64 = o.fold(() -> -1, () -> 0, () -> 1)
        |prop twice: forall (o: Order) -> back(back(o)) == o
        |prop signs: forall (o: Order) -> (sign(o) == 1) == (o == Order.Greater)
        |prop least: forall (o: Order) -> o.fold(() -> true, () -> false, () -> false) == (o == Order.Less)
        |prop compared: forall (a: u64, b: u64) -> back(a.compare(b)) == back(back(b.compare(a)))
        |prop turned: forall (o: Order) -> (sign(back(o)) == 1) == (sign(o) == -1)
        |prop ways: forall (a: u64, b: u64) -> sign(a.compare(b)) == sign(back(b.compare(a)))
        |prop above: forall (a: u64, b: u64) -> (sign(a.compare(b)) == 1) == (a > b)
        |prop kept: forall (o: Order) -> sign(back(o)) == sign(o)
        |prop same: forall (o: Order) -> back(o) == o""".stripMargin
    )("twice", "signs", "least", "compared", "turned", "ways", "above")("same", "kept")()
    are(
      """data Way:
        |    Less
        |    Equal
        |    Greater
        |Way satisfies Ordering:
        |    Greater as lt
        |    Equal as eq
        |    Less as gt
        |prop swapped: forall (w: Way) -> w.fold(() -> true, () -> false, () -> false) == (w == Way.Less)""".stripMargin
    )()()("swapped")
