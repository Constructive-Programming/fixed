package fixed.prover

import fixed.compileCode

/** Proofs by induction (`spec/properties.md` Rule P7.2.d; the rule itself is `formal/Fixed/Induction.lean`). */
class InductionSuite extends munit.FunSuite:
  private def verdicts(code: String): Map[String, PropVerdict] =
    val unit = compileCode(s"$code\nfn main() -> () = ()\n")
    val errors = unit.diagnostics.filter(_.isError).map(_.message)
    assertEquals(errors.filterNot(_.startsWith("prop failed")), Nil)
    unit.props.map(v => v.name -> v).toMap

  /** The props of `code` by status: those proved, refuted and open. */
  private def are(code: String)(proved: String*)(failed: String*)(open: String*): Unit =
    val found = verdicts(code).view.mapValues(_.status).toMap
    val expected = List(PropStatus.Proved -> proved, PropStatus.Failed -> failed, PropStatus.Open -> open)
    expected.foreach((s, ns) => ns.foreach(n => assertEquals(found.get(n), Some(s), n)))

  private val list = "data L:\n    N\n    C(h: u64, t: L)\n"

  test("a prop of a list is shown by its tail, and a false one is not"):
    are(
      s"""${list}fn le(a: L, b: L) -> bool = match a:
         |    L.N => true
         |    L.C(h, t) => match b:
         |        L.N => false
         |        L.C(k, u) => h < k || h == k && le(t, u)
         |fn most(a: L, n: u64) -> bool = match a:
         |    L.N => true
         |    L.C(h, t) => h <= n && most(t, n)
         |fn never(a: L) -> bool = match a:
         |    L.N => false
         |    L.C(_, t) => never(t)
         |fn short(a: L) -> bool = match a:
         |    L.N => true
         |    L.C(_, t) => match t:
         |        L.N => true
         |        L.C(_, u) => match u:
         |            L.N => true
         |            L.C(_, _) => false
         |prop reflexive: forall (a: L) -> le(a, a)
         |prop transitive: forall (a: L, b: L, c: L) -> le(a, b) && le(b, c) implies le(a, c)
         |prop total: forall (a: L, b: L) -> le(a, b) || le(b, a)
         |prop same: forall (a: L, b: L) -> le(a, b) && le(b, a) implies a == b
         |prop more: forall (a: L, n: u64, m: u64) -> most(a, n) && n <= m implies most(a, m)
         |prop off: forall (a: L) -> !never(a)
         |prop symmetric: forall (a: L, b: L) -> le(a, b) implies le(b, a)
         |prop fewer: forall (a: L, n: u64, m: u64) -> most(a, n) && m <= n implies most(a, m)
         |prop on: forall (a: L) -> never(a)
         |prop brief: forall (a: L) -> short(a) || never(a)""".stripMargin
    )("reflexive", "transitive", "total", "same", "more", "off")("symmetric", "fewer", "on")("brief")

  test("a prop at the top level is a lemma"):
    val code = (lemma: String) =>
      s"""fn even(n: u64) -> bool = if n == 0: true else: !even(n - 1)
         |fn twice(n: u64) -> bool = if n == 0: true else: if n == 1: false else: twice(n - 2)
         |${lemma}prop agree: forall (n: u64) -> twice(n) == even(n)""".stripMargin
    val evens = "prop evens: forall (n: u64) -> even(n) == (n % 2 == 0)\n"
    assertEquals(verdicts(code(""))("agree").status, PropStatus.Open)
    val agree = verdicts(code(evens))("agree")
    assertEquals(agree.status, PropStatus.Proved)
    assert(agree.premises.contains("evens"), agree.premises)

  test("a prop of an integer is shown by those below it or above it"):
    are(
      """fn even(n: u64) -> bool = if n == 0: true else: !even(n - 1)
        |fn down(a: u8, b: u8) -> bool = if a == 0 || b == 0: a <= b else: down(a - 1, b - 1)
        |fn up(n: u64) -> bool = if n >= 100: n >= 100 else: up(n + 1)
        |fn twice(n: u64) -> bool = if n == 0: true else: if n == 1: false else: twice(n - 2)
        |fn far(n: u64) -> bool = if n / 3 == 777: false else: if n == 0: true else: far(n - 1)
        |prop evens: forall (n: u64) -> even(n) == (n % 2 == 0)
        |prop order: forall (a: u8, b: u8) -> down(a, b) == (a <= b)
        |prop climbs: forall (n: u64) -> up(n)
        |prop agree: forall (n: u64) -> twice(n) == even(n)
        |prop all: forall (n: u64) -> even(n)
        |prop near: forall (n: u64) -> far(n)""".stripMargin
    )("evens", "order", "climbs", "agree")("all")("near")

  test("a tree needs the other laws of its order as lemmas, and two props do not show each other"):
    val tree = verdicts(
      """data T:
        |    E
        |    B(l: T, x: u8, r: T)
        |T satisfies Ord:
        |    fn compare(other: T) = match self:
        |        T.E => match other:
        |            T.E => Order.Equal
        |            T.B(_, _, _) => Order.Less
        |        T.B(l, x, r) => match other:
        |            T.E => Order.Greater
        |            T.B(m, y, s) => l.compare(m).fold(
        |                () -> Order.Less,
        |                () -> x.compare(y).fold(() -> Order.Less, () -> r.compare(s), () -> Order.Greater),
        |                () -> Order.Greater
        |            )""".stripMargin
    )
    assertEquals(tree.values.map(_.status).toSet, Set(PropStatus.Proved))
    assert(tree("T.StrictPartialOrd.transitive").premises.contains("T.PartialOrd.congruent"))
    are(
      s"""${list}fn p(a: L) -> bool = match a:
         |    L.N => true
         |    L.C(h, t) => h / 3 != 777 && p(t)
         |fn q(a: L) -> bool = match a:
         |    L.N => true
         |    L.C(h, t) => h / 3 != 777 && q(t)
         |prop one: forall (a: L) -> p(a)
         |prop two: forall (a: L) -> p(a) == q(a)
         |prop three: forall (a: L) -> q(a)""".stripMargin
    )("two")()("one", "three")

  test("a compare that is no order is refuted, and its laws are not shown by themselves"):
    val code = (body: String) =>
      s"""${list}L satisfies Ord:
         |    fn compare(other: L) = match self:
         |        L.N => match other:
         |            L.N => Order.Equal
         |            L.C(_, _) => Order.Less
         |        L.C(h, t) => match other:
         |            L.N => Order.Greater
         |            L.C(k, u) => $body""".stripMargin
    are(code("t.compare(u)"))("L.StrictPartialOrd.irreflexive")("L.PartialOrd.nonStrict")()
    are(code("h.compare(k).fold(() -> Order.Less, () -> Order.Less, () -> Order.Greater)"))()(
      "L.StrictPartialOrd.irreflexive"
    )()
