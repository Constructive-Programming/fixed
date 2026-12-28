package fixed.prover

import fixed.compileCode

/** Proofs by induction (`spec/properties.md` Rule P7.2.d; the rule itself is `formal/Fixed/Induction.lean`). */
class InductionSuite extends fixed.SlowTests:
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
      s"""${list}rec fn le(a: L, b: L) -> bool = match a:
         |    L.N => true
         |    L.C(h, t) => match b:
         |        L.N => false
         |        L.C(k, u) => h < k || h == k && le(t, u)
         |rec fn most(a: L, n: u64) -> bool = match a:
         |    L.N => true
         |    L.C(h, t) => h <= n && most(t, n)
         |rec fn never(a: L) -> bool = match a:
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
      s"""rec fn even(n: u64) -> bool = if n == 0: true else: !even(n - 1)
         |rec fn twice(n: u64) -> bool = if n == 0: true else: if n == 1: false else: twice(n - 2)
         |${lemma}prop agree: forall (n: u64) -> twice(n) == even(n)""".stripMargin
    val evens = "prop evens: forall (n: u64) -> even(n) == (n % 2 == 0)\n"
    assertEquals(verdicts(code(""))("agree").status, PropStatus.Open)
    val agree = verdicts(code(evens))("agree")
    assertEquals(agree.status, PropStatus.Proved)
    assert(agree.premises.contains("evens"), agree.premises)

  test("a prop of an integer is shown by those below it or above it"):
    are(
      """rec fn even(n: u64) -> bool = if n == 0: true else: !even(n - 1)
        |rec fn down(a: u8, b: u8) -> bool = if a == 0 || b == 0: a <= b else: down(a - 1, b - 1)
        |rec fn up(n: u64) -> bool = if n >= 100: n >= 100 else: up(n + 1)
        |rec fn twice(n: u64) -> bool = if n == 0: true else: if n == 1: false else: twice(n - 2)
        |rec fn far(n: u64) -> bool = if n / 3 == 777: false else: if n == 0: true else: far(n - 1)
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
        |    rec fn compare(other: T) = match self:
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
      s"""${list}rec fn p(a: L) -> bool = match a:
         |    L.N => true
         |    L.C(h, t) => h / 3 != 777 && p(t)
         |rec fn q(a: L) -> bool = match a:
         |    L.N => true
         |    L.C(h, t) => h / 3 != 777 && q(t)
         |prop one: forall (a: L) -> p(a)
         |prop two: forall (a: L) -> p(a) == q(a)
         |prop three: forall (a: L) -> q(a)""".stripMargin
    )("two")()("one", "three")

  test("a compare that is no order is refuted, and its laws are not shown by themselves"):
    val code = (body: String) =>
      s"""${list}L satisfies Ord:
         |    rec fn compare(other: L) = match self:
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

  test("a function that returns a list is read by its cases, and a false claim has a counterexample"):
    val code =
      s"""${list}L satisfies Monoid:
         |    Self.fn zero = L.N
         |    rec fn combine(o: L) = match self:
         |        L.N => o
         |        L.C(h, t) => L.C(h, t.combine(o))
         |rec fn back(a: L) -> L = match a:
         |    L.N => L.N
         |    L.C(h, t) => back(t).combine(L.C(h, L.N))
         |rec fn even(a: L) -> bool = match a:
         |    L.N => true
         |    L.C(_, t) => !even(t)
         |prop over: forall (a: L, b: L) -> back(a.combine(b)) == back(b).combine(back(a))
         |prop twice: forall (a: L) -> back(back(a)) == a
         |prop both: forall (a: L, b: L) -> even(a.combine(b)) == (even(a) == even(b))
         |prop swap: forall (a: L, b: L) -> a.combine(b) == b.combine(a)
         |prop once: forall (a: L) -> back(a) == a""".stripMargin
    are(code)("over", "twice", "both", "L.Monoid.associates")("swap", "once")()
    val twice = verdicts(code)("twice").premises.toSet
    assert(Set("over", "back#body", "L.Monoid.combine#body").subsetOf(twice), twice)
    are(code.linesIterator.filterNot(_.startsWith("prop over")).mkString("\n"))()()("twice")

  test("a tree by both of its parts"):
    are(
      """data T:
        |    E
        |    B(l: T, x: u8, r: T)
        |rec fn mirror(t: T) -> T = match t:
        |    T.E => T.E
        |    T.B(l, x, r) => T.B(mirror(r), x, mirror(l))
        |rec fn put(t: T, n: u8) -> T = match t:
        |    T.E => T.B(T.E, n, T.E)
        |    T.B(l, x, r) => if n < x: T.B(put(l, n), x, r) else: T.B(l, x, put(r, n))
        |rec fn has(t: T, n: u8) -> bool = match t:
        |    T.E => false
        |    T.B(l, x, r) => n == x || has(l, n) || has(r, n)
        |prop twice: forall (t: T) -> mirror(mirror(t)) == t
        |prop puts: forall (t: T, n: u8, m: u8) -> has(put(t, n), m) == (n == m || has(t, m))
        |prop once: forall (t: T) -> mirror(t) == t""".stripMargin
    )("twice", "puts")("once")()

  test("two types that hold each other, and two functions that call each other"):
    are(
      """data Rose:
        |    Rose(k: u8, kids: Kids)
        |data Kids:
        |    Nil
        |    Cons(r: Rose, rest: Kids)
        |data A:
        |    A(b: B)
        |data B:
        |    B(a: A)
        |rec fn flip(r: Rose) -> Rose = match r:
        |    Rose.Rose(k, ks) => Rose.Rose(k, flips(ks))
        |rec fn flips(ks: Kids) -> Kids = match ks:
        |    Kids.Nil => Kids.Nil
        |    Kids.Cons(r, rest) => Kids.Cons(flip(r), flips(rest))
        |prop same: forall (r: Rose) -> flip(r) == r
        |prop kids: forall (ks: Kids) -> flips(ks) == ks
        |prop none: forall (a: A, ks: Kids) -> flips(ks) == ks""".stripMargin
    )("same", "kids")()("none")

  test("a compare by a function on integers, and props at the top level as lemmas of a type's laws"):
    val opq = (call: String) => s"data Opq:\n    Opq(n: u8)\nOpq satisfies Ord:\n    fn compare(other: Opq) = $call\n"
    val laws = List("StrictPartialOrd.irreflexive", "StrictPartialOrd.transitive", "PartialOrd.nonStrict", "Ord.total")
      .map(l => s"Opq.$l")
    are(
      "rec fn down(a: u8, b: u8) -> Order = if a == 0 || b == 0: a.compare(b) else: down(a - 1, b - 1)\n" +
        opq("down(self.n, other.n)")
    )(laws*)()()
    are(
      """rec fn coarse(a: u8, b: u8, k: u8) -> Order = if k == 0: Order.Equal else: (a / k).compare(b / k).fold(
        |    () -> Order.Less, () -> coarse(a, b, k - 1), () -> Order.Greater)
        |prop same: forall (a: u8, b: u8, k: u8) -> a == b implies coarse(a, b, k) == Order.Equal
        |prop less: forall (a: u8, b: u8, k: u8) -> k > 0 && a < b implies coarse(a, b, k) == Order.Less
        |prop more: forall (a: u8, b: u8, k: u8) -> k > 0 && a > b implies coarse(a, b, k) == Order.Greater
        |""".stripMargin + opq("coarse(self.n, other.n, 8)")
    )(laws*)()()

  private val sorting =
    s"""${list}fn low(a: L, n: u64) -> bool = match a:
       |    L.N => true
       |    L.C(h, _) => n <= h
       |rec fn sorted(a: L) -> bool = match a:
       |    L.N => true
       |    L.C(h, t) => low(t, h) && sorted(t)
       |""".stripMargin

  test("two lists that get shorter in turn, with a lemma of a function that does not call itself"):
    val code =
      s"""${sorting}rec fn merge(a: L, b: L) -> L = match a:
         |    L.N => b
         |    L.C(h, t) => match b:
         |        L.N => a
         |        L.C(k, u) => if h <= k: L.C(h, merge(t, b)) else: L.C(k, merge(a, u))
         |rec fn has(a: L, n: u64) -> bool = match a:
         |    L.N => false
         |    L.C(h, t) => h == n || has(t, n)
         |prop lows: forall (a: L, b: L, n: u64) -> low(a, n) && low(b, n) implies low(merge(a, b), n)
         |prop order: forall (a: L, b: L) -> sorted(a) && sorted(b) implies sorted(merge(a, b))
         |prop holds: forall (a: L, b: L, n: u64) -> has(merge(a, b), n) == (has(a, n) || has(b, n))
         |prop swap: forall (a: L, b: L) -> merge(a, b) == merge(b, a)""".stripMargin
    are(code)("lows", "order", "holds")("swap")()
    assert(verdicts(code)("order").premises.contains("lows"))

  test("a sort sorts"):
    are(
      s"""${sorting}rec fn put(a: L, n: u64) -> L = match a:
         |    L.N => L.C(n, L.N)
         |    L.C(h, t) => if n <= h: L.C(n, a) else: L.C(h, put(t, n))
         |rec fn sort(a: L) -> L = match a:
         |    L.N => L.N
         |    L.C(h, t) => put(sort(t), h)
         |prop lows: forall (a: L, n: u64, m: u64) -> low(a, m) && m <= n implies low(put(a, n), m)
         |prop puts: forall (a: L, n: u64) -> sorted(a) implies sorted(put(a, n))
         |prop sorts: forall (a: L) -> sorted(sort(a))""".stripMargin
    )("lows", "puts", "sorts")()()

  test("integers in an order: one falls, or stays and the next falls, each up or down"):
    are(
      """rec fn scan(x: u8, y: u8, w: u8, h: u8) -> bool =
        |    if y >= h: y >= h else: if x >= w: scan(0, y + 1, w, h) else: scan(x + 1, y, w, h)
        |rec fn cube(x: u8, y: u8, z: u8) -> bool = if z == 0: true else:
        |    if y == 0: cube(9, 9, z - 1) else: if x == 0: cube(9, y - 1, z) else: cube(x - 1, y, z)
        |rec fn meet(lo: u64, hi: u64) -> bool =
        |    if lo >= hi: true else: if lo % 2 == 0: meet(lo + 1, hi) else: meet(lo, hi - 1)
        |prop scans: forall (x: u8, y: u8, w: u8, h: u8) -> scan(x, y, w, h)
        |prop cubes: forall (x: u8, y: u8, z: u8) -> cube(x, y, z)
        |prop meets: forall (a: u64, b: u64) -> meet(a, b)
        |prop never: forall (x: u8, y: u8, w: u8, h: u8) -> !scan(x, y, w, h)""".stripMargin
    )("scans", "cubes", "meets")("never")()
