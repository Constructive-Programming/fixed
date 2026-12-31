package fixed.props

import fixed.compileCode
import fixed.prover.PropStatus

/** Functions in props (`spec/properties.md` Rule P4.2.c): those that a call is given and those that a `forall` binds. */
class PropFunctionsSuite extends PropVerdicts:
  private val list =
    """data L:
      |    N
      |    C(h: u64, t: L)
      |rec fn each(a: L, f: u64 -> u64) -> L = match a:
      |    L.N => L.N
      |    L.C(h, t) => L.C(f(h), each(t, f))
      |rec fn all(a: L, p: u64 -> bool) -> bool = match a:
      |    L.N => true
      |    L.C(h, t) => p(h) && all(t, p)
      |fn least(x: u64, y: u64) -> u64 = if x < y: x else: y
      |""".stripMargin

  test("a function that calls itself and takes one is read with what it is given"):
    are(
      s"""${list}fn inc(x: u64) -> u64 = x.wrappingAdd(1)
         |fn hidden(a: L, n: u64) -> L = each(a, (n) -> n)
         |fn named(a: L) -> L =
         |    let f = (x) -> x
         |    each(a, f)
         |prop same: forall (a: L) -> each(a, (x) -> x) == a
         |prop byName: forall (a: L) -> each(a, inc) == each(a, (x) -> x.wrappingAdd(1))
         |prop both: forall (a: L, n: u64, m: u64) -> each(each(a, (x) -> least(x, n)), (x) -> least(x, m)) == each(a, (x) -> least(x, least(n, m)))
         |prop inner: forall (a: L, n: u64) -> hidden(a, n) == a
         |prop bound: forall (a: L) -> named(a) == a
         |prop kept: forall (a: L, n: u64) -> all(each(a, (x) -> least(x, n)), (x) -> x <= n)
         |prop other: forall (a: L, n: u64, m: u64) -> each(a, (x) -> least(x, n)) == each(a, (x) -> least(x, m))
         |prop outer: forall (a: L, n: u64) -> hidden(a, n) == each(a, (x) -> n)""".stripMargin
    )("same", "byName", "both", "inner", "bound", "kept")("other", "outer")()

  test("a function that a forall binds is any function without effects"):
    are(
      s"""${list}prop fused: forall (a: L, f: u64 -> u64, g: u64 -> u64) -> each(each(a, f), g) == each(a, (x) -> g(f(x)))
         |prop moved: forall (a: L, f: u64 -> u64, p: u64 -> bool) -> all(each(a, f), p) == all(a, (x) -> p(f(x)))
         |prop equal: forall (x: u64, y: u64, f: u64 -> u64) -> x == y implies f(x) == f(y)
         |prop two: forall (f: (u64, bool) -> bool, x: u64) -> f(x, true) implies f(x, x == x)
         |prop turned: forall (a: L, f: u64 -> u64, g: u64 -> u64) -> each(each(a, f), g) == each(each(a, g), f)
         |prop unmoved: forall (a: L, f: u64 -> u64) -> each(a, f) == a
         |prop constant: forall (x: u64, y: u64, f: u64 -> u64) -> f(x) == f(y)
         |prop alike: forall (x: u64, f: u64 -> u64, g: u64 -> u64) -> f(x) == g(x)""".stripMargin
    )("fused", "moved", "equal", "two")()("turned", "unmoved", "constant", "alike")

  test("a function that a forall binds has no effects"):
    val code = "prop p: forall (x: u64, f: u64 -> u64 with Overflow) -> f(x) == f(x)\nfn main() -> () = ()\n"
    val errors = compileCode(code).diagnostics.filter(_.isError)
    assertEquals(errors.map(_.code), List(fixed.diagnostics.DiagCode.E100))

  test("the members that the compiler derives have the bodies that a program would write"):
    are(
      """data T:
        |    Leaf
        |    Node(l: T, k: u64, r: T)
        |fn flip(t: T) -> T = t.fold(() -> T.Leaf, (l, k, r) -> T.Node(r, k, l))
        |fn sum(t: T) -> u64 = t.fold(() -> 0, (l, k, r) -> l.wrappingAdd(k).wrappingAdd(r))
        |data W of A:
        |    Stop
        |    More(a: A, rest: W of A)
        |prop built: forall (t: T) -> t.fold(() -> T.Leaf, (l, k, r) -> T.Node(l, k, r)) == t
        |prop flips: forall (t: T) -> flip(flip(t)) == t
        |prop sums: forall (t: T) -> sum(flip(t)) == sum(t)
        |prop lazily: forall (t: T) -> t.para(() -> T.Leaf, (l, lf, k, r, rf) -> T.Node(lf(), k, r)) == t
        |prop fused: forall (w: W of u64, f: u64 -> u64, p: u64 -> bool) -> w.map(f).fold(() -> true, (x, r) -> p(x) && r) == w.fold(() -> true, (x, r) -> p(f(x)) && r)
        |prop flat: forall (t: T) -> flip(t) == t
        |prop unmapped: forall (w: W of u64) -> w.map((x) -> if x > 3: 3 else: x) == w""".stripMargin
    )("built", "flips", "sums", "lazily", "fused")("flat", "unmapped")()

  test("the prelude's folds of a list are read by the prelude's own code"):
    are(
      """prop right: forall (a: List of u64) -> a.foldRight(List.Nil, (x, r) -> List.Cons(x, r)) == a
        |prop mapped: forall (a: List of u64, f: u64 -> u64, g: u64 -> u64) -> a.map(f).map(g) == a.map((x) -> g(f(x)))
        |prop started: forall (a: List of u64, b: bool) -> a.fold(b, (r, x) -> r && x > 3) == (b && a.fold(true, (r, x) -> r && x > 3))
        |prop kept: forall (a: List of u64, p: u64 -> bool) -> a.filter(p).foldRight(true, (x, r) -> p(x) && r)
        |prop maybe: forall (a: Maybe of u64, f: u64 -> u64, g: u64 -> u64) -> a.map(f).map(g) == a.map((x) -> g(f(x)))
        |prop long: forall (a: List of u64, f: u64 -> u64) -> a.map(f).size == a.size
        |prop longer: forall (a: List of u64, x: u64) -> List.Cons(x, a).size == a.size.wrappingAdd(1)
        |prop all: forall (a: List of u64) -> a.fold(true, (r, x) -> r && x > 3)
        |prop start: forall (a: List of u64, b: bool) -> a.fold(b, (r, x) -> r && x > 3) == a.fold(true, (r, x) -> r && x > 3)""".stripMargin
    )("right", "mapped", "started", "kept", "maybe", "long", "longer")("all", "start")()

  test("a prop of any function is a lemma for the functions that a call is given"):
    val code = (lemma: String) =>
      s"""${list}rec fn onto(a: L, b: L) -> L = match a:
         |    L.N => b
         |    L.C(h, t) => onto(t, L.C(h, b))
         |${lemma}prop turned: forall (a: L, k: u64) -> each(onto(a, L.N), (x) -> x.wrappingAdd(k)) == onto(each(a, (x) -> x.wrappingAdd(k)), L.N)
         |""".stripMargin
    assertEquals(verdicts(code(""))("turned").status, PropStatus.Open)
    val lemma = "prop any: forall (a: L, b: L, f: u64 -> u64) -> each(onto(a, b), f) == onto(each(a, f), each(b, f))\n"
    val turned = verdicts(code(lemma))("turned")
    assertEquals(turned.status, PropStatus.Proved)
    assert(turned.premises.contains("any"), turned.premises)

  test("fields of one name in two variants are two fields"):
    are(
      """data E:
        |    X(v: u64, w: u64)
        |    Y(w: u64, v: u64)
        |data L:
        |    N
        |    C(h: E, t: L)
        |rec fn all(a: L, p: E -> bool) -> bool = match a:
        |    L.N => true
        |    L.C(h, t) => p(h) && all(t, p)
        |fn first(e: E) -> bool = match e:
        |    E.X(v, _) => v > 3
        |    E.Y(w, _) => w > 3
        |fn second(e: E) -> bool = match e:
        |    E.X(_, w) => w > 3
        |    E.Y(_, v) => v > 3
        |prop mixed: forall (a: L) -> all(a, first) == all(a, second)
        |prop one: forall (a: L) -> all(a, first) == all(a, (e) -> first(e))""".stripMargin
    )("one")("mixed")()
