package fixed.typer

import fixed.compileCode
import fixed.diagnostics.DiagCode
import fixed.diagnostics.DiagCode.*

/** Refinements on the parameters of a capability's method, `Updating.set` among them (`spec/effects.md` Rule E3.6.e,
  * `spec/stdlib.md` Rule S4.16.c): proved at each call, and no `Overflow` or `OutOfBounds` stands for a proof.
  */
class MemberRefinementSuite extends munit.FunSuite:
  private val prelude = """type Own = RandomAccess of (u64, u64) + Updating of (u64, u64)
                          |
                          |fn below(n: N is Ord) -> cap of N =
                          |    prop under: Self < n
                          |
                          |cap Slots:
                          |    fn put(first: u64 is below(9), second: u64 is below(first)) -> Self
                          |
                          |data Pair:
                          |    Pair(left: u64)
                          |
                          |fn zeros(n: u64) -> Own = Updating.tabulate(n, (_i) -> 0)
                          |
                          |""".stripMargin

  private def errors(code: String): List[(DiagCode, String)] =
    val text = s"$prelude$code\nfn main() -> () = ()\n"
    compileCode(text).diagnostics.filter(_.isError).map(d => (d.code, text.substring(d.span.start, d.span.end).trim))

  private def accepted(codes: String*): Unit = codes.foreach(c => assertEquals(errors(c), Nil, c))

  private def refused(cases: (String, List[(DiagCode, String)])*): Unit =
    cases.foreach((c, es) => assertEquals(errors(c), es, c))

  test("Rule S4.16.c: `set` needs an index proved below the size, by a test, a read or what built the array"):
    accepted(
      "fn f(a: Own, i: u64) -> Own = if i < a.size(): a.set(i, 1) else: a",
      "fn f(a: Own, i: u64) -> Own with OutOfBounds =\n    let v = a.at(i)\n    a.set(i, v)",
      "fn f(a: Own, i: u64) -> Own with OutOfBounds = a.set(i, a.at(i))",
      "fn f(a: Own, i: u64) -> Own with OutOfBounds = if a.at(i) > 3: a.set(i, 0) else: a",
      "fn f(a: Own, i: u64, j: u64) -> Own with OutOfBounds =\n    let (x, y) = (a.at(i), a.at(j))\n" +
        "    let b = a.set(i, y)\n    b.set(j, x)",
      "fn f() -> Own = zeros(4).set(3, 1).set(0, 2)",
      "fn f(n: u64) -> Own = if n > 2: zeros(n).set(2, 1) else: zeros(n)",
      "fn f(a: C is Updating of (A, u64), i: u64, v: A) -> C = if i < a.size(): a.set(i, v) else: a",
      "fn f(a: Own) -> Own = if 3 < a.size(): Updating.set(a, 3, 1) else: a",
      "prop p: forall (a: Array of u64, i: u64) -> i < a.size() implies a.set(i, 1).size() == a.size()"
    )
    refused(
      "fn f(a: Own, i: u64) -> Own = a.set(i, 1)" -> List(E107 -> "i"),
      "fn f(a: Own, i: u64) -> Own = if i <= a.size(): a.set(i, 1) else: a" -> List(E107 -> "i"),
      "fn f(a: Own, b: Own, i: u64) -> Own with OutOfBounds =\n    let v = a.at(i)\n    b.set(i, v)" ->
        List(E107 -> "i"),
      "fn f(a: Own, i: u64) -> Own with OutOfBounds =\n    let big = i > 9 && a.at(i) > 0\n" +
        "    if big: a else: a.set(i, 1)" -> List(E107 -> "i"),
      "fn f(a: Own, i: u64) -> Own with OutOfBounds =\n    let _g = (_u: u64) -> a.at(i)\n    a.set(i, 1)" ->
        List(E107 -> "i"),
      "fn f() -> Own = zeros(4).set(4, 1)" -> List(E107 -> "4"),
      "fn f(a: Own) -> Own = Updating.set(a, 3, 1)" -> List(E107 -> "3"),
      "prop p: forall (a: Array of u64, i: u64) -> a.set(i, 1).size() == a.size()" -> List(E107 -> "i")
    )

  test("what is known of another value's size holds of every type, of its reads only of the built-in array"):
    accepted("fn f(a: Own) -> Own =\n    let z = zeros(4)\n    if a.size() == z.size(): a.set(3, 1) else: a")
    refused(
      "fn f(a: Own, x: C is DenseIndexed of (u64, u64), i: u64) -> Own with OutOfBounds =\n    let v = x.at(i)\n" +
        "    if x.size() == a.size(): a.set(i, v) else: a" -> List(E107 -> "i")
    )

  /** `Boxed`, an array in a field, with these bodies in its satisfaction of `Updating`. */
  private def boxed(
      set: String = "Boxed.Boxed(self.cells.set(i, v))",
      size: String = "self.cells.size()",
      tabulate: String = "Boxed.Boxed(Updating.tabulate(n, f))",
      get: String = "self.cells.get(i)",
      more: String = ""
  ) =
    s"""data Boxed:
       |    Boxed(cells: Array of u64)
       |
       |Boxed satisfies Updating of (u64, u64):
       |    fn size = $size
       |    fn get(i: u64) = $get
       |    Self.fn tabulate(n: u64, f: u64 -> u64) = $tabulate
       |    fn set(i: u64, v: u64) = $set
       |    assume prop validIndex
       |$more
       |""".stripMargin

  test("the `set` of a type around an array takes its own index as proved, through the `size` it writes"):
    accepted(
      boxed(),
      boxed("if i < self.size(): Boxed.Boxed(self.cells.set(i, v)) else: self"),
      boxed() + "fn f(b: Boxed, i: u64) -> Boxed = if i < b.size(): b.set(i, 1).set(i, 2) else: b",
      boxed() + "fn f(b: Boxed, i: u64) -> Array of u64 = if i < b.size(): b.cells.set(i, 1) else: b.cells",
      boxed() + "fn f() -> Boxed =\n    let b = Boxed.Boxed(zeros(4))\n    b.set(3, 1)"
    )
    refused(
      boxed("Boxed.Boxed(self.cells.set(i + 1, v))") -> List(E107 -> "i + 1"),
      boxed(more = "    fn at(i: u64) = 0") -> List(E107 -> "i"),
      "cap Loose extends Updating of (u64, u64):\n    fn at(index: u64) -> u64 with OutOfBounds = 5\n\n" +
        boxed(more = "    assume prop built\n    assume prop kept\n    assume prop ended")
          .replace("satisfies Updating of (u64, u64)", "satisfies Loose") -> List(E107 -> "i"),
      boxed() + "fn f(b: Boxed) -> Boxed = b.set(0, 1)" -> List(E107 -> "0")
    )

  test("a type satisfies `Updating` or `Grid` only where its bodies keep the laws of their sizes, or it assumes them"):
    def broken(code: String) = compileCode(s"$prelude$code\nfn main() -> () = ()\n").diagnostics
      .filter(_.code == E112).flatMap(d => List("built", "kept", "ended").filter(l => d.message.contains(s".$l`")))
    assertEquals(broken(boxed()), Nil)
    assertEquals(
      broken(boxed(tabulate = "Boxed.Boxed(Updating.tabulate(3, (i) -> if i < n: f(i) else: 0))")),
      List("built")
    )
    assertEquals(broken(boxed(set = "Boxed.Boxed(zeros(3))")), List("kept"))
    assertEquals(broken(boxed(get = "Optional.some(3)")), List("ended"))
    assertEquals(broken(boxed(get = "Optional.some(3)", more = "    assume prop ended")), Nil)
    assertEquals(broken(framed("Framed.Framed(self.inner, self.tall, v)")), Nil)
    assertEquals(broken(framed("Framed.Framed(self.inner, v, 0)")), List("kept"))

  /** `Framed`, a grid in a field, with a field named as a side that is not the side, and this body of `set`. */
  private def framed(set: String) =
    s"""data Framed:
       |    Framed(inner: Raster of u64, tall: u64, width: u64)
       |
       |Framed satisfies Grid of u64:
       |    Self.fn tabulate(w: u64, h: u64, f: (u64, u64) -> u64) = Framed.Framed(Grid.tabulate(w, h, f), h, 0)
       |    fn width = self.inner.width
       |    fn height = self.tall
       |    fn at(x: u64, y: u64) = if y < self.inner.height: self.inner.at(x, y) else: 0
       |    fn pixels = self.inner.pixels
       |    fn set(x: u64, y: u64, v: u64) = $set
       |
       |""".stripMargin

  test("a body proves what the member states of a function it takes, at each call and wherever it passes it on"):
    val built = "    assume prop built"
    def makes(body: String) = "cap Mk:\n    Self.fn make(n: u64, f: (u64 is indexBelow(n)) -> u64) -> Self\n\n" +
      s"data Kept:\n    Kept(n: u64, f: u64 -> u64)\n\nKept satisfies Mk:\n    $body\n"
    def made(body: String) = makes(s"Self.fn make(n: u64, f: u64 -> u64) = $body")
    val zero = "Kept.Kept(n, (i) -> i)"
    accepted(
      boxed("Boxed.Boxed(self.cells.set(i, v))", tabulate = "Boxed.Boxed(Updating.tabulate(n, (i) -> f(i)))"),
      made(s"if n > 0: Kept.Kept(f(n - 1), (i) -> i) else: $zero"),
      "fn small(i: u64 is indexBelow(5)) -> u64 = i\nfn f() -> Own = Updating.tabulate(5, small)",
      "fn f(g: Grid of u64) -> Grid of u64 = Grid.tabulate(g.width, g.height, (x, y) -> g.at(x, y))"
        .replace("-> Grid of u64 =", "-> Grid of u64 with Overflow =")
    )
    refused(
      boxed(tabulate = "Boxed.Boxed(Updating.tabulate(n, (i) -> f(i + 1)))", more = built) -> List(E107 -> "i + 1"),
      boxed(tabulate = "Boxed.Boxed(Updating.tabulate(n.wrappingAdd(1), f))", more = built) -> List(E107 -> "f"),
      made(s"if f(n) > 3: $zero else: $zero") -> List(E107 -> "n"),
      made("Kept.Kept(n, f)") -> List(E107 -> "f", E080 -> "f"),
      makes("Kept as make") -> List(E107 -> "Kept as make"),
      "fn six(i: u64 is indexBelow(5)) -> u64 = i\nfn f() -> Own = Updating.tabulate(6, six)" -> List(E107 -> "six")
    )

  test("the prelude's ofSize states the size of a result and requires that of a parameter, on every type"):
    val read = "fn last(w: is RandomAccess of (u64, u64) + ofSize(3)) -> u64 = w.at(2)\n"
    def of(n: Int) = read +
      s"fn made() -> is Own + ofSize(3) = Updating.tabulate($n, (i) -> i)\nfn f() -> u64 = last(made())"
    accepted(of(3))
    refused(of(4) -> List(E107 -> "Updating.tabulate(4, (i) -> i)"))

  test("a side of a program's grid is what its body gives, not a field of that name"):
    val own = framed("self")
    accepted(s"${own}fn f(r: Raster of u64) -> Framed =\n" +
      "    if 8 < r.width: Framed.Framed(r, 9, 1).set(8, 8, 1) else: Framed.Framed(r, 9, 9)")
    refused(
      s"${own}fn f(r: Raster of u64) -> Framed = Framed.Framed(r, 9, 9).set(8, 8, 1)" -> List(E107 -> "8"),
      s"${own}fn f(q: Framed) -> Framed = if 3 < q.width && 3 < q.tall: q.set(3, 3, 1) else: q" -> List(E107 -> "3")
    )

  test("Rule E3.6.e.9: what a `fold` passes on keeps the size it starts with, where every step keeps it"):
    accepted(
      "fn f(a: Own) -> Own = FoldingSequence.indices(a.size()).fold(a, (b, i) -> b.set(i, 1))",
      "fn f(a: Own) -> Own = FoldingSequence.indices(a.size()).fold(a, (b, i) -> if i < 3: b.set(i, 1) else: b)",
      "fn f(a: Own) -> Own = if 0 < a.size(): FoldingSequence.indices(9).foldRight(a, (i, b) -> b.set(0, i)) else: a",
      "fn f() -> Own = FoldingSequence.indices(9).fold(zeros(4), (b, i) -> b.set(3, i)).set(2, 1)",
      "fn f(a: Own) -> Own =\n" +
        "    FoldingSequence.indices(a.size()).fold(a, (b, i) -> FoldingSequence.indices(b.size()).fold(b, (c, j) -> if j > i: c.set(j, 1) else: c))",
      "fn f(g: Raster of u64) -> Raster of u64 = FoldingSequence.indices(g.width).fold(g, (h, x) ->\n" +
        "    if 0 < h.height: h.set(x, 0, 1) else: h)"
    )
    refused(
      "fn f(a: Own) -> Own = FoldingSequence.indices(a.size()).fold(a, (b, i) -> if i < 3: zeros(3) else: b.set(i, 1))" ->
        List(E107 -> "i"),
      "fn f(a: Own) -> Own = FoldingSequence.indices(9).fold(a, (b, i) -> b.set(i, 1))" ->
        List(E107 -> "i"),
      "fn f(a: Own, z: Own) -> Own = FoldingSequence.indices(a.size()).fold(z, (b, i) -> b.set(i, 1))" ->
        List(E107 -> "i")
    )

  test("Rule E3.6.e.9: a step of a `fold` may build its value anew, with the size the `fold` starts from"):
    def f(start: String, step: String) =
      s"fn f(n: u64) -> Own = if n > 2: FoldingSequence.indices(9).fold(zeros($start), (b, i) -> $step) else: zeros(n)"
    accepted(f("n", "zeros(n).set(2, b.at(2))"), f("n", "if i < 3: b.set(2, 1) else: zeros(n).set(2, b.at(2))"))
    refused(
      f("n - 1", "zeros(n).set(0, b.at(2))") -> List(E080 -> "(b, i) -> zeros(n).set(0, b.at(2))"),
      f("n", "zeros(n - 1).set(0, b.at(2))") -> List(E080 -> "(b, i) -> zeros(n - 1).set(0, b.at(2))")
    )

  private val two = """data Two:
                       |    Two(a: Own, b: Own, n: u64)
                       |
                       |data Deep:
                       |    Deep(t: Two, k: u64)
                       |
                       |fn both(n: u64) -> cap of Two =
                       |    prop long: Self.a.size() == n && Self.b.size() == n
                       |
                       |fn put(n: u64, t: Two is both(n), i: u64 is indexBelow(n)) -> Two is both(n) = match t:
                       |    Two.Two(a, b, k) => Two.Two(a.set(i, 1), b.set(i, 2), k)
                       |
                       |fn made(n: u64) -> Two = Two.Two(zeros(n), zeros(n), 0)
                       |
                       |""".stripMargin

  test("Rule E3.6.e.9: a data value that a `fold` passes on keeps the sizes of its fields, where every step keeps all"):
    def f(fold: String) = s"${two}fn f(n: u64, t: Two is both(n), u: Two) -> Two is both(n) = $fold"
    accepted(
      f(
        "FoldingSequence.indices(n).fold(t, (s, i) -> match s:\n    Two.Two(a, b, k) => Two.Two(a.set(i, 1), b.set(i, k), k)\n    )"
      ),
      f("FoldingSequence.indices(n).fold(t, (s, i) -> Two.Two(s.a.set(i, 1), s.b, i))"),
      f("FoldingSequence.indices(n).fold(t, (s, i) -> if i < 3: s else: put(n, s, i))"),
      f("FoldingSequence.indices(3).fold(t, (s, _j) -> FoldingSequence.indices(n).fold(s, (r, i) -> put(n, r, i)))"),
      f(
        "\n    let d = FoldingSequence.indices(n).fold(Deep.Deep(t, 0), (d, i) -> Deep.Deep(put(n, d.t, i), d.k))\n    d.t"
      )
    )
    def bad(step: String, init: String = "t") =
      val fold = s"FoldingSequence.indices(n).fold($init, $step)"
      f(fold) -> List(E107 -> fold)
    refused(
      bad("(s, i) -> Two.Two(s.a, s.b, i)", "u"),
      bad("(s, i) -> Two.Two(made(3).a, s.b, i)"),
      bad("(s, i) -> if i < 3: s else: made(i)"),
      bad("(s, j) -> FoldingSequence.indices(n).fold(s, (r, i) -> Two.Two(made(j).a, r.b, i))"),
      bad("(s, i) -> match u:\n    Two.Two(a, _b, _k) => Two.Two(a, s.b, i)\n    "),
      s"${two}fn f(t: Two) -> Two = FoldingSequence.indices(t.a.size()).fold(t, (s, i) -> Two.Two(s.b, s.a.set(i, 1), 0))" ->
        List(E107 -> "i")
    )

  test("Rule E3.6.e: `Grid.set` needs both coordinates proved, by a test or what built the grid"):
    accepted(
      "fn f(g: is Grid of u64, x: u64, y: u64) -> is Grid of u64 = if x < g.width && y < g.height: g.set(x, y, 1) else: g",
      "fn f(g: Raster of u64, x: u64, y: u64) -> Raster of u64 with OutOfBounds = g.set(x, y, g.at(x, y))"
    )
    refused(
      "fn f(g: Raster of u64, x: u64, y: u64) -> Raster of u64 = if x < g.height && y < g.width: g.set(x, y, 1) else: g" ->
        List(E107 -> "x", E107 -> "y")
    )

  test("a program's capability may refine its methods' parameters, by constants and by earlier parameters"):
    def slots(put: String) =
      s"Pair satisfies Slots:\n    fn put(first: u64, second: u64) = Pair.Pair($put)\n\n"
    accepted(
      s"${slots("first * 100 - second")}fn f(p: Pair, k: u64) -> Pair = if k < 5: p.put(5, k) else: p",
      "fn f(p: is Slots, k: u64) -> is Slots = if k < 5: p.put(5, k) else: p"
    )
    refused(
      s"${slots("first")}fn f(p: Pair, k: u64) -> Pair = p.put(k, 0)" -> List(E107 -> "k", E107 -> "0"),
      slots("first * 4611686018427387904") -> List(E080 -> "first * 4611686018427387904")
    )

  test("a refinement that names another value, a premise in the body, is not proved by what the receiver read"):
    val poking = "cap Poking:\n    fn poke(a: Array of u64, i: u64 is within(a)) -> Array of u64\n\n"
    val body = "Pair satisfies Poking:\n    fn poke(a: Array of u64, i: u64) = a.set(i, 1)\n\n"
    val call = "fn f(x: is Poking + Own, a: Array of u64, i: u64) -> Array of u64 with OutOfBounds =\n"
    accepted(s"$poking$body${call}    if i < a.size(): x.poke(a, i) else: a")
    refused(s"$poking$body$call    let _v = x.at(i)\n    if x.size() == a.size(): x.poke(a, i) else: a" ->
      List(E107 -> "i"))

  test("a refinement is proved only at a call, and only on a method's parameter and result"):
    refused(
      "fn f(a: Own) -> (u64, u64) -> Own = a.set" -> List(E107 -> "a.set"),
      "cap Low:\n    Self.fn low(n: u64 is below(3)) -> Self" -> List(E107 -> "u64 is below(3))")
    )

  private val promise = "cap Mk:\n    fn mk(n: u64) -> u64 is over(n)\n\n"

  /** `Pair` with this body of `mk`, whose parameter has a name of its own. */
  private def made(body: String, cap: String = promise) =
    s"fn over(k: u64) -> cap of u64 =\n    prop above: k < Self\n\n$cap" +
      s"Pair satisfies Mk:\n    fn mk(m: u64) -> u64 = $body\n\n"

  test("a refined result of a method is proved in each body, and stated at each call"):
    val sure = "if m > 99: m.wrappingAdd(1) else: m + 1"
    val whole = "if m < 99: m + 1 else: unreachable(\"no more\")"
    accepted(
      s"${made(whole)}fn f(p: Pair, n: u64) -> u64 = p.mk(n) - n",
      s"${made(whole)}fn f(p: is Mk, n: u64) -> u64 = p.mk(n) - n",
      s"${made(whole)}fn f(p: is Mk, n: u64) -> u64 =\n    let u = Mk.mk(p, n)\n    9 / u",
      made("", s"${promise.stripTrailing} = $whole\n\n".replace("(m", "(n").replace(" m", " n"))
        .replace("Mk:\n    fn mk(m: u64) -> u64 = ", "Mk")
    )
    refused(
      made(sure) -> List(E107 -> "m.wrappingAdd(1)"),
      made("m") -> List(E107 -> "m"),
      made(whole, s"${promise.stripTrailing} = n\n\n") -> List(E107 -> "n")
    )

  test("a member that restates another's adds no refinement, which a call through the parent would not meet"):
    val up = "cap Up:\n    fn mk(n: u64) -> u64\n\ncap Mk extends Up:\n    "
    val body = "Pair satisfies Mk:\n    fn mk(n: u64) -> u64 = 1"
    accepted(s"${up}fn mk(n: u64) -> u64\n\n$body")
    refused(
      s"${up}fn mk(n: u64 is below(3)) -> u64\n\n$body" -> List(E107 -> "fn mk(n: u64 is below(3)) -> u64"),
      s"${up}fn mk(n: u64) -> u64 is below(3)\n\n$body" -> List(E107 -> "fn mk(n: u64) -> u64 is below(3)")
    )
