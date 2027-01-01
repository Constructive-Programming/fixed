package fixed.typer

import fixed.compileCode
import fixed.diagnostics.DiagCode
import fixed.diagnostics.DiagCode.*

/** Refinements of a value known by a bound, by its size or its sides (`spec/effects.md` Rule E3.6.e.15). */
class BoundRefinementSuite extends munit.FunSuite:
  private val prelude =
    """type Line = RandomAccess of (f64, u64)
                          |type Image = Grid of f64
                          |
                          |fn upto(n: u64) -> List of u64 =
                          |    List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i + 1)))
                          |
                          |fn sameSizeAs(a: Line) -> cap of Line =
                          |    prop long: Self.size() == a.size()
                          |
                          |fn square() -> cap of Image =
                          |    prop sides: Self.width == Self.height
                          |
                          |fn dot(a: Line, b: is Line + sameSizeAs(a)) -> f64 with Rounding =
                          |    upto(a.size()).fold(0.0, (s, i) -> s + a.at(i) * b.at(i))
                          |
                          |fn diagonal(img: is Image + square()) -> f64 with Rounding = upto(img.width).fold(0.0, (s, i) -> s + img.at(i, i))
                          |""".stripMargin

  /** `Odd`, a grid with fields named as the sides, of which only the first is one, where `tabulate` gives this value. */
  private def odd(built: String = "Odd.Odd(w, 0, h)") = s"""data Odd:
                      |    Odd(width: u64, height: u64, tall: u64)
                      |
                      |Odd satisfies Grid of f64:
                      |    Self.fn tabulate(w: u64, h: u64, _f: (u64, u64) -> f64) = $built
                      |    fn width = self.width
                      |    fn height = self.tall
                      |    fn at(_x: u64, _y: u64) = 0.0
                      |    fn set(_x: u64, _y: u64, _v: f64) = self
                      |    fn pixels = ones(1)
                      |
                      |fn ones(n: u64) -> Array of f64 = Updating.tabulate(n, (_i) -> 1.0)
                      |
                      |""".stripMargin

  /** The errors of `code` after the declarations above: each code with the text it is reported at. */
  private def errors(code: String): List[(DiagCode, String)] =
    val text = s"$prelude\n$code\nfn main() -> () = ()\n"
    compileCode(text).diagnostics.filter(_.isError).map(d => (d.code, text.substring(d.span.start, d.span.end)))

  private def accepted(codes: String*): Unit = codes.foreach(c => assertEquals(errors(c), Nil, c))

  private def refused(cases: (String, List[(DiagCode, String)])*): Unit =
    cases.foreach((c, es) => assertEquals(errors(c), es, c))

  test("the size of a value known by a bound is proved at a call"):
    val lines = "    let a = Updating.tabulate(n, (i) -> i.toF64())\n    let b = Updating.tabulate"
    accepted(
      s"fn g(n: u64) -> f64 with Rounding =\n$lines(n, (_i) -> 1.0)\n    dot(a, b)",
      "fn g(a: Line, b: Line) -> f64 with Rounding = if a.size() == b.size(): dot(a, b) else: 0.0",
      "fn g(a: Array of f64, b: Array of f64) -> f64 with Rounding = if a.size() == b.size(): dot(a, b) else: 0.0",
      "fn g(a: Line, b: is Line + sameSizeAs(a)) -> f64 with Rounding = dot(a, b) + dot(b, a)",
      "fn g(a: Line) -> f64 with Rounding = dot(a, a)"
    )
    refused(
      s"fn g(n: u64) -> f64 with Rounding =\n$lines(9, (_i) -> 1.0)\n    dot(a, b)" -> List(E107 -> "b"),
      "fn g(a: Line, b: Line) -> f64 with Rounding = dot(a, b)" -> List(E107 -> "b"),
      "fn g(a: Line, b: Line) -> f64 with Rounding = if a.size() <= b.size(): dot(a, b) else: 0.0" -> List(E107 -> "b")
    )

  test("a refinement of a data value reads the sizes and the sides of its fields that are known by a bound"):
    val types =
      """data Wave:
                  |    Wave(re: Image, im: Image)
                  |
                  |fn squares(n: u64) -> cap of Wave =
                  |    prop real: Self.re.width == n && Self.re.height == n
                  |    prop imaginary: Self.im.width == n && Self.im.height == n
                  |
                  |fn ones(w: u64, h: u64) -> Image with Overflow = Grid.tabulate(w, h, (_x, _y) -> 1.0)
                  |
                  |fn even(n: u64) -> Wave is squares(n) with Overflow = Wave.Wave(ones(n, n), ones(n, n))
                  |
                  |fn sum(n: u64, w: Wave is squares(n)) -> f64 with Rounding =
                  |    upto(n).fold(0.0, (rows, y) -> upto(n).fold(rows, (s, x) -> s + w.re.at(x, y) * w.im.at(y, x)))
                  |
                  |data Two:
                  |    Two(a: Line, b: Line)
                  |
                  |fn alike() -> cap of Two =
                  |    prop long: Self.a.size() == Self.b.size()
                  |
                  |fn both(t: Two is alike()) -> f64 with Rounding = dot(t.a, t.b)
                  |
                  |fn made(a: Line, b: Line) -> f64 with Rounding = if a.size() == b.size(): both(Two.Two(a, b)) else: 0.0
                  |""".stripMargin
    accepted(
      types,
      s"$types\nfn g(n: u64) -> f64 with Arithmetic =\n    let w = even(n)\n    sum(n, w) + sum(n, even(n))",
      s"$types\nfn g(n: u64) -> f64 with Arithmetic = sum(n, Wave.Wave(ones(n, n), ones(n, n)))"
    )
    refused(
      types.replace("ones(n, n))", "ones(n, 3))") -> List(E107 -> "Wave.Wave(ones(n, n), ones(n, 3))"),
      s"$types\nfn g(n: u64, w: Wave) -> f64 with Rounding = sum(n, w)" -> List(E107 -> "w"),
      s"$types\nfn g(n: u64, m: u64, w: Wave is squares(m)) -> f64 with Rounding = sum(n, w)" -> List(E107 -> "w"),
      s"$types\nfn g(a: Line, b: Line) -> f64 with Rounding = both(Two.Two(a, b))" -> List(E107 -> "Two.Two(a, b)")
    )

  test("the sides of a grid known by a bound are proved at a call, and are those its `tabulate` was given"):
    def made(w: String, h: String) = s"Grid.tabulate($w, $h, (_x, _y) -> 1.0)"
    accepted(
      s"fn g(n: u64) -> f64 with Arithmetic = diagonal(${made("n", "n")})",
      s"fn g(n: u64) -> f64 with Arithmetic =\n    let img = ${made("n", "n")}\n    diagonal(img)",
      "fn g(img: Image) -> f64 with Rounding = if img.width == img.height: diagonal(img) else: 0.0",
      s"fn made(n: u64) -> is Image + square() with Overflow = ${made("n", "n")}\n" +
        "fn g(n: u64) -> f64 with Arithmetic =\n    let img = made(n)\n    diagonal(img)"
    )
    refused(
      s"fn g(n: u64) -> f64 with Arithmetic = diagonal(${made("n", "3")})" -> List(E107 -> made("n", "3")),
      "fn g(img: Image) -> f64 with Rounding = diagonal(img)" -> List(E107 -> "img"),
      s"fn g(n: u64) -> is Image + square() with Overflow = ${made("n", "3")}" -> List(E107 -> made("n", "3"))
    )

  test("a field with the name of a side is not the side"):
    val made = s"${odd()}fn made(n: u64) -> Odd is square() = Odd.Odd(n, 0, n)"
    accepted(s"${odd()}fn g(o: Odd) -> f64 with Rounding = if o.width == o.tall: diagonal(o) else: 0.0", made)
    refused(
      s"${odd()}fn g(o: Odd) -> f64 with Rounding = if o.width == o.height: diagonal(o) else: 0.0" -> List(E107 -> "o"),
      made.replace("(n, 0, n)", "(n, n, 0)") -> List(E107 -> "Odd.Odd(n, n, 0)")
    )

  test("the `tabulate` of a grid type gives the sides it takes, or is an error"):
    val swapped = odd("Odd.Odd(h, 0, w)")
    assertEquals(errors(swapped), List(E107 -> "Odd.Odd(h, 0, w)"))
    val opaque = odd("Odd.Odd(w, 0, size(h))") +
      "fn size(h: u64) -> u64 = upto(h).fold(0, (n, _i) -> n.wrappingAdd(1))\n"
    val tested = "\n        let tall = size(h)\n        if tall == h: Odd.Odd(w, 0, tall) else: Odd.Odd(w, 0, h)"
    assertEquals(errors(opaque).map(_._1), List(E107))
    accepted(opaque.replace(" Odd.Odd(w, 0, size(h))", tested))

  test("what a call states of the size of its result is known where the call is an argument or is read"):
    val third = "fn over(n: u64) -> cap of Line =\n    prop some: Self.size() > n\n\n" +
      "fn long(n: u64) -> cap of Line =\n    prop same: Self.size() == n\n\n" +
      "fn third(a: is Line + over(2)) -> f64 = a.at(2)\n\n" +
      "fn count(n: u64) -> u64 = upto(n).fold(0, (k, _i) -> k.wrappingAdd(1))\n\n" +
      "fn made(n: u64) -> is Line + long(n) =\n    let a = ones(count(n))\n" +
      "    if a.size() == n: a else: ones(n)\n\n" +
      "fn ones(n: u64) -> Array of f64 = Updating.tabulate(n, (_i) -> 1.0)\n"
    accepted(
      s"${third}fn g(n: u64) -> f64 = if n > 2: third(made(n)) else: 0.0",
      s"${third}fn g(n: u64) -> f64 = if n > 2: made(n).at(2) else: 0.0"
    )
    refused(
      s"${third}fn g(n: u64) -> f64 = if n > 1: third(made(n)) else: 0.0" -> List(E107 -> "made(n)"),
      s"${third}fn g(n: u64) -> f64 = if n > 1: made(n).at(2) else: 0.0" -> List(E080 -> "made(n).at(2)")
    )

  test("an argument of a refinement may be arithmetic on whole numbers (Rule 6.3.3)"):
    val below = "fn below(n: u64) -> cap of u64 =\n    prop under: Self < n\n\n" +
      "fn long(n: u64) -> cap of Line =\n    prop same: Self.size() == n\n\n" +
      "fn ones(n: u64) -> Array of f64 = Updating.tabulate(n, (_i) -> 1.0)\n\nlet wide: u64 = 4\n\n"
    val halved = "fn halved(n: u64, a: is Image + ofSides(n, n)) -> is Image + ofSides(n / 2, n / 2) with Overflow =\n"
    val last = s"${below}fn last(n: u64, _i: u64 is below(n - 1)) -> u64 = n\n\n"
    val odd = s"${below}fn odd(n: u64, a: is Line + long(n * 2 + 1), i: u64 is below(n)) -> f64 = a.at(2 * i)\n\n"
    accepted(
      s"$halved    Grid.tabulate(n / 2, n / 2, (x, y) -> a.at(2 * x + 1, 2 * y))",
      s"${last}fn g(n: u64) -> u64 = if n > 5: last(n, 4) else: 0",
      s"${odd}fn g() -> f64 = odd(3, ones(7), 2)",
      s"${below}fn f(a: is Line + long(2 * wide)) -> f64 = a.at(7)\n\nfn g() -> f64 = f(ones(8))",
      s"${below}fn f(a: Line, n: u64 is below(-(-4))) -> f64 = if a.size() > 3: a.at(n) else: 0.0",
      s"${below}fn f(n: u64, a: is Line + long(n + 1) else OutOfBounds) -> f64 with Overflow = a.at(n)\n\n" +
        "fn g(a: Line) -> f64 with Overflow + OutOfBounds = f(3, a)"
    )
    refused(
      s"$halved    Grid.tabulate(n / 2, n, (x, y) -> a.at(x, y))" ->
        List(E107 -> "Grid.tabulate(n / 2, n, (x, y) -> a.at(x, y))"),
      s"${last}fn g(n: u64) -> u64 = if n > 4: last(n, 4) else: 0" -> List(E107 -> "4"),
      s"${odd}fn g() -> f64 = odd(3, ones(6), 2)" -> List(E107 -> "ones(6)"),
      s"${below}fn f(n: u64, _i: u64 is below(n / 0)) -> u64 = n" -> List(T025 -> "n / 0"),
      s"${below}fn f(_i: u64 is below(1 % 0)) -> u64 = 1" -> List(T025 -> "1 % 0"),
      s"${below}fn f(n: u64, m: u64, _i: u64 is below(n / m)) -> u64 = n" -> List(T005 -> "m"),
      s"${below}fn f(x: f64, _i: u64 is below(x * 2)) -> f64 = x" -> List(T005 -> "x"),
      s"${below}fn f(a: Line, _i: u64 is below(a.size() - 1)) -> Line = a" -> List(T005 -> "a.size()"),
      s"${below}fn f(n: u64, _a: is Line + long(n + 1) else OutOfBounds) -> u64 = n\n\n" +
        "fn g(a: Line) -> u64 with OutOfBounds = f(3, a)" -> List(E115 -> "n + 1")
    )

  test("a static member may refine its result `Self`, which each body proves and each call knows"):
    val mk = "fn long(n: u64) -> cap of Line =\n    prop same: Self.size() == n\n\n" +
      "cap Mk extends RandomAccess of (f64, u64):\n    Self.fn make(n: u64) -> Self is long(n)\n\n" +
      "data Own:\n    Own(cells: Array of f64)\n\nOwn satisfies Mk:\n    fn get(i: u64) = self.cells.get(i)\n" +
      "    fn size = self.cells.size()\n    Self.fn make(n: u64) = Own.Own(Updating.tabulate(n, (_i) -> 1.0))\n"
    accepted(
      mk,
      s"${mk}fn g(n: u64) -> f64 =\n    let o = Own.make(n)\n    if n > 2: o.at(2) else: 0.0",
      s"${mk}fn g(n: u64) -> f64 = if n > 2: Own.make(n).at(2) else: 0.0"
    )
    refused(
      mk.replace("tabulate(n,", "tabulate(3,") -> List(E107 -> "Own.Own(Updating.tabulate(3, (_i) -> 1.0))"),
      mk.replace("Self.fn make(n: u64) = Own.Own(Updating.tabulate(n, (_i) -> 1.0))", "Own as make")
        .replace("make(n: u64) -> Self", "make(n: Array of f64) -> Self").replace("is long(n)", "is long(4)") ->
        List(E107 -> "Own as make")
    )
