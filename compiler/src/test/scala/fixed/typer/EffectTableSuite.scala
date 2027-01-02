package fixed.typer

import fixed.core.render
import fixed.diagnostics.DiagCode

/** The effect summary table (`spec/effects.md` Rule E3.6.e.4): a call whose callee's entries the caller proves does
  * not perform the callee's arithmetic effect; every other call does, and so does a call of a `fn` whose table has a
  * site without an entry.
  */
class EffectTableSuite extends munit.FunSuite, TyperTestSupport:

  private def diags(code: String): List[(DiagCode, String)] = typedUnit(code).diags.map(d => (d.code, d.message))

  private def undeclared(effect: String, fn: String) = (DiagCode.E080, s"effect $effect is not declared by $fn")

  private val triple = "fn triple(n: u64) -> u64 with Overflow = n * 3\n"

  test("a range goal over the parameters, proved at the call, removes the effect from the call's row"):
    val callers = "fn fifteen() -> u64 = triple(5)\nfn small(n: u64) -> u64 = if n < 1000: triple(n) else: 0\n"
    assertEquals(diags(triple + callers), Nil)
    assertEquals(diags(callers + triple), Nil, "the callee declared after its callers")
    val edge = "fn edge(n: u64) -> u64 = if n <= 6148914691236517206: triple(n) else: 0\n"
    assertEquals(diags(triple + edge), List(undeclared("Overflow", "edge")), "one value past the bound")
    assertEquals(diags(triple + "fn any(n: u64) -> u64 = triple(n)\n"), List(undeclared("Overflow", "any")))

  test("the divisor's goal is an entry of DivideByZero, the operands' of Overflow"):
    val per = "fn per(a: i64, b: i64) -> i64 with Arithmetic = a / b\n"
    assertEquals(diags(per + "fn half(a: i64) -> i64 = per(a, 2)\n"), Nil)
    assertEquals(diags(per + "fn none(a: i64) -> i64 = per(a, 0)\n"), List(undeclared("DivideByZero", "none")))
    assertEquals(diags(per + "fn neg(a: i64) -> i64 = per(a, -1)\n"), List(undeclared("Overflow", "neg")))
    val quot = "fn quot(a: u64, b: u64) -> u64 with DivideByZero = a / b\n"
    val linked = "fn q(a: u64, b: u64) -> u64 = if b > a: quot(a, b - a) else: 0\n"
    assertEquals(diags(quot + linked), Nil, "an argument the entry does not name, linked to one it does")

  test("an operation performed by name has the negation of its conditions as entry: the guard idiom"):
    val guarded = "fn triple(n: u64) -> u64 with Overflow = if n > u64.max / 3: Overflow.overflow() else: n * 3\n"
    assertEquals(diags(guarded + "fn fifteen() -> u64 = triple(5)\n"), Nil)
    assertEquals(diags(guarded + "fn big() -> u64 = triple(u64.max)\n"), List(undeclared("Overflow", "big")))
    val always = "fn fail(n: u64) -> u64 with Overflow = Overflow.overflow()\nfn f() -> u64 = fail(1)\n"
    assertEquals(diags(always), List(undeclared("Overflow", "f")), "no condition: never removable")
    val behind = "fn g(n: u64) -> u64 with Overflow = if n > 9: fail(n) else: n\nfn h() -> u64 = g(9)\n"
    assertEquals(diags(always.linesIterator.next() + "\n" + behind), Nil, "a call that the conditions do not reach")

  test("a callee's table composes into its caller's, its parameters equal to the arguments"):
    val thrice = "fn thrice(n: u64) -> u64 with Overflow = triple(n + 1)\n"
    assertEquals(diags(triple + thrice + "fn user() -> u64 = thrice(4)\n"), Nil)
    assertEquals(diags(thrice + "fn user() -> u64 = thrice(4)\n" + triple), Nil, "in the worst order")
    val far = "fn user() -> u64 = thrice(6148914691236517205)\n"
    assertEquals(diags(triple + thrice + far), List(undeclared("Overflow", "user")))
    val mid = "fn mid(n: u64) -> u64 with Overflow = if n < 10: triple(n) else: triple(n)\n"
    val narrow = "fn u(n: u64) -> u64 = if n < 10: mid(n) else: 0\n"
    assertEquals(
      diags(triple + mid + narrow),
      Nil,
      "an entry keeps the conditions of its site: the else is not reached"
    )
    val wide = "fn w(n: u64) -> u64 = if n < 10000000000000000000: mid(n) else: 0\n"
    assertEquals(diags(triple + mid + wide), List(undeclared("Overflow", "w")))

  test("never removable: recursion, mutual recursion, a closure parameter, a lambda, a generic body"):
    val rec = "fn r(n: u64) -> u64 with Overflow = if n == 0: 0 else: r(n - 1) * 1\nfn u() -> u64 = r(0)\n"
    assertEquals(diags(rec), List(undeclared("Overflow", "u")))
    val captured = "fn g(n: u8) -> u8 = 0\nfn a(x: u8) -> u8 =\n    fn g(n: u8) -> u8 = n\n" +
      "    fn f(n: u8) -> u8 = g(n)\n    f(x) + 255\n"
    assertEquals(diags(captured), List(undeclared("Overflow", "a")), "the nested g, not the top-level one")
    val shadowed = "fn sh(n: u8) -> u8 with Overflow =\n    let m = n + 100\n    let m = m + 100\n    m\n"
    assertEquals(diags(shadowed + "fn u(x: u8) -> u8 = if x <= 55: sh(x) + 0 else: 0\n"), Nil)
    assertEquals(
      diags(shadowed + "fn u(x: u8) -> u8 = if x <= 55: sh(x) + 1 else: 0\n"),
      List(undeclared("Overflow", "u"))
    )
    val mutual = "fn a(n: u64) -> u64 with Overflow = if n == 0: 0 else: b(n - 1)\n" +
      "fn b(n: u64) -> u64 with Overflow = if n == 0: 0 else: a(n - 1) + 1\nfn u() -> u64 = a(0)\n"
    assertEquals(diags(mutual), List(undeclared("Overflow", "u")))
    val closure = "fn ap(f: (u64) -> u64 with Overflow, x: u64) -> u64 with Overflow = f(x)\n" +
      "fn u() -> u64 = ap((y) -> y, 1)\n"
    assertEquals(diags(closure), List(undeclared("Overflow", "u")))
    val lambda = "fn m(n: u64) -> u64 with Overflow =\n    let h = (x: u64) -> x * 2\n    h(n)\nfn u() -> u64 = m(1)\n"
    assertEquals(diags(lambda), List(undeclared("Overflow", "u")))
    val generic = "fn g(x: T is Numeric) -> T with Overflow + Rounding = x + x\nfn byte(x: u8) -> u8 = x\n" +
      "fn u() -> u8 = g(byte(1))\n"
    assertEquals(diags(generic), List(undeclared("Rounding", "u"), undeclared("Overflow", "u")))
    val settled =
      "fn h(x: T is Numeric, n: u64) -> T with Arithmetic =\n    let y = 1 + 1\n    if n * 2 > 3: x else: y\n" +
        "fn byte(x: u8) -> u8 = x\nfn u() -> u8 = h(byte(1), 1)\n"
    assertEquals(diags(settled).last, undeclared("Overflow", "u"), "a literal found generic after the table")
    assertEquals(diags(settled.replace("fn u() -> u8 =", "fn u() -> u8 with Arithmetic =")), Nil, "and no W081 then")
    val app = "fn app(f: () -> u64 with E) -> u64 with E = f()\n"
    val k = "fn k(n: u64) -> u64 with Overflow =\n    let a = n + 1\n    app(() -> a * 2)\n"
    val big = "fn u() -> u64 = k(9223372036854775808)\n"
    assertEquals(diags(app + k + big), List(undeclared("Overflow", "u")), "a callback's effect at a call has no entry")
    val passed =
      "fn p(n: u64) -> u64 with Overflow = FoldingSequence.indices(n).map((x) -> x * 2).fold(0, (a, x) -> a)\n" +
        "fn u() -> u64 = p(3)\n"
    assertEquals(diags(passed), List(undeclared("Overflow", "u")), "an operation in a lambda passed on")

  test("a call inside a caller's lambda, a nested fn and an i64.min guard are removed where proved"):
    val inLambda =
      "fn w(n: u64) -> u64 = FoldingSequence.indices(n).map((x) -> if x < 10: triple(x) else: 0).fold(0, (a, x) -> a)\n"
    assertEquals(diags(triple + inLambda), Nil)
    val nested = "fn o() -> u64 =\n    fn t(m: u64) -> u64 with Overflow = m * 3\n    t(5)\n"
    val unused = (DiagCode.W081, "unused declared effect Overflow, removed from its row")
    assertEquals(diags(nested), List(unused), "its only call proves it in the body (Rule E3.6.e.14)")
    val neg = "fn neg(n: i64) -> i64 with Overflow = if n == i64.min: Overflow.overflow() else: -n\n"
    assertEquals(diags(neg + "fn u() -> i64 = neg(5)\n"), Nil)
    assertEquals(diags(neg + "fn u() -> i64 = neg(i64.min)\n"), List(undeclared("Overflow", "u")))
    val field = "data Box:\n    Box(max: u64)\nfn g(n: u64, u8: Box) -> u64 = if n < u8.max: triple(n) else: 0\n"
    assertEquals(diags(triple + field), List(undeclared("Overflow", "g")), "a value named like a type is the value")

  test("a bool parameter is no premise at a call: its argument is not equated"):
    val f = "fn f(b: bool, n: u64) -> u64 with Overflow = if b: n * 3 else: 0\n"
    assertEquals(diags(f + "fn u() -> u64 = f(false, 18446744073709551615)\n"), List(undeclared("Overflow", "u")))
    assertEquals(diags(f + "fn v(b: bool) -> u64 = f(b, 5)\n"), Nil)

  private val shadow = "fn shadow(n: u8) -> u8 with Overflow =\n    let m = n + 100\n    m + 100\n"

  test("a let binding equals its initialiser in the entries after it; a call's result is its callee's term"):
    assertEquals(diags(shadow + "fn d(x: u8) -> u8 = if x <= 55: shadow(x) else: 0\n"), Nil)
    assertEquals(
      diags(shadow + "fn d(x: u8) -> u8 = if x <= 56: shadow(x) else: 0\n"),
      List(undeclared("Overflow", "d"))
    )
    assertEquals(diags(shadow + "fn p(x: u8) -> u8 = if x <= 54: shadow(x) + 1 else: 0\n"), Nil)
    assertEquals(
      diags(shadow + "fn p(x: u8) -> u8 = if x <= 55: shadow(x) + 1 else: 0\n"),
      List(undeclared("Overflow", "p"))
    )
    val twice = "fn twice(x: u8) -> u8 = if x <= 5: shadow(shadow(x) - 150) else: 0\n"
    assertEquals(diags(shadow + twice), Nil, "a result as an argument")
    assertEquals(diags(twice + shadow), Nil, "in the worst order")
    val guarded = "fn c(x: u8) -> u8 = if x > 200 && shadow(x) > 0: 0 else: x + 100\n"
    val both = List.fill(2)(undeclared("Overflow", "c"))
    assertEquals(diags(shadow + guarded), both, "a call that may not run gives no result")

  test("Rule E3.6.e.5: a read the body does not prove is an entry, passed on by a call that does not prove it"):
    val code = "type Image = RandomAccess of (u64, u64) + Updating of (u64, u64)\n" +
      "fn cell(a: Image, n: u64, x: u64, y: u64) -> u64 with Overflow + OutOfBounds = a.at(y * n + x)\n" +
      "fn ramp(n: u64) -> Image with Overflow = Updating.tabulate(n * n, (i) -> i)\n" +
      "fn first(a: Image) -> u64 with Overflow + OutOfBounds = if a.size() > 0: cell(a, 1, 0, 0) else: 0\n" +
      "fn corner(n: u64) -> u64 with Overflow + OutOfBounds = if n > 0: cell(ramp(n), n, n - 1, n - 1) else: 0\n" +
      "fn past(n: u64) -> u64 with Overflow + OutOfBounds = if n > 0: cell(ramp(n), n, n, n - 1) else: 0\n" +
      "fn on(b: Image, i: u64) -> u64 with Overflow + OutOfBounds = cell(b, 1, i, 0)\n" +
      "rec fn loop(a: Image, i: u64) -> u64 with Overflow + OutOfBounds + Diverge = a.at(i) + loop(a, i + 1)\n" +
      "fn main() -> () = ()\n"
    val unit =
      fixed.driver.Compiler.compile(fixed.driver.CompilationUnit(fixed.source.SourceFile.fromString("t.fixed", code)))
    assertEquals(unit.diagnostics.filter(_.isError), Nil)
    val s = unit.typing.get
    val tables = s.tables.collect { case (f, t) if s.symbols(f).span.file.isEmpty => s.symbols(f).name -> t }
    val reads = tables.view.mapValues(_.reads.size).toMap.filter(_._2 > 0)
    val left = Map("cell" -> 3, "ramp" -> 1, "corner" -> 3, "past" -> 4, "on" -> 1, "loop" -> 1)
    assertEquals(reads, left, "`first` proves its three; the sum of `loop`, which calls itself, has none")
    assert(tables("ramp").sizes.nonEmpty, "the size of what `ramp` returns")

  test("Rule E3.6.e.5: a grid's read is an entry over its two sides, and the table states the sides of a result"):
    val code = "type Image = Grid of u64\n" +
      "fn cell(g: Image, x: u64, y: u64) -> u64 with OutOfBounds = g.at(x, y)\n" +
      "fn ramp(w: u64, h: u64) -> Image with Overflow = Grid.tabulate(w, h, (x, _y) -> x)\n" +
      "fn last(n: u64) -> u64 with Overflow + OutOfBounds = if n > 0: cell(ramp(n, 5), n - 1, 4) else: 0\n" +
      "fn swapped(n: u64) -> u64 with Overflow + OutOfBounds = if n > 0: cell(ramp(n, 5), 4, n - 1) else: 0\n" +
      "fn column(g: Image, x: u64) -> u64 with OutOfBounds = if x < g.width: cell(g, x, 0) else: 0\n" +
      "fn main() -> () = ()\n"
    val unit =
      fixed.driver.Compiler.compile(fixed.driver.CompilationUnit(fixed.source.SourceFile.fromString("t.fixed", code)))
    assertEquals(unit.diagnostics.filter(_.isError), Nil)
    val s = unit.typing.get
    val tables = s.tables.collect { case (f, t) if s.symbols(f).span.file.isEmpty => s.symbols(f).name -> t }
    val reads = tables.view.mapValues(_.reads.size).toMap.filter(_._2 > 0)
    assertEquals(reads, Map("cell" -> 1, "swapped" -> 1, "column" -> 1), "`last` proves its own")
    assertEquals(tables("ramp").sizes.map(_._1), List("width", "height"))

  test("Rule E3.6.d, item 2: the names of a tuple pattern equal the components of a tuple"):
    assertEquals(
      diags("fn f(x: u8) -> u8 =\n    if x < 100:\n        let (a, b) = (x + 1, x)\n        a + b\n    else: 0\n"),
      Nil
    )
    val swapped = "fn f(x: u8, y: u8) -> u8 =\n    if x < 9:\n        let (x, y) = (y, x)\n        x + 9\n    else: 0\n"
    assert(diags(swapped).contains(undeclared("Overflow", "f")))

  test("Rule E3.6.d, item 2: products, and the quotient and remainder of a division by a variable"):
    assertEquals(diags("fn f(a: u8, b: u8) -> u8 with DivideByZero = a / b * b\n"), Nil)
    assertEquals(diags("fn f(a: u8, b: u8) -> u8 with DivideByZero = a / b * b + a % b\n"), Nil)
    assertEquals(diags("fn f(a: u8, b: u8, c: u8) -> u8 = if c < b: a / b * c else: 0\n"), Nil)
    assertEquals(diags("fn f(a: u8, b: u8) -> u8 with DivideByZero = a - a % b\n"), Nil)
    assertEquals(diags("fn f(a: i8, b: i8) -> i8 with DivideByZero = if a > 0: a - a % b else: 0\n"), Nil)

  test("near misses of a product, a quotient or a remainder perform Overflow"):
    val stay = List(
      "fn f(a: u8, b: u8) -> u8 with DivideByZero = a / b * b + b\n",
      "fn f(a: u8, b: u8, c: u8) -> u8 with DivideByZero = a / b * c\n",
      "fn f(a: i8, b: i8) -> i8 with DivideByZero = if a < 0: a % b - 100 else: 0\n",
      "fn f(a: u64, b: u64, n: u64) -> u64 with DivideByZero = if a < n && b < n: a * n + b else: 0\n"
    )
    stay.foreach(p => assert(diags(p).contains(undeclared("Overflow", "f")), p))

  test("Rule E3.6.e.4: the result of an if or a match is, for the branch taken, that branch's"):
    val clamp = "fn clamp(x: u8, n: u8) -> u8 = if x < n: x else if n == 0: 0 else: n - 1\n"
    assertEquals(diags(clamp + "fn u(x: u8, n: u8) -> u8 = if n <= 200: clamp(x, n) + 56 else: 0\n"), Nil)
    assertEquals(
      diags(clamp + "fn u(x: u8, n: u8) -> u8 = if n <= 200: clamp(x, n) + 57 else: 0\n"),
      List(undeclared("Overflow", "u"))
    )
    val cases = "fn pick(k: u8, x: u8) -> u8 = match k:\n    0 => 10\n    1 if x < 20 => x\n    n => n / 2\n"
    assertEquals(diags(cases + "fn u(k: u8, x: u8) -> u8 = pick(k, x) + 128\n"), Nil)
    assertEquals(
      diags(cases + "fn u(k: u8, x: u8) -> u8 = pick(k, x) + 129\n"),
      List(undeclared("Overflow", "u"))
    )
    val stops = "fn low(x: u8) -> u8 with Overflow = if x > 50: Overflow.overflow() else: x\n"
    assertEquals(diags(stops + "fn u(x: u8) -> u8 = if x < 8: low(x) + 248 else: 0\n"), Nil)
    assertEquals(
      diags(stops + "fn u(x: u8) -> u8 = if x < 8: low(x) + 249 else: 0\n"),
      List(undeclared("Overflow", "u"))
    )

  test("near misses of a branch's value: its conditions, its lets and a shadowed name hold in it alone"):
    val lets = "fn f(x: u8, b: bool) -> u8 with Overflow =\n    let m = 5\n    if b:\n        let m = x + 100\n" +
      "        m\n    else: m\n"
    assertEquals(diags(lets + "fn u(x: u8, b: bool) -> u8 = f(x, b) + 0\n").distinct, List(undeclared("Overflow", "u")))
    assertEquals(
      diags(lets + "fn u(x: u8) -> u8 with Overflow = v(f(x, true))\nfn v(m: u8) -> u8 = m + 250\n"),
      List(undeclared("Overflow", "v"))
    )
    val local = "fn f(x: u8, b: bool) -> u8 =\n    let y = if b: x / 2 else: 9\n    y\n"
    val user = (bound: Int, k: Int) => s"fn u(x: u8, b: bool) -> u8 = if x < $bound: f(x, b) + $k else: 0\n"
    assertEquals(diags(local + user(255, 128)), Nil)
    assertEquals(diags(local + user(255, 129)), List(undeclared("Overflow", "u")))
    assertEquals(diags(local + user(10, 246)), Nil)
    assertEquals(diags(local + user(10, 247)), List(undeclared("Overflow", "u")))
    val own = (k: Int) => s"fn u(x: u8, b: bool) -> u8 =\n    let y = if b: 1 else: 2\n    y + $k\n"
    assertEquals(diags(own(253)), Nil, "an `if` in the body itself")
    assertEquals(diags(own(254)), List(undeclared("Overflow", "u")))

  test("near misses: a let in one branch, a wrapping operation, a body of several branches, a captured name"):
    val branch = "fn br(n: u8, b: bool) -> u8 with Overflow =\n    if b:\n        let m = n + 100\n        m + 100\n" +
      "    else:\n        n + 201\n"
    assertEquals(diags(branch + "fn u(x: u8, b: bool) -> u8 = if x <= 54: br(x, b) else: 0\n"), Nil)
    assertEquals(
      diags(branch + "fn u(x: u8, b: bool) -> u8 = if x <= 55: br(x, b) else: 0\n"),
      List(undeclared("Overflow", "u"))
    )
    val wrap = "fn wr(n: u8) -> u8 with Overflow =\n    let m = n.wrappingSub(1)\n    m + 100\n"
    assertEquals(diags(wrap + "fn u(x: u8) -> u8 = if x <= 100: wr(x) else: 0\n"), List(undeclared("Overflow", "u")))
    val rec = "fn r(n: u8) -> u8 = if n == 0: 0 else: r(n - 1)\nfn u(x: u8) -> u8 = if x <= 9: r(x) + 250 else: 0\n"
    assertEquals(diags(rec), List(undeclared("Overflow", "u")))
    val captured = "fn g(n: u8) -> u8 = 0\nfn a(x: u8) -> u8 =\n    fn g(n: u8) -> u8 = n\n" +
      "    fn f(n: u8) -> u8 = g(n)\n    f(x) + 255\n"
    assertEquals(diags(captured), List(undeclared("Overflow", "a")), "the nested g, not the top-level one")
    val shadowed = "fn sh(n: u8) -> u8 with Overflow =\n    let m = n + 100\n    let m = m + 100\n    m\n"
    assertEquals(diags(shadowed + "fn u(x: u8) -> u8 = if x <= 55: sh(x) + 0 else: 0\n"), Nil)
    assertEquals(
      diags(shadowed + "fn u(x: u8) -> u8 = if x <= 55: sh(x) + 1 else: 0\n"),
      List(undeclared("Overflow", "u"))
    )

  test("more than 32 entries for one effect make it never removable"):
    def sum(k: Int) = s"fn many(n: u64) -> u64 with Overflow = n${" + 1" * k}\nfn u() -> u64 = many(0)\n"
    assertEquals(diags(sum(32)), Nil)
    assertEquals(diags(sum(33)), List(undeclared("Overflow", "u")))

  test("a goal at a call is a range goal of the unit, recorded for props.lock"):
    def goals(code: String) =
      fixed.driver.Compiler.compile(fixed.driver.CompilationUnit(fixed.source.SourceFile.fromString(
        "t.fixed",
        code
      ))).goals.map(_._2)
    def proved(rs: List[fixed.prover.Result]) = rs.count { case _: fixed.prover.Result.Proved => true; case _ => false }
    val (without, withCall) = (goals(triple), goals(triple + "fn fifteen() -> u64 = triple(5)\n"))
    assertEquals(
      (withCall.size - without.size, proved(withCall) - proved(without)),
      (1, 1),
      "one for the effect and the check"
    )

  /** A capability with one member, `sig`, that `One` satisfies with `body`, and then `use`. */
  private def member(sig: String, body: String, use: String) =
    s"data One:\n    One\n\ncap Step:\n    $sig\n\nOne satisfies Step:\n    $sig = $body\n\n$use\n"

  test("a call of a member whose body is known proves its entries, as a call of a fn does"):
    val step = "fn step(i: u64, n: u64) -> u64 with DivideByZero + Overflow"
    def use(cond: String) = s"fn u(i: u64, n: u64) -> u64 = if $cond: One.One.step(i, n) else: 0"
    assertEquals(diags(member(step, "n / i", use("0 < i"))), Nil, "Overflow is declared, and this body has none")
    assertEquals(diags(member(step, "n / i", use("0 < n"))), List(undeclared("DivideByZero", "u")))
    val make = "Self.fn make(i: u64) -> u64 with DivideByZero"
    assertEquals(diags(member(make, "9 / i", "fn u(i: u64) -> u64 = if 0 < i: One.make(i) else: 0")), Nil)
    val low = "fn low(i: u64) -> u64"
    assertEquals(
      diags(member(low, "if i < 5: 5 else: i", "fn u(i: u64) -> u64 = 9 / One.One.low(i)")),
      Nil,
      "its result"
    )
    val byDefault = s"data One:\n    One\n\ncap Step:\n    $step = n / i\n\nOne satisfies Step\n\n"
    assertEquals(diags(byDefault + use("0 < i")), Nil, "a default body")
    val bound = "fn u(x: is Step, i: u64, n: u64) -> u64 = if 0 < i: x.step(i, n) else: 0"
    assertEquals(
      diags(byDefault + bound),
      List(undeclared("Overflow", "u"), undeclared("DivideByZero", "u")),
      "no body is known through a bound"
    )

  test("a member's body that calls back, or that is one of two, gives a call nothing"):
    val ap = "fn ap(i: u64, f: u64 -> u64 with E) -> u64 with DivideByZero + E"
    val use = "fn u(i: u64) -> u64 = One.One.ap(i, (x) -> 8 / x)"
    assertEquals(
      diags(member(ap, "f(i)", use)),
      List.fill(2)(undeclared("DivideByZero", "u")),
      "the member's own, and its argument's"
    )
    val two = "data One:\n    One\n\ncap Conv of T:\n    fn conv(i: u64, t: T) -> u64 with DivideByZero\n\n" +
      "One satisfies Conv of u8:\n    fn conv(i: u64, t: u8) -> u64 with DivideByZero = 8 / i\n\n" +
      "One satisfies Conv of bool:\n    fn conv(i: u64, t: bool) -> u64 with DivideByZero = 0\n\n"
    assertEquals(diags(two + "fn u(i: u64) -> u64 = One.One.conv(i, true)\n"), List(undeclared("DivideByZero", "u")))
    val down = "fn down(n: u64) -> u64 with DivideByZero"
    assertEquals(
      diags(member(down, "if n == 0: 0 else: One.One.down(n / 2)", "fn u(n: u64) -> u64 = One.One.down(n)")),
      List(undeclared("DivideByZero", "u")),
      "a cycle"
    )

  test("an entry reads the fields of a data parameter, and of self, as those of its argument"):
    val w = "data W:\n    W(i: u64, k: u64)\n\n"
    def fn(f: String) = s"fn quot(w: W, n: u64) -> u64 with DivideByZero = n / w.$f\n\n" +
      "fn u(w: W, n: u64) -> u64 = if 0 < w.i: quot(w, n) else: 0\n"
    def onSelf(f: String) = "cap Quot:\n    fn quot(n: u64) -> u64 with DivideByZero\n\nW satisfies Quot:\n" +
      s"    fn quot(n: u64) -> u64 with DivideByZero = n / self.$f\n\n" +
      "fn u(w: W, n: u64) -> u64 = if 0 < w.i: w.quot(n) else: 0\n"
    List(fn, onSelf).foreach { code =>
      assertEquals(diags(w + code("i")), Nil)
      assertEquals(diags(w + code("k")), List(undeclared("DivideByZero", "u")))
    }

  test("a removal can make a declared effect unused (W081), in the last round only"):
    val code = triple + "fn fifteen() -> u64 with Overflow = triple(5)\n"
    assertEquals(diags(code), List((DiagCode.W081, "unused declared effect Overflow, removed from its row")))
    val later = "fn fifteen() -> u64 with Overflow = triple(5)\n" + triple
    assertEquals(diags(later), List((DiagCode.W081, "unused declared effect Overflow, removed from its row")))

  /** How often the goals of `code` were asked for ([[RangeGoals.asked]]). */
  private def asked(code: String): Int =
    val goals = RangeGoals()
    val (tree, table) = indexed(code)
    assertEquals(TyperPhase.typeBodies(tree, table, goals).diags.filter(_.isError), Nil)
    goals.asked.get

  test("a chain of declared effects that no body performs is removed in one round, whatever its length"):
    def chain(n: Int) = "fn f0(n: u64) -> u64 with DivideByZero = n / 2\n" + (1 to n)
      .map(i => s"fn f$i(n: u64) -> u64 with DivideByZero = f${i - 1}(n)\n").mkString +
      "fn g(n: u64) -> u64 = if n < 9: n + 1 else: 0\n"
    assertEquals(asked(chain(8)), asked(chain(1)))
    val public = "pub fn f(n: u64) -> u64 with DivideByZero = n / 2\nfn g(n: u64) -> u64 = f(n)\n"
    assertEquals(diags(public).filter(_._1 == DiagCode.E080), List(undeclared("DivideByZero", "g")), "a pub row stays")

  test("a program typed again for its anonymous results keeps the effects that were removed"):
    List("Overflow", "DivideByZero").foreach { row =>
      val unit = fixed.compileCode(
        s"fn half(n: u64) -> u64 with $row = if n < 9: n + 1 else: 0\nfn shown(n: u64) -> is Show = half(n)\n"
      )
      assertEquals(unit.diagnostics.map(_.code), List(DiagCode.W081))
      assertEquals(unit.symbols(unit.symbols.scope("half")).info.row, Nil)
      assertEquals(unit.symbols.render(unit.symbols(unit.symbols.scope("shown")).info), "u64 -> u64")
    }

  test("a fold in a fold is typed as often as one alone"):
    def folds(n: Int): String =
      if n == 0 then "if x < 9: x + 1 else: 0"
      else s"Maybe.Just(x).fold(x, (_, x) -> ${folds(n - 1)})"
    def unit(n: Int) = s"fn f(x: u64) -> u64 = ${folds(n)}\n"
    assertEquals(asked(unit(6)), asked(unit(1)))

  test("an effect that a release may perform is never removable: no body shows where it runs"):
    val h =
      "data H:\n    H(n: u64)\nH satisfies Resource of Overflow:\n    fn release =\n        let m = self.n + 1\n        ()\n"
    val inner = "fn inner(n: u64, k: u64) -> u64 with Overflow =\n    let h = H.H(n)\n    "
    List("k + 1\n", "k\n").foreach { body =>
      val code = h + inner + body + "fn outer(n: u64) -> u64 = inner(n, 5)\n"
      val unit =
        fixed.driver.Compiler.compile(fixed.driver.CompilationUnit(fixed.source.SourceFile.fromString("<unit>", code)))
      val errors = unit.diagnostics.filter(_.isError).map(d => (d.code, d.message))
      assertEquals(errors, List(undeclared("Overflow", "outer")), body)
    }

  test("the table of a fn: an entry per site, None where one site has none"):
    val two = "fn two(n: u64, m: u64) -> u64 with Overflow = n * 3 + m * 5\n"
    val refined = "fn within(n: u64) -> cap of u64 =\n    prop small: Self < n\n\n" +
      "fn held(n: u64 is within(9)) -> u64 with Overflow = Overflow.overflow()\n"
    val mixed = "fn mixed(n: u64, f: (u64) -> u64 with Overflow) -> u64 with Overflow = f(n) + n\n"
    val s = typedUnit(two + mixed + refined)
    def table(name: String) = s.tables.collectFirst { case (id, t) if s.symbols(id).name == name => t }
    val overflow = s.symbols.prelude("Overflow")
    val sites = List("n * 3", "m * 5", "n * 3 + m * 5").map(two.indexOf)
    assertEquals(table("two").flatMap(_.entries(overflow)).map(_.map(_.at.start).sorted), Some(sites.sorted))
    assertEquals(table("mixed").map(_.entries(overflow)), Some(None))
    assertEquals(table("held").map(_.entries(overflow)), Some(None), "a refinement is no condition that a call fails")

  test("what a round learns of a recursive function reaches the callers after it in the same round"):
    def unit(depth: Int) =
      "rec fn down(n: u32) -> u32 with Overflow = if n == 0: 0 else: down(n - 1) + 1\n" +
        "fn f0(n: u32) -> u32 with Overflow = if n < 9: down(n) else: 0\n" +
        (1 to depth).map(i => s"fn f$i(n: u32) -> u32 with Overflow = if n < 9: f${i - 1}(n) else: 0\n").mkString
    val more = (1 to 8).map(n => asked(unit(n))).sliding(2).map(p => p(1) - p(0)).toSet
    assertEquals(more.size, 1, "each function more asks for as many goals: none adds a round")
