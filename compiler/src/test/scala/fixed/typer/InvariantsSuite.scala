package fixed.typer

import fixed.compileCode
import fixed.diagnostics.DiagCode
import fixed.prover.PropStatus

/** The invariants of a data type (`spec/properties.md` Rule P3.2): checked where a value is built, `E111` where the
  * prover refutes one or does not show it (under `assume`, only where no value of the site can satisfy it), and
  * `proved` once every site is.
  */
class InvariantsSuite extends munit.FunSuite:
  private val pos = "data Pos:\n    Pos(k: u8)\n    prop pos: self.k > 0\n"
  private val positive = "fn positive() -> cap of (N is Numeric + Ord) =\n    prop positive: Self > 0\n"

  /** The `E111`s of `code` with `fn main`, each as the text of its site and its message; no other error is expected. */
  private def errors(code: String): List[(String, String)] =
    val src = code + "fn main() -> () = ()\n"
    val found = compileCode(src).diagnostics.filter(_.isError)
    assert(found.forall(_.code == DiagCode.E111), found)
    found.map(d => (src.substring(d.span.start, d.span.end), d.message))

  private def statuses(code: String): Map[String, PropStatus] =
    val unit = compileCode(code + "fn main() -> () = ()\n")
    assert(!unit.hasErrors, unit.diagnostics)
    unit.props.map(v => v.name -> v.status).toMap

  test("a constructor call against the invariant is E111 with the fields of the counterexample"):
    assertEquals(
      errors(pos + "fn bad() -> Pos = Pos.Pos(0)\nfn any(n: u8) -> Pos = Pos.Pos(n)\n"),
      List(
        "Pos.Pos(0)" -> "prop Pos.pos does not hold for this value: counterexample: k = 0",
        "Pos.Pos(n)" -> "prop Pos.pos does not hold for this value: counterexample: k = 0"
      )
    )

  test("Rule S4.16.f: a `Raster` is built with `width * height` cells, or the constructor call is E111"):
    val raster = (sides: String, cells: String) =>
      s"fn f(c: Array of u64, n: u64) -> Raster of u64 with Overflow = Raster.Raster($sides, $cells)\n"
    val ramp = (size: String) => s"Updating.tabulate($size, (i) -> i)"
    List(
      raster("1, c.size()", "c"),
      raster("0, 7", ramp("0")),
      raster("3, 4", ramp("12"))
    ).foreach(code => assertEquals(errors(code), Nil, code))
    List(raster("2, 2", "c"), raster("100, 100", ramp("10")), raster("3, 4", ramp("13")), raster("0, 7", ramp("1")))
      .foreach(code => assertEquals(errors(code).size, 1, code))

  test("Rule 7.3.c: a constructor call upholds the invariant at the `of` values of the type expected"):
    val low =
      "data Low of (lo: u64 = 1, hi: u64 = 9):\n    Low(i: u64)\n    prop ok: forall (w: Self) -> w.lo <= w.i && w.i <= hi\n"
    val holder = "data Holder of (k: u64):\n    Holder(r: Low of (k, 9))\n"
    assertEquals(
      errors(low +
        "fn f() -> Low of (0, 5) = Low.Low(0)\nfn g(i: u64 is within(2, 5)) -> Low of (2, 9) = Low.Low(i)\n" +
        "fn within(a: N is Numeric + Ord, b: N) -> cap of N =\n    prop within: a <= Self && Self <= b\n"),
      Nil
    )
    val refuted = (i: Int) => s"prop Low.ok does not hold for this value: counterexample: i = $i"
    assertEquals(
      errors(low + holder + "fn f() -> Low of (2, 9) = Low.Low(1)\nfn g() -> Low = Low.Low(0)\n" +
        "fn h() -> Holder of (3) = Holder.Holder(Low.Low(2))\nfn k(n: u64) -> Low of (n, 9) = Low.Low(4)\n"),
      List(
        "Low.Low(1)" -> refuted(1),
        "Low.Low(0)" -> refuted(0),
        "Low.Low(2)" -> refuted(2),
        "Low.Low(4)" -> refuted(4)
      )
    )

  test("Rule P3.2.a: an `of` value whose type is a type parameter is no number for the prover"):
    val gen = "data Gen of (N is Numeric + Ord, lo: N = 16, hi: N = 24):\n    Gen(value: N)\n" +
      "    prop order: forall (g: Self) -> g.lo < g.hi || g.value < g.value\n"
    assertEquals(errors(gen + "fn f(x: u8) -> Gen of u8 = Gen.Gen(x)\n"), Nil)
    assertEquals(
      errors(gen + "fn f(x: N is Numeric + Ord) -> Gen of N = Gen.Gen(x)\n").map(_._1),
      List("Gen.Gen(x)"),
      "a type's own order may have 24 before 16"
    )

  test("a branch, a refinement of the parameter, or a constant proves the invariant at the call"):
    val code = pos + positive +
      "fn branch(n: u8) -> Pos = if n > 0: Pos.Pos(n) else: Pos.Pos(1)\n" +
      "fn refined(n: u8 is positive()) -> Pos = Pos.Pos(n)\n" +
      "fn guarded(n: u8) -> Pos = match n:\n    0 => Pos.Pos(7)\n    m => Pos.Pos(m)\n"
    assertEquals(errors(code), Nil)
    assertEquals(statuses(code)("Pos.pos"), PropStatus.Proved, "every site is proved, so the invariant is")

  test("the `forall` form over variants: a variant whose case holds at once is fine, a guard is read in place"):
    val two = "data Two:\n    A(x: i32, ok: bool)\n    B(y: u8)\n    prop ax: forall (d: Self) -> match d:\n" +
      "        Two.A(x, ok) if ok => x > 0\n        Two.A(x, _) => x < 0\n        _ => true\n"
    val code = two + "fn f(n: i32) -> Two = if n < 0: Two.A(n, false) else: Two.B(3)\n" +
      "fn g(n: i32) -> Two = if n > 0: Two.A(n, true) else: Two.A(-1, false)\n"
    assertEquals(errors(code), Nil)
    assertEquals(
      errors(two + "fn h(n: i32) -> Two = Two.A(n, true)\n"),
      List("Two.A(n, true)" -> "prop Two.ax does not hold for this value: counterexample: x = 0, ok = true")
    )

  test(
    "a prop the prover does not reach is E111 with the three ways out; `assume prop` takes it"
  ):
    val opaque = (a: String) =>
      s"fn g(k: u8) -> u8 = k\ndata Q:\n    Q(k: u8)\n    ${a}prop q: forall (d: Self) -> g(d.k) > 0\n"
    val site = "fn mk(n: u8) -> Q = Q.Q(n)\n"
    errors(opaque("") + site) match
      case List(("Q.Q(n)", msg)) =>
        assert(msg.startsWith("the prover does not show that `Q.q` holds for this value: a call"), msg)
      case other => fail(s"one E111 expected: $other")
    val hint = compileCode(opaque("") + site + "fn main() -> () = ()\n").diagnostics.flatMap(_.suggestion)
    assert(hint.exists(h => h.contains("`if`") && h.contains("refine") && h.contains("`assume prop q`")), hint)
    assertEquals(errors(opaque("assume ") + site), Nil)
    assertEquals(statuses(opaque("assume ") + site)("Q.q"), PropStatus.Assumed)

  test("under `assume prop` a site is E111 only where no value of it can satisfy the prop"):
    val p = (a: String) => s"data P:\n    P(k: u8)\n    ${a}prop p: self.k > 0\n"
    val unknown = "fn c(n: u8) -> P = P.P(n)\n"
    assertEquals(errors(p("assume ") + unknown), Nil, "the trust `assume` states: the callers pass a positive n")
    assertEquals(statuses(p("assume ") + unknown)("P.p"), PropStatus.Assumed)
    val never = "prop P.p does not hold for this value: no value built here can satisfy it"
    assertEquals(errors(p("assume ") + "fn z() -> P = P.P(0)\n").map(_._2), List(never))
    val zeroBranch = "fn b(n: u8) -> P = if n == 0: P.P(n) else: P.P(n / 1)\n"
    assertEquals(errors(p("assume ") + zeroBranch).map(_._1), List("P.P(n)"), "only the branch where n is 0")
    val dead = "fn d(n: u8) -> P = if n > 5: (if n < 3: P.P(n - n) else: P.P(n)) else: P.P(1)\n"
    assertEquals(errors(p("assume ") + dead), Nil, "a site no value reaches is no error")
    val w = (body: String) =>
      s"data W:\n    W(k: u8)\n    assume prop w: forall (d: Self, x: u8) -> $body\nfn mk() -> W = W.W(255)\n"
    assertEquals(errors(w("x < d.k")), Nil, "it fails for x = 255 only")
    assertEquals(
      errors(w("x > d.k")).map(_._2),
      List("prop W.w does not hold for this value: no value built here can satisfy it")
    )

  test("a further binder stays quantified at the site; a constructor in a prop body is a site too"):
    val code = (body: String) =>
      s"data W:\n    W(k: u8)\n    prop w: forall (d: Self, x: u8) -> $body\n" +
        "fn mk() -> W = W.W(255)\n"
    assertEquals(errors(code("d.k / 2 + x / 2 <= 255")), Nil)
    assertEquals(errors(code("x <= d.k")), Nil, "every u8 is at most 255")
    assertEquals(errors(code("x < d.k")).map(_._1), List("W.W(255)"), "x is any u8 at the site, 255 included")
    val inProp = (cond: String) => pos + s"cap C:\n    prop c: forall (n: u8)$cond -> Pos.Pos(n).k == n\n"
    val inPropSites = errors(inProp("")).map(_._1)
    assertEquals(inPropSites, List("Pos.Pos(n)"), "else `pos` of `Pos.Pos(0)` would be a premise")
    assertEquals(errors(inProp(" suchThat n > 0")), Nil)
    assertEquals(
      errors(pos + "cap Q:\n    prop bad: Pos.Pos(0).k > 5\n").map(_._1),
      List("Pos.Pos(0)")
    )

  test("a variant without fields is a site, written without parentheses"):
    val code =
      "data E:\n    V\n    X\n    prop noX: forall (d: Self) -> match d:\n        E.X => false\n        _ => true\n"
    assertEquals(errors(code + "fn f() -> E = E.X\nfn g() -> E = E.V\n").map(_._1), List("E.X"))

  test("Rule S4.15.a: a program builds a `BigDecimal` only in its canonical variant"):
    val split = (c: String, e: String) => s"fn f() -> BigDecimal = BigDecimal.Split($c, $e)\n"
    assertEquals(errors(split("15", "-1") + split("1", "19").replace("f()", "g()")), Nil)
    List("150" -> "-2", "0" -> "3", "15" -> "17", "-92" -> "17").foreach { (c, e) =>
      assertEquals(
        errors(split(c, e)).map(_._2),
        List(
          s"prop BigDecimal.splitCanonical does not hold for this value: counterexample: coefficient = $c, exponent = $e"
        )
      )
    }
    val large = (body: String) => s"fn big(ds: Array of u8, e: i64) -> BigDecimal = $body\n"
    val made = "BigDecimal.Large(false, ds, e)"
    assertEquals(errors(large(s"if largeCanonical(false, ds, e): $made else: BigDecimal.fromI64(3)")), Nil)
    assertEquals(
      errors(large(made)),
      List(
        made ->
          ("the prover does not show that `BigDecimal.largeCanonical` holds for this value: " +
            "nothing known here says what `largeCanonical` gives for its fields")
      )
    )
    assertEquals(
      errors(large(s"if largeCanonical(true, ds, e): $made else: BigDecimal.SimpleInt(5)")).map(_._1),
      List(made)
    )
    val hint = compileCode(large(made) + "fn main() -> () = ()\n").diagnostics.filter(_.isError).flatMap(_.suggestion)
    assert(hint.exists(_.contains("`parse`")), hint)

  test("`Variant as ctor` is a site: the invariant must hold of every value of the fields"):
    val code = (a: String, body: String) =>
      "fn g(k: u8) -> u8 = k\ncap Make:\n    Self.fn make(k: u8) -> Self\ndata M:\n    M(k: u8)\n" +
        s"    ${a}prop m: forall (d: Self) -> $body\nM satisfies Make:\n    M as make\n"
    assertEquals(errors(code("", "d.k > 0")).map(_._1), List("M as make"))
    assertEquals(errors(code("", "d.k <= 255")), Nil)
    assertEquals(errors(code("", "g(d.k) > 0")).map(_._1), List("M as make"))
    assertEquals(errors(code("assume ", "g(d.k) > 0")), Nil)
    assertEquals(errors(code("assume ", "d.k > 0")), Nil, "some value of the fields satisfies it")
    assertEquals(errors(code("assume ", "d.k > 0 && d.k < 1")).map(_._1), List("M as make"), "none does")
    val fieldless = "cap Unit:\n    Self.fn unit -> Self\ndata N:\n    N\n    prop never: forall (d: Self) -> false\n" +
      "N satisfies Unit:\n    N as unit\n"
    assertEquals(errors(fieldless).map(_._2), List("prop N.never does not hold for this value: refuted"))
    assertEquals(
      errors(fieldless.replace("    prop never", "    assume prop never")).map(_._2),
      List("prop N.never does not hold for this value: no value built here can satisfy it")
    )

  test("a satisfaction through which the compiler builds values unchecked (`impossible as ok`) is E111"):
    val out = (a: String) =>
      s"data Out of (E, A):\n    Good(v: A, k: u8)\n    Bad(e: E)\n    ${a}prop good: forall (o: Self) -> match o:\n" +
        "        Out.Good(_, k) => k > 0\n        _ => true\nOut satisfies Result of (E, A):\n    impossible as ok\n" +
        "    Bad as err\n    fn fold(onOk: A -> R, onErr: E -> R) = match self:\n        Out.Good(v, _) => onOk(v)\n" +
        "        Out.Bad(e) => onErr(e)\n"
    val f = "fn f(o: Out of (u8, u8)) -> u8 = match o:\n    Out.Good(_, k) => 10 / k\n    Out.Bad(_) => 0\n"
    errors(out("") + f) match
      case List((at, msg)) =>
        assert(at.startsWith("Out satisfies Result"), at)
        assertEquals(msg, "prop Out.good is not shown of the values the compiler builds through Result's `ok`")
      case other => fail(s"one E111 expected: $other")
    assertEquals(undeclared(out("assume ") + f), Nil, "the premise that would be false without the error: 10 / k")

  test("Rule P3.2.c: a call of a predicate in an invariant is its body, or one answer for each list of arguments"):
    val bodied = "fn odd(n: i64, big: bool) -> bool = n % 2 != 0 && (big || n < 9)\n" +
      "data Odd:\n    Odd(n: i64, big: bool)\n    prop odd: forall (d: Self) -> odd(d.n, d.big)\n"
    val outside =
      "fn low(ds: List of u8, n: i64) -> bool = ds.fold((d, rest) -> d < 9 && rest, () -> true) && n != 0\n" +
        "data Low:\n    Low(ds: List of u8, n: i64)\n    prop low: forall (d: Self) -> match d:\n" +
        "        Low.Low(ds, n) => low(ds, n)\n"
    val built = (cond: String, made: String) =>
      outside + s"fn f(xs: List of u8, ys: List of u8, n: i64) -> Low = if $cond: $made else: Low.Low([], 1)\n"
    assertEquals(
      errors(bodied + "fn f() -> Odd = Odd.Odd(7, false)\nfn g() -> Odd = Odd.Odd(9, false)\n").map(_._1),
      List("Odd.Odd(9, false)")
    )
    assertEquals(
      errors(bodied + "fn f(n: i64) -> Odd = if odd(n, true): Odd.Odd(n, true) else: Odd.Odd(1, true)\n"),
      Nil
    )
    val unknown = "Low.Low([], 1)"
    assertEquals(errors(built("low(xs, n)", "Low.Low(xs, n)")).map(_._1), List(unknown), "a call that no `if` made")
    List(
      "low(xs, n)" -> "Low.Low(ys, n)",
      "low(xs, 2)" -> "Low.Low(xs, n)",
      "!low(xs, n)" -> "Low.Low(xs, n)"
    ).foreach {
      (cond, made) => assertEquals(errors(built(cond, made)).map(_._1).toSet, Set(made, unknown), cond)
    }
    val again = outside + "fn f(d: Low) -> Low = match d:\n    Low.Low(ds, n) => Low.Low(ds, n)\n"
    assertEquals(
      errors(again),
      List("Low.Low(ds, n)" ->
        ("the prover does not show that `Low.low` holds for this value: " +
          "nothing known here says what `low` gives for its fields")),
      "the binders of a pattern are other names than the fields of `d`"
    )
    val closure = outside + "fn f(low: (List of u8, i64) -> bool, xs: List of u8) -> Maybe of Low =\n" +
      "    if low(xs, 1): Maybe.Just(Low.Low(xs, 1)) else: Maybe.Nothing\n"
    assertEquals(errors(closure).map(_._1), List("Low.Low(xs, 1)"), "a parameter with the name of the predicate")

  test("Rule P3.2.c: an answer at one type says nothing at another, nor does a program's own `toI8` or `size`"):
    val narrow = "cap Narrow:\n    fn narrow -> bool\nu8 satisfies Narrow:\n    fn narrow = true\n" +
      "u64 satisfies Narrow:\n    fn narrow = false\nfn small(x: is Narrow) -> bool = x.narrow()\n" +
      "data Tiny:\n    Tiny(v: u64)\n    prop tiny: forall (d: Self) -> small(d.v)\n" +
      "fn f(c: u8) -> Maybe of Tiny = if small(c): Maybe.Just(Tiny.Tiny(c.toU64())) else: Maybe.Nothing\n"
    assertEquals(errors(narrow).map(_._1), List("Tiny.Tiny(c.toU64())"))
    val weird = List(
      "cap Weird:\n    fn toI8 -> u64\n",
      "u64 satisfies Weird:\n    fn toI8 = 0\n",
      "fn small(x: is Weird) -> bool = x.toI8() < 4\n",
      "fn f(v: u64) -> u64 = if small(v): 3 - v else: 9\n"
    )
    val long = List(
      "cap Weird:\n    fn size -> u64\n",
      "Array satisfies Weird:\n    fn size = 100\n",
      "fn long(x: is Weird) -> bool = x.size() > 50\n",
      "fn f(xs: Array of u64) -> u64 = if long(xs): Sized.size(xs) - 40 else: 9\n"
    )
    for code <- List(weird, long); decls <- List(code, code.reverse) do
      assertEquals(undeclared(decls.mkString).size, 1, decls.mkString)
    val sized = long.drop(2).mkString.replace("is Weird", "is Sized").replace("Sized.size(xs)", "xs.size()")
    assertEquals(undeclared(sized), Nil, "the prelude's own is read")

  test("Rule P3.2.c: an argument that is not evaluated is no premise"):
    val odd = "fn odd(n: u64) -> bool = n.wrappingMul(1) % 2 == 1\n"
    val built = (cond: String) =>
      errors(odd + "data Big:\n    Big(n: u64)\n    prop big: self.n >= 10\n" +
        s"fn f(c: bool, x: u64) -> Big with Overflow = if $cond: Big.Big(x) else: Big.Big(10)\n").size
    assertEquals(built("odd(x - 10)"), 0, "`x - 10` ran: x is at least 10")
    assertEquals(List("c || odd(x - 10)", "!(c && odd(x - 10))").map(built), List(1, 1))

  test("Rule P3.2.c: predicates that call each other are read a few levels deep, not along every path"):
    val states = (0 until 9).map { i =>
      val next = (0 until 8).map(j => s"if n % 9 == $j: s$j(n / 2) else: ").mkString
      s"rec fn s$i(n: u64) -> bool = if n == 0: true else: ${next}s8(n / 2)\n"
    }.mkString
    assertEquals(undeclared(states + "fn less(x: u64) -> u64 = if s0(x) && x > 0: x - 1 else: 0\n"), Nil)

  test("Rule P3.2.c: a predicate that calls itself is read once"):
    val self = "fn even(n: u64) -> bool = if n < 2: n == 0 else: even(n - 2)\ndata Even:\n    Even(n: u64)\n" +
      "    prop even: forall (d: Self) -> even(d.n)\nfn f() -> Even = Even.Even(0)\n" +
      "fn g(n: u64) -> Even = if even(n): Even.Even(n) else: Even.Even(1)\n"
    assertEquals(errors(self).map(_._1), List("Even.Even(1)"))

  test("a prop of a data body that names no value of the type is an ordinary prop, checked at no site"):
    val code = "fn g(x: u8) -> u8 = x\ndata O:\n    O(k: u8)\n    prop plain: forall (x: u8) -> g(x) > 0\n" +
      "fn mk() -> O = O.O(0)\n"
    assertEquals(
      compileCode(code).diagnostics.filter(_.isError).map(_.message),
      List("prop failed: O.plain; counterexample: x = 0"),
      "false, and no site is charged with it"
    )

  /** The effects `code` leaves undeclared (`E080`), each as its message; no other error is expected. */
  private def undeclared(code: String): List[String] =
    val found = compileCode(code + "fn main() -> () = ()\n").diagnostics.filter(_.isError)
    assert(found.forall(_.code == DiagCode.E080), found)
    found.map(_.message)

  private val zero = "effect DivideByZero is not declared by f"

  test("Rule E3.6.d: an invariant is a premise wherever a field of a value of the type is read"):
    assertEquals(undeclared(pos + "fn f(d: Pos) -> u8 = 10 / d.k\n"), Nil, "a parameter")
    val mk = "fn mk() -> Pos = Pos.Pos(3)\n"
    assertEquals(undeclared(pos + mk + "fn f() -> u8 =\n    let p = mk()\n    10 / p.k\n"), Nil, "a function's result")
    assertEquals(undeclared(pos + mk + "fn f() -> u8 = 10 / mk().k\n"), Nil, "a read of a call")
    assertEquals(undeclared(pos + "fn f(d: Pos) -> u8 = match d:\n    e => 10 / e.k\n"), Nil, "a binder of the value")
    assertEquals(undeclared(pos + "fn f(d: Pos) -> u8 = match d:\n    Pos.Pos(k) => 10 / k\n"), Nil, "a match binder")
    val bd = "fn f(b: BigDecimal) -> i64 = match b:\n    BigDecimal.Split(c, _) => 100 / c\n    _ => 0\n"
    assertEquals(undeclared(bd), Nil, "the prelude's `splitCanonical`: a coefficient is not zero")

  test("Rule E3.6.d: a name that a pattern binds is a path of the value, at any depth"):
    val code = s"${pos}data Q:\n    Q(k: u8, p: Pos)\ndata Two:\n    Two(p: Pos, q: Q)\n"
    val of = (t: String) => (e: String) => s"${code}fn f(t: $t) -> u8 =\n    $e\n"
    val shown = List(
      of("(Pos, u8)")("match t:\n        (Pos.Pos(k), n) => n / k"),
      of("(Pos, u8)")("let (Pos.Pos(k), n) = t\n    n / k"),
      of("(Pos, u8)")("let (p, n) = t\n    n / p.k"),
      of("Two")("match t.p:\n        Pos.Pos(k) => 10 / k"),
      of("Two")("match t:\n        Two.Two(_, Q.Q(n, Pos.Pos(k))) => n / k"),
      of("Pos")("let Pos{k: d} = t\n    10 / d"),
      of("Q")("let Q{p: Pos.Pos(d), k: n} = t\n    n / d")
    )
    shown.foreach(c => assertEquals(undeclared(c), Nil, c))
    val open = List(
      of("Q")("let Q{p: Pos.Pos(n), k: d} = t\n    n / d"),
      of("(Pos, u8)")("match t:\n        (Pos.Pos(k), n) => k / n")
    )
    open.foreach(c => assertEquals(undeclared(c), List(zero), c))

  test("Rule E3.6.d: a field read of a value without a name knows its invariants, or its fields"):
    val code = pos + "data Q:\n    Q(k: u8)\ndata Two:\n    Two(p: Pos, q: Q)\nfn two(t: Two) -> Two = t\n" +
      "fn q(k: u8) -> Q = Q.Q(k)\n"
    val shown = List(
      "(if n > 3: p else: Pos.Pos(1)).k",
      "(match n:\n        0 => p\n        _ => two(Two.Two(p, Q.Q(0))).p).k",
      "two(Two.Two(p, Q.Q(0))).p.k",
      "Two.Two(p, Q.Q(0)).p.k",
      "Q.Q(3).k",
      "Two.Two(p, Q.Q(if n > 3: n else: 1)).q.k"
    )
    val open = List("q(n).k", "Q.Q(n).k", "two(Two.Two(p, Q.Q(1))).q.k", "(if n > 3: Q.Q(1) else: q(n)).k")
    val f = (e: String) => s"${code}fn f(n: u8, p: Pos) -> u8 = 10 / $e\n"
    val bound = (e: String) => s"${code}fn f(n: u8, p: Pos) -> u8 =\n    let d = $e\n    10 / d\n"
    shown.foreach(e => assertEquals((undeclared(f(e)), undeclared(bound(e))), (Nil, Nil), e))
    open.foreach(e => assertEquals((undeclared(f(e)), undeclared(bound(e))), (List(zero), List(zero)), e))
    val built = (k: String) => s"${code}fn f(n: u8) -> u8 =\n    let d = Q.Q($k)\n    10 / d.k\n"
    assertEquals((undeclared(built("3")), undeclared(built("n"))), (Nil, List(zero)), "a `let` of a value built there")

  test("Rule E3.6.d: a `bool` field is read in a condition, and where a value is built"):
    val flag = "data Flag:\n    Flag(ok: bool, n: u8)\n    prop ok: self.ok implies self.n > 0\n"
    assertEquals(undeclared(flag + "fn f(p: Flag) -> u8 = if p.ok: 10 / p.n else: 0\n"), Nil)
    assertEquals(undeclared(flag + "fn f(p: Flag) -> u8 = if p.ok: 0 else: 10 / p.n\n"), List(zero))
    assertEquals(undeclared(flag + "fn f(p: Flag, q: Flag) -> u8 = if q.ok: 10 / p.n else: 0\n"), List(zero))
    assertEquals(errors(flag + "fn f(p: Flag) -> Flag = Flag.Flag(p.ok, p.n)\n"), Nil)
    assertEquals(errors(flag + "fn f(p: Flag, q: Flag) -> Flag = Flag.Flag(p.ok, q.n)\n").size, 1)

  test("Rule P3.2.a: an `if` or a `match` as the argument of a constructor has the values of its branches"):
    val at = (e: String) => s"${pos}fn f(n: u8) -> Pos = Pos.Pos($e)\n"
    val bound = (e: String) => s"${pos}fn f(n: u8) -> Pos =\n    let j = $e\n    Pos.Pos(j)\n"
    List("if n < 4: 3 else: 5", "if n < 2: 2 else: n", "match n:\n        0 => 2\n        m => m").foreach(e =>
      assertEquals((errors(at(e)), errors(bound(e))), (Nil, Nil), e)
    )
    List("if n < 4: n else: 5", "match n:\n        1 => 2\n        m => m").foreach(e =>
      assertEquals((errors(at(e)).size, errors(bound(e)).size), (1, 1), e)
    )

  test("Rule P3.2.a: an invariant is a premise of a prop at the arguments that the prop gives the type"):
    val types = "data Box of T:\n    Box(n: u8, x: T)\n    prop pos: self.n > 0\n" +
      "data From of (lo: u8, T):\n    From(i: u8, x: T)\n    prop above: self.i >= lo\n"
    val v = statuses(types + """prop one: forall (b: Box of u64) -> b.n > 0
                               |prop two: forall (a: Box of u64, b: Box of bool) -> a.n > 0 && b.n > 0
                               |prop any: forall (b: Box of X) -> b.n > 0
                               |prop inner: forall (b: Box of (Box of u64)) -> b.x.n > 0
                               |prop from: forall (a: From of (3, u64)) -> a.i > 2
                               |prop far: forall (b: Box of u64) -> b.n > 1
                               |prop off: forall (a: From of (3, u64), b: From of (2, u64)) -> b.i > 2
                               |""".stripMargin)
    val (proved, open) = (List("one", "two", "any", "inner", "from"), List("far", "off"))
    assertEquals(proved.map(v), proved.map(_ => PropStatus.Proved))
    assertEquals(open.map(v), open.map(_ => PropStatus.Open))

  test("Rule P7.2: an invariant says nothing of the head of a list that is empty"):
    val types = "data Never:\n    Never(i: u64)\n    prop no: self.i < 0\n" +
      "data Low of (lo: u64, hi: u64):\n    Low(i: u64)\n    prop within: lo <= self.i && self.i <= hi\n" +
      "data Maybe of T:\n    Without\n    With(n: T, y: u64)\n"
    def heads(name: String, of: String, none: String, some: String) =
      s"prop $name: forall (xs: List of $of, x: u64) -> match xs:\n    List.Nil => $none\n" +
        s"    List.Cons(h, _) => $some\n" +
        s"prop ${name}In: forall (m: Maybe of $of, x: u64) -> match m:\n    Maybe.Without => $none\n" +
        s"    Maybe.With(h, _) => $some\n"
    val v = statuses(
      types + heads("never", "Never", "x > 5", "h.i == h.i") +
        heads("empty", "(Low of (9, 3))", "x > 5", "h.i == h.i") +
        heads("low", "(Low of (3, 9))", "true", "h.i >= 3") +
        "prop second: forall (xs: List of (Low of (3, 9))) -> match xs:\n" +
        "    List.Cons(_, List.Cons(h, _)) => h.i <= 9\n    _ => true\n"
    )
    val (proved, open) = (List("low", "lowIn", "second"), List("never", "neverIn", "empty", "emptyIn"))
    assertEquals(proved.map(v), proved.map(_ => PropStatus.Proved))
    assertEquals(open.map(v), open.map(_ => PropStatus.Open))

  test("soundness of the premise: another type with the same field, another variant, a shadowing binder"):
    val q = "data Q:\n    Q(k: u8)\n"
    assertEquals(undeclared(pos + q + "fn f(d: Q) -> u8 = 10 / d.k\n"), List(zero), "Q has no invariant")
    val two = "data Two:\n    A(x: u8)\n    B(x: u8)\n    prop a: forall (d: Self) -> match d:\n" +
      "        Two.A(x) => x > 0\n        _ => true\n"
    assertEquals(undeclared(two + "fn f(t: Two) -> u8 = match t:\n    Two.A(x) => 10 / x\n    Two.B(_) => 0\n"), Nil)
    assertEquals(
      undeclared(two + "fn f(t: Two) -> u8 = match t:\n    Two.A(_) => 0\n    Two.B(x) => 10 / x\n"),
      List(zero),
      "the invariant of A says nothing of B"
    )
    val shadow = pos + q + "fn f(d: Pos, e: Q) -> u8 = match e:\n    Q.Q(d) => 10 / d\n"
    assertEquals(undeclared(shadow), List(zero), "the binder `d` is Q's field, not the parameter")
    val shadowLet = pos + q + "fn f(d: Pos, e: Q) -> u8 =\n    let d = e\n    10 / d.k\n"
    assertEquals(undeclared(shadowLet), List(zero), "the `let` `d` is a Q")

  test("a generic data type: the invariant holds at each instantiation, and its sites are checked at each"):
    val w = "data W of A:\n    W(a: A, n: u8)\n    prop w: self.n > 0\n"
    assertEquals(undeclared(w + "fn f(x: W of u8) -> u8 = 10 / x.n\nfn g(y: W of bool) -> u8 = 10 / y.n\n"), Nil)
    assertEquals(errors(w + "fn mk() -> W of bool = W.W(true, 0)\n").map(_._1), List("W.W(true, 0)"))
    val v = "data V of (N is Numeric + Ord):\n    V(a: N)\n    prop v: self.a > 0\n"
    assertEquals(undeclared(v + "fn f(x: V of u8) -> u8 = 10 / x.a\nfn g(y: V of i64) -> i64 = 10 / y.a\n"), Nil)
    assertEquals(errors(v + "fn mk() -> V of u8 = V.V(0)\n").map(_._1), List("V.V(0)"))

  test("an assumed invariant is a premise; one outside the reading is none"):
    val g = "fn g(k: u8) -> u8 = k\n"
    val assumed = "data P:\n    P(k: u8)\n    assume prop p: self.k > 0\n"
    assertEquals(undeclared(assumed + "fn f(d: P) -> u8 = 10 / d.k\n"), Nil)
    val opaque = "data P:\n    P(k: u8)\n    assume prop p: g(self.k) > 0 && self.k > 0\n"
    assertEquals(undeclared(g + opaque + "fn f(d: P) -> u8 = 10 / d.k\n"), List(zero))

  test("a member call with arguments in an invariant is outside the reading"):
    val opaque = "data P:\n    P(k: u8)\n    prop p: self.k.wrappingAdd(1) > 0\n"
    assertEquals(errors(opaque + "fn mk() -> P = P.P(1)\n").map(_._1), List("P.P(1)"))

  test("an invariant written with `self` is the same premise as its `forall` form"):
    val cap = "data Other:\n    Other(k: u8)\ncap C:\n    fn c -> Pos\n    prop q: forall (d: Pos) -> d.k >= 1\n" +
      "    prop far: forall (d: Pos) -> d.k >= 2\n    prop other: forall (p: Pos, d: Other) -> d.k >= 1\n"
    def verdicts(code: String) =
      val unit = fixed.compileCode(code + cap + "fn main() -> () = ()\n")
      assert(!unit.hasErrors, unit.diagnostics)
      unit.props.map(v => v.name -> (v.status, v.premises)).toMap
    val forms = List("self.k > 0", "forall (d: Self) -> d.k > 0")
    forms.foreach { form =>
      val v = verdicts(s"data Pos:\n    Pos(k: u8)\n    prop pos: $form\n")
      assertEquals(v("C.q"), (PropStatus.Proved, List("Pos.pos")), form)
      assertEquals(v("C.far")._1, PropStatus.Open, s"$form: k = 1 satisfies it")
      assertEquals(v("C.other")._1, PropStatus.Open, s"$form: Pos's invariant says nothing of Other's field")
      val assumed = verdicts(s"data Pos:\n    Pos(k: u8)\n    assume prop pos: $form\n")
      assertEquals(assumed("C.q"), (PropStatus.Assumed, List("Pos.pos")), s"$form, assumed")
    }

  test("an invariant written with `self` over several variants is a premise for the variant it speaks of"):
    val two = "data Two:\n    A(x: u8)\n    B\n    prop a: match self:\n        Two.A(x) => x > 0\n        _ => true\n"
    val cap = "cap C:\n    fn c -> Two\n    prop q: forall (t: Two) -> match t:\n        Two.A(x) => x >= 1\n" +
      "        _ => true\n    prop far: forall (t: Two) -> match t:\n        Two.A(x) => x >= 2\n        _ => true\n"
    val v = statuses(two + cap)
    assertEquals(v("C.q"), PropStatus.Proved)
    assertEquals(v("C.far"), PropStatus.Open)
