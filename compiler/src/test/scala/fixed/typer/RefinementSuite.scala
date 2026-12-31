package fixed.typer
import fixed.ast.Trees
import fixed.diagnostics.{DiagCode, Diagnostic}
import fixed.prover.Result
import fixed.source.SourceFile

/** Refinements of integer parameters (`spec/effects.md` Rule E3.6.e, "Where a refinement is established"): a premise
  * of the range goals of the body (Rule E3.6.d, item 3), an obligation at each call, proved from what the caller knows
  * or `E107`, and rejected wherever the compiler does not establish it.
  */
class RefinementSuite extends munit.FunSuite, TyperTestSupport:
  private val between =
    "fn between(min: N is Ord, max: N) -> cap of N =\n    prop inRange: min <= Self && Self <= max\n"
  private val positive = "fn positive() -> cap of (N is Numeric + Ord) =\n    prop positive: Self > 0\n"
  private val triple = "fn f(n: u64 is between(0, 1000)) -> u64 = n * 3\n"

  /** The errors and warnings of `code` other than the typer's gap on prop bodies (`T005`). */
  private def diags(code: String, goals: RangeGoals = RangeGoals()): List[Diagnostic] =
    val written = parsed(SourceFile.fromString("<unit>", code))
    val (named, namer) = Namer.index(written)
    val tree = Unfolding(written, named)
    (namer ++ TyperPhase.typeBodies(tree, Namer.index(tree)._1, goals).diags).filter(_.code != DiagCode.T005)

  private def refinementErrors(code: String, goals: RangeGoals = RangeGoals()) =
    diags(code, goals).filter(_.code == DiagCode.E107).map(d => (code.substring(d.span.start, d.span.end), d.message))

  private val notProved = "refinement between(0, 1000) on u64 is not proved here"
  private val upto =
    "fn upto(n: u64) -> List of u64 = List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i + 1)))\n"

  test("`u64 is between(0, 9) + positive()` parses as a bound of the integer type and its refinement calls"):
    parsed(SourceFile.fromString("<unit>", "fn f(n: u64 is between(0, 9) + positive()) -> u64 = n\n")) match
      case Trees.CompilationUnit(List(f: Trees.FnDecl), _) =>
        f.params match
          case List(
                Trees.FnParam(
                  "n",
                  Trees.IsBound(
                    List(
                      Trees.PrimitiveType("u64", _),
                      Trees.RefinementCall("between", List(_, _), _),
                      Trees.RefinementCall("positive", Nil, _)
                    ),
                    _
                  ),
                  None,
                  _
                )
              ) => ()
          case other => fail(s"a refined u64 expected: $other")
      case other => fail(s"one fn expected: $other")

  test("Rule E3.6.d, item 3: a parameter's refinement is a premise of its body's range goals"):
    assertEquals(diags(between + triple), Nil)
    assertEquals(diags(positive + "fn q(x: u64, y: u64 is positive()) -> u64 = x / y\n"), Nil)
    val unrefined = diags(between + "fn f(n: u64) -> u64 = n * 3\n").map(_.code)
    assertEquals(unrefined, List(DiagCode.E080), "without the refinement the multiplication may overflow")
    val wider = diags(between + "fn f(n: u64 is between(0, 18446744073709551615)) -> u64 = n * 3\n").map(_.code)
    assertEquals(wider, List(DiagCode.E080), "a refinement too wide proves nothing")

  test("the obligation is proved from a literal, a guard, another refined parameter and element facts"):
    val calls = List(
      "fn g() -> u64 = f(5) + 1\n",
      "fn k(m: u64) -> u64 = if m <= 1000: f(m) else: 0\n",
      "fn j(m: u64 is between(1, 10)) -> u64 = f(m)\n",
      "fn r(m: u64 is between(0, 1000)) -> u64 = if m == 0: 0 else: r(m - 1)\n",
      "fn e(n: u64) -> List of u64 = if n <= 1001: upto(n).map((x) -> f(x)) else: List.Nil\n" + upto
    )

    /** The callers come first: the refinements and the builder's facts do not depend on the order of declarations. */
    calls.foreach(c => assertEquals(diags(between + c + triple), Nil, c))
    assertEquals(diags(triple + calls(1) + between), Nil, "the generator declared last")
    val two = positive + between + "fn t(a: u64, n: u64 is between(0, 9) + positive()) -> u64 = n * 3\n"
    assertEquals(refinementErrors(two + "fn u() -> u64 = t(5000, 3)\n"), Nil, "the second parameter's refinements")
    assertEquals(
      refinementErrors(two + "fn u() -> u64 = t(3, 0)\n"),
      List("0" ->
        "refinement between(0, 9) + positive() on u64 is not proved here: counterexample: the argument may be 0")
    )

  test("a refinement among the bounds of a type parameter is established at each call, as one of a known type is"):
    val age = between + "fn age(a: N is Numeric + between(0, 1000)) -> N = a\n" +
      "fn fare(a: Distance is between(0, 1000)) -> Distance = a\nfn any(a: is Show + between(0, 1000)) -> String = a.show()\n"
    val bad = "is not proved here: counterexample: the argument may be 2999"
    assertEquals(
      refinementErrors(age + "fn f() -> u64 = age(2999)\nfn g() -> u64 = fare(2999)\nfn h() -> String = any(2999)\n"),
      List(
        "2999" -> s"refinement between(0, 1000) on N $bad",
        "2999" -> s"refinement between(0, 1000) on Distance $bad",
        "2999" -> s"refinement between(0, 1000) on is Show + between(0, 1000) $bad"
      )
    )
    val good = List(
      "fn f() -> u64 = age(29)\n",
      "fn f(m: u64) -> u64 = if m <= 1000: fare(m) else: 0\n",
      "fn f() -> String =\n    let m = 29\n    any(m)\n",
      "fn f(m: u8 is between(0, 9)) -> u8 = age(m)\n",
      "fn f(m: N is Numeric + between(0, 1000)) -> N = age(m)\n"
    )
    good.foreach(c => assertEquals(diags(age + c), Nil, c))
    val open = List(
      "fn f() -> String =\n    let m = 2999\n    any(m)\n",
      "fn f(m: N is Numeric) -> N = age(m)\n",
      "fn f(m: N is Numeric + between(0, 2000)) -> N = age(m)\n",
      "fn f(m: N is Numeric + between(0, 1000), n: N) -> N = age(n)\n",
      "fn f() -> f64 = age(29.5)\n",
      "fn f(m: f64) -> f64 = age(m)\n",
      "fn f() -> String = any(\"x\")\n",
      "fn f(ms: List of u64) -> List of u64 = ms.map(age)\n"
    )
    open.foreach(c => assertEquals(refinementErrors(age + c).size, 1, c))

  test("E107: an integer literal of a data type, which has an order of its own, is no number for the prover"):
    val m = numericData +
      "\nM satisfies Ord:\n    fn compare(other: M) -> is Ordering = other.n.compare(self.n)\n\n" +
      "cap C:\n    fn put(a: N is Numeric + between(0, 9)) -> N\n\n" +
      "fn age(a: N is Numeric + between(0, 9)) -> N = a\nfn eat(m: M) -> M = m\n"
    val calls = List("age(5 is M)", "eat(age(5))", "c.put(5 is M)")
    calls.foreach { call =>
      val found = diags(between + m + s"fn f(c: is C) -> M with Overflow = $call\n").filter(_.isError)
      assertEquals(found.map(_.code), List(DiagCode.E107), s"$call: $found")
    }

  private val composed = "fn from(lo: u64) -> cap of u64 =\n    prop low: lo <= Self\n" +
    "fn percent() -> cap of u64 =\n    prop high: Self <= 100\n    from(1)\n" +
    "fn chance(least: u64) -> cap of u64 = percent() + from(least)\n"

  test("a generator's body may end in a sum of generator calls: it claims what they claim and its own props"):
    val code = composed + "fn left(p: u64 is chance(3)) -> u64 = (100 / p).wrappingAdd(100 - p).wrappingAdd(p - 3)\n"
    assertEquals(diags(code + "fn run() -> bool = left(3) == left(100)\n"), Nil)
    List("2", "101").foreach(n =>
      assertEquals(refinementErrors(s"${code}fn run() -> u64 = left($n)\n").map(_._1), List(n))
    )

  test("T002: a generator made from a function that makes no capability, or from itself"):
    val plain = diags("fn plain() -> u64 = 3\nfn a() -> cap of u64 = plain()\n")
    assertEquals(plain.map(d => (d.code, d.message)), List((DiagCode.T002, "plain makes no capability")))
    val ring = diags("fn a() -> cap of u64 = b()\nfn b() -> cap of u64 = a()\n")
    assertEquals(ring.map(_.message), List("a", "b").map(n => s"$n is made from itself, so it states nothing"))

  test("what is known of an array's elements is known of the element that a fold, a map or a read takes"):
    val small = "fn small() -> cap of u64 =\n    prop under: Self < 5\n"
    val made = "fn made(n: u64) -> Array of u64 = Updating.tabulate(n, (i) -> i % 5)\n"
    val uses = "fn total(a: Array of u64 is small()) -> u64 = a.fold(0, (s, x) -> s.wrappingAdd(x + 1))\n" +
      "fn twice(a: Array of u64 is small()) -> Array of u64 = a.map((x) -> x * 2)\n" +
      "fn read(a: Array of u64 is small(), i: u64) -> u64 with OutOfBounds = a.at(i) + 1\n"
    val own = "fn total(n: u64) -> u64 = made(n).map((x) -> x * 2).fold(0, (s, x) -> s.wrappingAdd(x + 1))\n" +
      "fn read(n: u64, i: u64) -> u64 with OutOfBounds =\n    let a = made(n)\n    a.at(i) + 1\n"
    List(small + uses, made + own, small + made + uses + "fn run(n: u64) -> u64 = total(made(n))\n")
      .foreach(code => assertEquals(diags(code), Nil, code))
    val wide = small + made.replace("% 5", "% 7") + uses + "fn run(n: u64) -> u64 = total(made(n))\n"
    assertEquals(refinementErrors(wide).map(_._1), List("made(n)"))

  test("a type parameter keeps a refinement that names another parameter only if the call passes that one too"):
    val above = "fn above(lo: N is Ord) -> cap of N =\n    prop above: lo < Self\n" +
      "fn g(lo: N is Integral, x: N is above(lo)) -> N = x\n"
    def f(call: String) = refinementErrors(above + s"fn f(lo: N is Integral, x: N is above(lo)) -> N = $call\n").size
    assertEquals(List("g(lo, x)", "g(x, x)", "g(5, x)", "f(5, x)", "f(lo, x)").map(f), List(0, 1, 1, 1, 0))

  test("E107: a refinement of a type parameter where nothing establishes it"):
    val places = List(
      "fn f(xs: is Folding of (N is Numeric + between(0, 9))) -> u64 = 3\n",
      "fn f(g: (N is Show + between(0, 9)) -> String, x: N) -> String = g(x)\n",
      "fn f(a: N is Show + between(0, 9) = 3) -> String = a.show()\n",
      "fn f() -> String =\n    fn g(a: N is Show + between(0, 9)) -> String = a.show()\n    g(3)\n",
      "fn f() -> String = ((a: is Show + between(0, 9)) -> a.show())(3)\n",
      "data D of (N is Show + between(0, 9)):\n    D(x: N)\n",
      "cap C of (N is Numeric + between(0, 9)):\n    fn m -> N\n",
      "cap C:\n    Self.fn m(a: N is Show + between(0, 9)) -> String\n",
      "cap C extends between(0, 9):\n    fn m -> u64\n",
      "effect E:\n    fn op(a: N is Show + between(0, 9)) -> String\n",
      "type Small = Show + between(0, 9)\nfn f(a: N is Small) -> String = a.show()\n",
      "prop p: forall (n: N is Integral + between(0, 9)) -> n == n\n"
    )
    places.foreach { c =>
      val found = refinementErrors(between + c).map(_._2)
      assert(found.sizeIs == 1 && found.head.contains(" on a type parameter is not proved here: "), s"$c: $found")
    }

  test("a refined anonymous result is proved of the body's value"):
    def f(value: String) =
      refinementErrors(between +
        s"fn f() -> is Show + between(0, 9) = $value\nlet a: is Show + between(0, 9) = $value\n")
    assertEquals((f("5").size, f("2999").size), (0, 2))

  test("the diagnostics are those of the last round: an element premise a later round finds proves the call"):
    /** `e` is typed before its builder `upto`, so the first round has no element premise for `x`. */
    val code = between + "fn e(n: u64) -> List of u64 = if n <= 1001: upto(n).map((x) -> f(x)) else: List.Nil\n" +
      upto + triple + "fn bad() -> u64 = f(5000)\n"
    assertEquals(refinementErrors(code), List("5000" -> s"$notProved: counterexample: the argument may be 5000"))

  test("E107: a refuted obligation, at the argument, with a counterexample and what the caller knew"):
    val code = between + "fn h(m: u64, k: u64) -> u64 = if m < k && k < 3000: f(m) else: 0\n" + triple
    val List(d) = diags(code): @unchecked
    assertEquals((d.code, code.substring(d.span.start, d.span.end)), (DiagCode.E107, "m"))
    assertEquals(d.message, s"$notProved: counterexample: the argument may be 2998")
    assertEquals(
      d.suggestion,
      Some("known here: m < k, k < 3000; test the argument with an `if` whose condition the prover reads")
    )
    assertEquals((DiagCode.E107.errorClass, Diagnostic.exitCode(List(d))), (11, 11))
    assertEquals(
      refinementErrors(between + "fn h() -> u64 = f(2000)\n" + triple),
      List("2000" -> s"$notProved: counterexample: the argument may be 2000")
    )

  test("E107: an obligation open within the budget says so, and is recorded like a range goal"):
    val code = between + "fn k(m: u64, b: u64) -> u64 = if m <= b && b <= 1000: f(m) else: 0\n" +
      "fn f(n: u64 is between(0, 1000)) -> u64 = n\n"
    val small = RangeGoals(budget = 1)
    assertEquals(refinementErrors(code, small), List("m" -> s"$notProved: not proved within the budget of 1 steps"))
    val full = RangeGoals()
    assertEquals(refinementErrors(code, full), Nil)
    val without = RangeGoals()
    val _ = diags(code.replace("f(m)", "m"), without)
    val added = full.decided.filterNot(without.decided.contains).map(_._2)
    assert(added match { case List(Result.Proved(_)) => true; case _ => false }, s"one goal more, proved: $added")
    val calls = java.util.concurrent.atomic.AtomicInteger()
    val counting = (ob: fixed.prover.Obligation, n: Long) =>
      val _ = calls.incrementAndGet()
      fixed.prover.Prover.prove(ob, n)
    val replayed = RangeGoals(counting, recorded = full.decided.toMap)
    assertEquals((refinementErrors(code, replayed), calls.get), (Nil, 0), "props.lock's results, not the prover's")

  test("a refuted obligation read back from props.lock, which keeps no countermodel, is still E107"):
    val code = between + triple + "fn h(m: u64) -> u64 = f(m)\n"
    val first = RangeGoals()
    val _ = diags(code, first)
    val lock = first.decided.map {
      case (k, Result.Refuted(_, n, _)) => k -> Result.Refuted(Map.empty, n)
      case other                        => other
    }
    assertEquals(refinementErrors(code, RangeGoals(recorded = lock.toMap)), List("m" -> s"$notProved: refuted"))

  test("a refinement the compiler cannot establish is never trusted: the overflow check stays or the program fails"):
    /** Trusting `f`'s refinement would compile `n * 3` without its check, and `h(u64.max)` would wrap. */
    val unbounded = between + triple + "fn h(m: u64) -> u64 = f(m)\n"
    assertEquals(
      refinementErrors(unbounded),
      List("m" -> s"$notProved: counterexample: the argument may be 18446744073709551615")
    )
    val asValue = between + triple + "fn h() -> u64 =\n    let q = f\n    q(3)\n"
    val value = "refinement between(0, 1000) on parameter n of f is not proved here: f is used as a value, and a " +
      "refinement is established only at a call by name"
    assertEquals(refinementErrors(asValue), List("f" -> value), "named as a value, `f` could be called with anything")
    val passed = List("fn h(m: u64) -> u64 = m |> f\n", "fn h(xs: List of u64) -> List of u64 = xs.map(f)\n")
    passed.foreach(c => assertEquals(refinementErrors(between + triple + c), List("f" -> value), c))
    val nowhere = "refinement between(0, 9) on u64 is not proved here: the compiler establishes a refinement by " +
      "generator calls only on a parameter of a top-level fn or of a capability's method, without a default, on a " +
      "parameter of the function type of one or of a static member's, and on the result of a top-level fn or of a " +
      "method, so far"
    val elsewhere = List(
      "fn r(f: () -> u64 is between(0, 9)) -> u64 = f()\n" -> "u64 is between(0, 9)",
      "fn d(n: u64 is between(0, 9) = 5) -> u64 = n\n" -> "u64 is between(0, 9)",
      "fn l() -> u64 = ((n: u64 is between(0, 9)) -> n * 3)(9000)\n" -> "u64 is between(0, 9)",
      "fn o() -> u64 =\n    fn i(n: u64 is between(0, 9)) -> u64 = n\n    i(3)\n" -> "u64 is between(0, 9)",
      "data D:\n    D(x: u64 is between(0, 9))\n" -> "u64 is between(0, 9)",
      "fn g(n: N is u64 + between(0, 9)) -> u64 = 3\n" -> "N is u64 + between(0, 9)"
    )

    /** A type's span runs to the token after it, as the parser's spans do. */
    elsewhere.foreach((c, at) =>
      assertEquals(refinementErrors(between + c).map((t, m) => (t.startsWith(at), m)), List(true -> nowhere), c)
    )
    val alias = diags(between + "type Small = u64 + between(0, 9)\nfn f(n: Small) -> u64 = n * 3\n")
    assert(!alias.exists(_.code == DiagCode.E107), s"an alias names a refined type: $alias")
    assert(alias.exists(_.code == DiagCode.T002), s"an alias of a refined type has no value yet: $alias")
    val unknown = between + "fn s(n: u64 is between(0, 9)) -> u64 = n\nfn t(m: u64) -> u64 = if m < 5: s(m) else: 0\n" +
      "fn odd() -> cap of (N is Numeric + Eq) =\n    prop odd: self.wrappingMul(3) == 1\nfn o(n: u64 is odd()) -> u64 = n * 3\n" +
      "fn p() -> u64 = o(3)\n"
    assertEquals(
      diags(unknown).map(d => (d.code, unknown.substring(d.span.start, d.span.end), d.message)).sortBy(_._1.ordinal),
      List(
        (DiagCode.E080, "n * 3", "effect Overflow is not declared by o"),
        (
          DiagCode.E107,
          "3",
          "refinement odd() on u64 is not proved here: in a prop of odd, `.wrappingMul` is outside the fragment"
        )
      ),
      "a prop outside the fragment is neither a premise nor proved"
    )
    val generic = between + "fn odd() -> cap of (N is Numeric + Eq) =\n    prop odd: Self % 2 == 1\n"
    assertEquals(
      diags(generic).map(d => (d.code, d.message)),
      List((DiagCode.E103, "`%` on N in a prop may perform Overflow and DivideByZero: N has no range the prover knows"))
    )
