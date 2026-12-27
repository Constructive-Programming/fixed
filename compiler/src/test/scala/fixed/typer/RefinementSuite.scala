package fixed.typer

import fixed.Main
import fixed.ast.Trees
import fixed.prover.Result
import fixed.util.{DiagCode, Diagnostic, SourceFile}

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
    assertEquals((DiagCode.E107.errorClass, Main.exitCode(List(d))), (11, 11))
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
      "parameter of a top-level fn's function type, and on the result of either, so far"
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
    assert(alias.exists(_.code == DiagCode.E080), s"through an alias the refinement is not a premise: $alias")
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
