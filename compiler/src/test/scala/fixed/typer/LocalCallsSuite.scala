package fixed.typer

import fixed.util.DiagCode

/** What a local function knows from its calls (`spec/effects.md` Rule E3.6.e.14), and the code after an early abort
  * (Rule E3.6.d, item 2): the body of `fn a` performs no `Overflow`, or it does.
  */
class LocalCallsSuite extends munit.FunSuite, TyperTestSupport:

  private val below = "fn below(a: Array of u64) -> cap of u64 =\n    prop b: Self < a.size()\n\n" +
    "fn read(a: Array of u64, k: u64 is below(a)) -> u64 = k\n\n" +
    "data Span:\n    Span(lo: u64, hi: u64)\n\n    prop ordered: forall (s: Self) -> s.lo <= s.hi\n\n"

  private def errors(body: String, row: String): List[DiagCode] =
    val src = below + s"fn a(xs: Array of u64, i: u64, n: u64) -> u64$row =\n" +
      body.linesIterator.map("    " + _).mkString("", "\n", "\n")
    typedUnit(src).diags.filter(_.isError).map(_.code).distinct

  private def proved(what: String, row: String = "")(body: String): Unit =
    assertEquals(errors(body, row), Nil, s"$what\n$body")

  private def kept(what: String, row: String = "", code: DiagCode = DiagCode.E080)(body: String): Unit =
    assertEquals(errors(body, row), List(code), s"$what\n$body")

  test("what holds at each call holds in the function"):
    proved("both calls")("let f = (k: u64) -> k + 1\nif i < n: f(i) else: if n > 0: f(n - 1) else: 0")
    proved("a call in another local function")(
      "fn go(k: u64) -> u64 = k + 1\nlet on = (m: u64) -> go(m)\nif i < n: on(i) else: 0"
    )
    proved("the size of an argument")("let f = (ys: Array of u64) -> ys.size() - i\nif i < xs.size(): f(xs) else: 0")
    proved("around the declaration")("if i < n:\n    fn go(k: u64) -> u64 = k.wrappingAdd(i + 1)\n    go(1)\nelse: 0")
    proved("a call of itself proves it too", " with Diverge")(
      "rec fn go(k: u64) -> u64 with Diverge = if k + 1 < n: go(k + 1) else: k\nif 0 < n: go(0) else: 0"
    )

  test("so do refinements and invariants, and each parameter has its own argument"):
    proved("a refinement")("let f = (k: u64) -> read(xs, k)\nif i < xs.size(): f(i) else: 0")
    kept("a refinement", code = DiagCode.E107)("let f = (k: u64) -> read(xs, k)\nif i < xs.size(): f(n) else: 0")
    proved("an invariant")("let f = (k: u64) -> Span.Span(k, n)\nif i < n: f(i).lo else: 0")
    kept("an invariant", code = DiagCode.E111)("let f = (k: u64) -> Span.Span(k, n)\nif i < n: f(n).lo else: f(i).lo")
    proved("after a parameter without a name")("let f = (_: u64, k: u64) -> k + 1\nif i < n: f(n, i) else: 0")
    kept("the argument of the one without a name")("let f = (_: u64, k: u64) -> k + 1\nif i < n: f(i, n) else: 0")
    proved("a call of itself that passes an array on", " with Diverge")(
      "rec fn go(ys: Array of u64, k: u64) -> u64 with Diverge =\n" +
        "    if k + 1 < ys.size(): go(ys, k + 1) else: read(ys, k)\nif 0 < xs.size(): go(xs, 0) else: 0"
    )

  test("a call at another type than the function was called at says nothing of its own"):
    kept("a call of itself", " with Diverge")(
      "rec fn go(k: N is Integral, m: u64) -> N with Diverge =\n" +
        "    let _ = if m > 0: go((127 is i8), m - 1).show() else: \"\"\n    k + 1\nif i < 9: go(i, 1) else: 0"
    )

  test("a function that is called more than 16 times learns nothing"):
    def calls(n: Int) =
      s"let f = (k: u64) -> k + 1\nif i < n: ${List.fill(n)("f(i)").reduce((a, b) => s"$a.wrappingAdd($b)")} else: 0"
    proved("16")(calls(16))
    kept("17")(calls(17))

  test("an error of another kind elsewhere hides no call"):
    kept("the type of `nope`", code = DiagCode.T001)("let f = (k: u64) -> k + 1\nif i < n: f(i) else: nope")

  test("one call that does not prove it is enough"):
    kept("the second call")("let f = (k: u64) -> k + 1\nlet x = if i < n: f(i) else: 0\nf(n)")
    kept("a call of itself", " with Diverge")(
      "rec fn go(k: u64) -> u64 with Diverge = if k > n: go(k + 1) else: go(k + 1)\nif i < n: go(i) else: 0"
    )
    kept("a run is not the one that started it", " with Diverge")(
      "rec fn go(k: u64, m: u64) -> u64 with Diverge =\n    rec fn on(j: u64) -> u64 with Diverge = go(j, m)\n" +
        "    if k < m: on(m) else: k + 1\ngo(i, n)"
    )
    kept("a name that hides the captured one")(
      "fn go(k: u64) -> u64 =\n    let i = n\n    i + k\nif i < n: go(0).wrappingAdd(go(1)) else: 0"
    )

  test("a use that is no call, or no call at all, gives nothing"):
    kept("passed on")("let f = (k: u64) -> k + 1\nlet ys = [n].map(f)\nif i < n: f(i) else: ys.size()")
    kept("another name")("let f = (k: u64) -> k + 1\nlet g = f\nif i < n: f(i) else: g(n)")
    kept("a pipe")("let f = (k: u64) -> k + 1\nif i < n: i |> f else: 0")
    kept("not used")("fn go(k: u64) -> u64 = k + 1\ni")

  test("a nested function keeps the effect that one call does not prove, and the others lose it"):
    val go = "fn go(k: u64) -> u64 with Overflow = k.wrappingAdd(i + 1)\n"
    kept("a call without the condition")(go + "if i < n: go(1) else: go(2)")
    proved("the effect is handled there")(
      go + "let x = handle go(2):\n    Overflow.overflow() => 0\n    return(v) => v\nif i < n: go(1) else: x"
    )

  test("the code after an `if` with a branch that does not return knows the other's condition"):
    val fail = " with Fail of u64"
    proved("the second branch", fail)("let _ = if i >= n: Fail.fail(1) else: 0\ni + 1")
    proved(
      "one after another",
      fail
    )("let _ = if n == 0: Fail.fail(1) else: if i >= n: Fail.fail(2) else: 0\nn - 1 - i")
    proved("the name it had", fail)("let j = if i < n: i else: Fail.fail(1)\ni + 1 - (j - j)")
    kept("a name that hides the one of the test", fail)("let i = if i < n: n else: Fail.fail(1)\ni + 1")
    kept("the wrong way", fail)("let _ = if i < n: Fail.fail(1) else: 0\ni + 1")
    kept("both return")("let _ = if i < n: 0 else: 1\ni + 1")
    kept("not certain", fail)("let _ = if i < n: 0 else: if n > 5: Fail.fail(1) else: 2\ni + 1")
    kept("a handler goes on")(
      "let _ = handle (if i < n: 0 else: Fail.fail(1)):\n    Fail.fail(e) => e\n    return(v) => v\ni + 1"
    )
