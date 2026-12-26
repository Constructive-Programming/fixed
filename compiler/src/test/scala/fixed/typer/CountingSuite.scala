package fixed.typer

import fixed.compileCode
import fixed.util.DiagCode

import TotalitySuite.{accepted, rejected}

/** Rule 7.4.h, point 1: a function that calls itself descends where the distance between the two sides of one comparison
  * is at least 0 at each call and falls in it.
  */
class CountingSuite extends munit.FunSuite:
  private val counting = List(
    "a count up to a parameter" ->
      "fn f(i: u64, n: u64) -> u64 with Overflow = if i >= n: i else: f(i + 1, n)\n",
    "a step past the bound" ->
      "fn f(i: u64, n: u64) -> u64 with Overflow = if i < n: f(i + 2, n) else: i\n",
    "up to a constant, included" ->
      "fn f(i: u64) -> u64 with Overflow = if i > 9: i else: f(i + 1)\n",
    "up to a size" ->
      "fn f(a: RandomAccess of (u64, u64), i: u64) -> u64 with Overflow = if i < a.size(): f(a, i + 1) else: i\n",
    "up to a side" ->
      "fn f(g: Grid of u64, x: u64) -> u64 with Overflow = if x < g.width(): f(g, x + 1) else: x\n",
    "both ends move, by halves" ->
      ("fn f(lo: u64, hi: u64, t: u64) -> u64 with Overflow =\n    if lo >= hi: lo\n    else:\n" +
        "        let mid = lo + (hi - lo) / 2\n        if mid < t: f(mid + 1, hi, t) else: f(lo, mid, t)\n"),
    "both ends move, signed" ->
      "fn f(i: i64, j: i64) -> i64 with Overflow = if i < j: f(i + 1, j - 1) else: i\n",
    "a bound outside the function" ->
      ("fn f(n: u64) -> u64 with Overflow =\n" +
        "    fn go(k: u64) -> u64 with Overflow = if k < n: go(k + 1) else: k\n    go(0)\n"),
    "at other type arguments" ->
      "fn f(a: A is Show, b: B is Show, i: u64) -> u64 with Overflow = if i < 9: f(b, a, i + 1) else: i\n",
    "a product" ->
      "fn f(d: u64, n: u64) -> u64 with Overflow = if d * d > n: d else: f(d + 1, n)\n",
    "a step known to be positive" ->
      "fn f(i: u64, n: u64, s: u64) -> u64 with Overflow = if i < n && s > 0: f(i + s, n, s) else: i\n",
    "in a lambda" ->
      "fn f(i: u64, n: u64) -> u64 with Overflow = if i >= n: 1 else: [1, 2].fold(0, (s, _) -> s + f(i + 1, n))\n",
    "a member of `self`" ->
      ("data D:\n    D(n: u64)\n\ncap C:\n    fn c(i: u64) -> u64 with Overflow\n\nD satisfies C:\n" +
        "    fn c(i: u64) = if i < 9: self.c(i + 1) else: i\n"),
    "a `match` on the condition" ->
      ("fn f(i: u64, n: u64) -> u64 with Overflow =\n    match i < n:\n        true => f(i + 1, n)\n" +
        "        false => i\n"),
    "a `match` on its opposite" ->
      "fn f(i: u64, n: u64) -> u64 with Overflow =\n    match i >= n:\n        true => i\n        _ => f(i + 1, n)\n",
    "a `wrappingAdd` that does not wrap" ->
      "fn f(i: u64, n: u64) -> u64 = if i < n: f(i.wrappingAdd(1), n) else: i\n",
    "a `wrappingSub` that does not wrap" ->
      "fn f(n: u64) -> u64 = if n > 0: f(n.wrappingSub(1)) else: n\n",
    "a shadowed name in an argument" ->
      "fn f(i: u64, n: u64) -> u64 with Overflow =\n    if i >= n: i\n    else:\n        let i = i + 1\n        f(i, n)\n"
  )

  private val open = List(
    "`i` may start above `n`" ->
      "fn f(i: u64, n: u64) -> u64 with Overflow = if i == n: i else: f(i + 1, n)\n",
    "a condition that does not bound `i`" ->
      "fn f(i: u64, n: u64) -> u64 with Overflow = if i < n || i > 3: f(i + 1, n) else: i\n",
    "the bound moves too" ->
      "fn f(i: u64, n: u64) -> u64 with Overflow = if i < n: f(i + 1, n + 1) else: i\n",
    "the step may be 0" ->
      "fn f(i: u64, n: u64, s: u64) -> u64 with Overflow = if i < n: f(i + s, n, s) else: i\n",
    "away from the bound: the type's largest value is none" ->
      "fn f(n: u64) -> u64 with Overflow = if n > 3: f(n + 1) else: n\n",
    "a `let` that hides the bound" ->
      ("fn f(i: u64, n: u64) -> u64 with Overflow =\n    let m = n\n    let n = 9\n" +
        "    if i < n: f(i + 1, m + 1) else: i\n"),
    "a bound made anew in each call" ->
      "fn f(i: u64, k: u64) -> u64 with Overflow =\n    let n = k + i\n    if i < n: f(i + 1, k) else: i\n",
    "two counters, each call by its own distance" ->
      ("fn f(x: u64, y: u64) -> u64 with Overflow =\n    if y >= 9: 0\n    else if x >= 9: f(0, y + 1)\n" +
        "    else: f(x + 1, y)\n"),
    "two counters that set each other back" ->
      "fn f(x: u64, y: u64) -> u64 with Overflow = if x < 9 && y < 9: f(x + 1, 0) + f(0, y + 1) else: 0\n",
    "a `wrappingAdd` that may wrap" ->
      "fn f(i: u64, n: u64) -> u64 = if i <= n: f(i.wrappingAdd(1), n) else: i\n",
    "a `wrappingSub` that may wrap" ->
      "fn f(n: u64) -> u64 = if n > 0: f(n.wrappingSub(2)) else: n\n",
    "the case of a `match` where the condition is false" ->
      ("fn f(i: u64, n: u64) -> u64 with Overflow =\n    match i < n:\n        true => i\n" +
        "        false => f(i + 1, n)\n"),
    "passed as a value" ->
      "fn f(i: u64) -> u64 with Overflow = if i > 9: 0 else: [i + 1].map(f).fold(0, (a, b) -> a + b)\n"
  )

  test("Rule 7.4.h: a distance that is at least 0 and falls at every call is a descent"):
    counting.foreach((_, src) => accepted(src))

  test("Rule 7.4.h: a distance that may be negative, stay or grow is T027"):
    open.foreach((why, src) => assertEquals(rejected(src).map(_.message), List("`f` calls itself"), why))

  test("Rule E3.6.d, item 2: a `match` on a condition states it, as an `if` does"):
    val src = "fn next(i: u64) -> u64 =\n    match i < 9:\n        true => i + 1\n        false => i\n"
    accepted(src)
    val other = src.replace("true", "yes").replace("false", "true").replace("yes", "false")
    assertEquals(compileCode(other).diagnostics.filter(_.isError).map(_.code), List(DiagCode.E080))

  test("Rule 7.4.h: a cycle through two functions has no distance"):
    val bound = "fn f(n: u64) -> u64 with Overflow =\n" +
      "    fn go(k: u64) -> u64 with Overflow = if k < n: f(n + 1) else: k\n    go(0)\n"
    val turns = "fn f(i: u64) -> u64 with Overflow = if i > 9: 0 else: go(i + 1)\n" +
      "fn go(i: u64) -> u64 with Overflow = f(i + 1)\n"
    List(bound, turns).foreach(src =>
      assertEquals(rejected(src).map(_.message), List("`f` and `go` call each other"), src)
    )

  test("the hint of T027 names the distance"):
    val hint = rejected(open.head._2).flatMap(_.suggestion).mkString
    assert(hint.contains("nor that the distance between `i` and `n` is at least 0 and falls at every call"), hint)
