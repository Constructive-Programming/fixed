package fixed.typer

import fixed.compileCode
import fixed.diagnostics.DiagCode

import TotalitySuite.{accepted, rejected}

/** Rule 7.4.h, point 1: a cycle descends where measures made of its parameters, as the distance between the two sides of
  * a comparison, leave no cycle of calls at which none falls from 0 or above.
  */
class CountingSuite extends munit.FunSuite:
  private val counting = List(
    "a count up to a parameter" ->
      "rec fn f(i: u64, n: u64) -> u64 with Overflow = if i >= n: i else: f(i + 1, n)\n",
    "a step past the bound" ->
      "rec fn f(i: u64, n: u64) -> u64 with Overflow = if i < n: f(i + 2, n) else: i\n",
    "up to a constant, included" ->
      "rec fn f(i: u64) -> u64 with Overflow = if i > 9: i else: f(i + 1)\n",
    "up to a size" ->
      "rec fn f(a: RandomAccess of (u64, u64), i: u64) -> u64 with Overflow = if i < a.size(): f(a, i + 1) else: i\n",
    "up to a side" ->
      "rec fn f(g: Grid of u64, x: u64) -> u64 with Overflow = if x < g.width(): f(g, x + 1) else: x\n",
    "both ends move, by halves" ->
      ("rec fn f(lo: u64, hi: u64, t: u64) -> u64 with Overflow =\n    if lo >= hi: lo\n    else:\n" +
        "        let mid = lo + (hi - lo) / 2\n        if mid < t: f(mid + 1, hi, t) else: f(lo, mid, t)\n"),
    "both ends move, signed" ->
      "rec fn f(i: i64, j: i64) -> i64 with Overflow = if i < j: f(i + 1, j - 1) else: i\n",
    "a bound outside the function" ->
      ("fn f(n: u64) -> u64 with Overflow =\n" +
        "    rec fn go(k: u64) -> u64 with Overflow = if k < n: go(k + 1) else: k\n    go(0)\n"),
    "at other type arguments" ->
      "rec fn f(a: A is Show, b: B is Show, i: u64) -> u64 with Overflow = if i < 9: f(b, a, i + 1) else: i\n",
    "a product" ->
      "rec fn f(d: u64, n: u64) -> u64 with Overflow = if d * d > n: d else: f(d + 1, n)\n",
    "a step known to be positive" ->
      "rec fn f(i: u64, n: u64, s: u64) -> u64 with Overflow = if i < n && s > 0: f(i + s, n, s) else: i\n",
    "in a lambda" ->
      "rec fn f(i: u64, n: u64) -> u64 with Overflow = if i >= n: 1 else: [1, 2].fold(0, (s, _) -> s + f(i + 1, n))\n",
    "a member of `self`" ->
      ("data D:\n    D(n: u64)\n\ncap C:\n    fn c(i: u64) -> u64 with Overflow\n\nD satisfies C:\n" +
        "    rec fn c(i: u64) = if i < 9: self.c(i + 1) else: i\n"),
    "a `match` on the condition" ->
      ("rec fn f(i: u64, n: u64) -> u64 with Overflow =\n    match i < n:\n        true => f(i + 1, n)\n" +
        "        false => i\n"),
    "a `match` on its opposite" ->
      "rec fn f(i: u64, n: u64) -> u64 with Overflow =\n    match i >= n:\n        true => i\n        _ => f(i + 1, n)\n",
    "a `wrappingAdd` that does not wrap" ->
      "rec fn f(i: u64, n: u64) -> u64 = if i < n: f(i.wrappingAdd(1), n) else: i\n",
    "a `wrappingSub` that does not wrap" ->
      "rec fn f(n: u64) -> u64 = if n > 0: f(n.wrappingSub(1)) else: n\n",
    "a `let` of a size" ->
      ("rec fn f(a: RandomAccess of (u64, u64), i: u64) -> u64 with Overflow =\n    let n = a.size()\n" +
        "    if i < n: f(a, i + 1) else: i\n"),
    "a `let` that hides a parameter" ->
      ("rec fn f(i: u64, n: u64) -> u64 with Overflow =\n    let m = n\n    let n = 9\n" +
        "    if i < n: f(i + 1, m + 1) else: i\n"),
    "two counters" ->
      ("rec fn f(x: u64, y: u64) -> u64 with Overflow =\n    if y >= 9: 0\n    else if x >= 9: f(0, y + 1)\n" +
        "    else: f(x + 1, y)\n"),
    "three counters" ->
      ("rec fn f(x: u64, y: u64, z: u64, n: u64) -> u64 with Overflow =\n    if z >= n: 0\n" +
        "    else if y >= n: f(0, 0, z + 1, n)\n    else if x >= n: f(0, y + 1, z, n)\n    else: f(x + 1, y, z, n)\n"),
    "two counters that fall, one set to what a call returns" ->
      ("rec fn f(m: u64, n: u64) -> u64 with Overflow =\n    if m == 0: n + 1\n    else if n == 0: f(m - 1, 1)\n" +
        "    else: f(m - 1, f(m, n - 1))\n"),
    "two functions, one with a test" ->
      ("rec fn f(i: u64) -> u64 with Overflow = if i > 9: 0 else: g(i + 1)\n" +
        "rec fn g(i: u64) -> u64 with Overflow = f(i + 1)\n"),
    "three functions, the counter in other positions" ->
      ("rec fn f(i: u64, n: u64) -> u64 with Overflow = if i >= n: 0 else: g(n, i)\n" +
        "rec fn g(n: u64, i: u64) -> u64 with Overflow = h(i, n + 1)\n" +
        "rec fn h(i: u64, n: u64) -> u64 with Overflow = f(i + 1, n - 1)\n"),
    "two functions, a counter for each" ->
      ("rec fn f(y: u64, h: u64, w: u64) -> u64 with Overflow = if y >= h: 0 else: g(0, y, h, w)\n" +
        "rec fn g(x: u64, y: u64, h: u64, w: u64) -> u64 with Overflow =\n" +
        "    if x >= w: f(y + 1, h, w) else: g(x + 1, y, h, w)\n"),
    "two lists, merged" ->
      ("rec fn f(xs: List of u64, ys: List of u64) -> List of u64 =\n    match xs:\n        List.Nil => ys\n" +
        "        List.Cons(x, t) => match ys:\n            List.Nil => xs\n            List.Cons(y, u) =>\n" +
        "                if x < y: List.Cons(x, f(t, ys)) else: List.Cons(y, f(xs, u))\n"),
    "a counter for each element of a list" ->
      ("rec fn f(xs: List of u64, i: u64, n: u64) -> u64 with Overflow =\n    match xs:\n        List.Nil => 0\n" +
        "        List.Cons(x, t) => if i < n: x + f(xs, i + 1, n) else: f(t, 0, n)\n"),
    "a list for each step of a counter" ->
      ("rec fn f(xs: List of u64, i: u64, n: u64) -> u64 with Overflow =\n    if i >= n: 0\n    else:\n" +
        "        match xs:\n            List.Nil => f([1, 2], i + 1, n)\n            List.Cons(_, t) => f(t, i, n)\n"),
    "two functions that divide" ->
      "rec fn f(n: u64) -> u64 = g(n / 2)\nrec fn g(n: u64) -> u64 = if n == 0: 0 else: f(n / 3)\n",
    "a step below 0" ->
      "rec fn f(n: i64) -> i64 with Overflow = if n > 0: f(n - 2) else: n\n",
    "a range that one end or the other makes smaller" ->
      ("rec fn f(i: u64, n: u64, low: bool) -> u64 =\n" +
        "    if i < n: f(if low: i + 1 else: i, if low: n else: n - 1, low) else: i\n"),
    "a shadowed name in an argument" ->
      "rec fn f(i: u64, n: u64) -> u64 with Overflow =\n    if i >= n: i\n    else:\n        let i = i + 1\n        f(i, n)\n"
  )

  /** Counters that no test stops in time: the addition or the subtraction aborts at the end of the type. */
  private val aborting = List(
    "`i` may start above `n`" ->
      "rec fn f(i: u64, n: u64) -> u64 with Overflow = if i == n: i else: f(i + 1, n)\n",
    "the bound moves too" ->
      "rec fn f(i: u64, n: u64) -> u64 with Overflow = if i < n: f(i + 1, n + 1) else: i\n",
    "away from the bound" ->
      "rec fn f(n: u64) -> u64 with Overflow = if n > 3: f(n + 1) else: n\n",
    "no test" -> "rec fn f(n: u8) -> ! with Overflow = f(n + 1)\n",
    "no test, below 0" -> "rec fn f(n: i8) -> ! with Overflow = f(n - 1)\n",
    "past the test, below 0" -> "rec fn f(n: i64) -> i64 with Overflow = if n == 0: 0 else: f(n - 1)\n",
    "two functions" ->
      "rec fn f(i: i64) -> i64 with Overflow = go(i + 1)\nrec fn go(i: i64) -> i64 with Overflow = f(i + 1)\n"
  )

  private val open = List(
    "the step may be 0" ->
      "rec fn f(i: u64, n: u64, s: u64) -> u64 with Overflow = if i < n: f(i + s, n, s) else: i\n",
    "a counter set back while no other moves on" ->
      ("rec fn f(x: u64, y: u64) -> u64 with Overflow =\n    if y >= 9: 0\n    else if x >= 9: f(0, y)\n" +
        "    else: f(x + 1, y)\n"),
    "two counters that set each other back" ->
      "rec fn f(x: u64, y: u64) -> u64 with Overflow = if x < 9 && y < 9: f(x + 1, 0) + f(0, y + 1) else: 0\n",
    "a `wrappingAdd` that may wrap" ->
      "rec fn f(i: u64, n: u64) -> u64 = if i <= n: f(i.wrappingAdd(1), n) else: i\n",
    "a `wrappingSub` that may wrap" ->
      "rec fn f(n: u64) -> u64 = if n > 0: f(n.wrappingSub(2)) else: n\n",
    "a list and a counter that set each other back" ->
      ("rec fn f(xs: List of u64, i: u64) -> u64 with Overflow =\n    match xs:\n        List.Nil => 0\n" +
        "        List.Cons(_, t) => if i < 9: f([1, 2], i + 1) else: f(t, 0)\n"),
    "passed as a value" ->
      "rec fn f(i: u64) -> u64 with Overflow = if i > 9: 0 else: [i + 1].map(f).fold(0, (a, b) -> a + b)\n"
  )

  test("Rule 7.4.h: a distance that is at least 0 and falls at every call is a descent"):
    counting.foreach((_, src) => accepted(src))

  test("Rule 7.4.h: a counter that only rises, or only falls, ends by its abort, which its row names"):
    aborting.foreach { (_, src) =>
      accepted(src)
      assertEquals(
        compileCode(src.replace(" with Overflow", "")).diagnostics.filter(_.isError).map(_.code).distinct,
        List(DiagCode.E080),
        src
      )
    }

  test("Rule 7.4.h: a counter that may stay, wrap or go back is T027"):
    assertEquals(open.filter((_, src) => rejected(src).map(_.message) != List("`f` calls itself")).map(_._1), Nil)

  test("Rule E3.6.d, item 2: a `match` on a condition states it, as an `if` does"):
    val src = "fn next(i: u64) -> u64 =\n    match i < 9:\n        true => i + 1\n        false => i\n"
    accepted(src)
    val other = src.replace("true", "yes").replace("false", "true").replace("yes", "false")
    assertEquals(compileCode(other).diagnostics.filter(_.isError).map(_.code), List(DiagCode.E080))

  test("Rule 7.4.h: a cycle of functions where each measure rises at a call is T027"):
    List(
      "a bound that the cycle binds again, and a function that ends alone" ->
        ("rec fn f(n: u64) -> u64 with Overflow =\n" +
          "    rec fn go(k: u64) -> u64 with Overflow = if k < n: f(k + 1) else: go(k - 1)\n    go(n)\n"),
      "one goes back what the other goes on" ->
        ("rec fn f(n: u64) -> u64 with Overflow = if n == 0: 0 else: go(n - 1)\n" +
          "rec fn go(n: u64) -> u64 with Overflow = f(n + 1)\n"),
      "each sets the other's counter back" ->
        ("rec fn f(i: u64, j: u64) -> u64 with Overflow = if i < 9: go(i + 1, 0) else: 0\n" +
          "rec fn go(i: u64, j: u64) -> u64 with Overflow = if j < 9: f(0, j + 1) else: 0\n")
    ).foreach((why, src) =>
      assertEquals(rejected(src).map(_.message), List("`f` and `go` call each other"), why)
    )

  test("the hint of T027 says what the prover did not show of an integer"):
    val hint = rejected(open.head._2).flatMap(_.suggestion).mkString
    assert(
      hint.contains("less than the parameter in that position at every call, or greater at every call: test it"),
      hint
    )
