package fixed.typer

import fixed.compileCode
import fixed.util.DiagCode
import fixed.util.DiagCode.*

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

  test("what is known of another value's size, or of its reads, holds only of the built-in array"):
    val body = "    let z = zeros(4)\n    if a.size() == z.size(): a.set(3, 1) else: a"
    refused(
      s"fn f(a: Own) -> Own =\n$body" -> List(E107 -> "3"),
      "fn f(a: Own, x: C is DenseIndexed of (u64, u64), i: u64) -> Own with OutOfBounds =\n    let v = x.at(i)\n" +
        "    if x.size() == a.size(): a.set(i, v) else: a" -> List(E107 -> "i")
    )

  test("a type that satisfies `Updating` takes no premise from the index of its `set`, and proves its own"):
    def own(set: String) =
      s"""data Boxed:
         |    Boxed(cells: Array of u64)
         |
         |Boxed satisfies Updating of (u64, u64):
         |    fn size = self.cells.size()
         |    fn get(i: u64) = self.cells.get(i)
         |    Self.fn tabulate(_n: u64, _f: u64 -> u64) = unreachable("not built here")
         |    fn set(i: u64, v: u64) = $set
         |""".stripMargin
    accepted(own("if i < self.cells.size(): Boxed.Boxed(self.cells.set(i, v)) else: self"))
    refused(
      own("Boxed.Boxed(self.cells.set(i, v))") -> List(E107 -> "i"),
      own("if i < self.size(): Boxed.Boxed(self.cells.set(i, v)) else: self") -> List(E107 -> "i"),
      own("self") + "fn f(b: Boxed) -> Boxed = b.set(0, 1)" -> List(E107 -> "0")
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

  test("a refinement is proved only at a call, and only on a method's parameter"):
    refused(
      "fn f(a: Own) -> (u64, u64) -> Own = a.set" -> List(E107 -> "a.set"),
      "cap Low:\n    fn low -> u64 is below(3)" -> List(E107 -> "u64 is below(3)"),
      "cap Low:\n    Self.fn low(n: u64 is below(3)) -> Self" -> List(E107 -> "u64 is below(3))"),
      "cap Low:\n    fn low(f: (u64 is below(3)) -> u64) -> Self" -> List(E107 -> "u64 is below(3))")
    )
