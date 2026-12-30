package fixed.typer

import fixed.compileCode
import fixed.diagnostics.DiagCode
import fixed.diagnostics.DiagCode.{P001, T027, T028, T035, W117, W118}

/** Rule 7.4.h.2: a recursive function is written `rec fn`, and the compiler warns of it. */
class RecursionSuite extends munit.FunSuite:

  private val list = "data L:\n    E\n    C(h: u64, t: L)\n\n"
  private val total =
    "fn total(xs: L) -> u64 with Overflow =\n    match xs:\n        L.C(h, t) => h + total(t)\n        L.E => 0\n"

  /** The diagnostics of the rule in `source`, each with the first word of its message, and any error. */
  private def found(source: String): List[(DiagCode, String)] =
    compileCode(source).diagnostics.toList.filter(d => d.isError || d.code == W117 || d.code == W118)
      .map(d => d.code -> d.message.takeWhile(_ != ' ').filter(_ != '`'))

  test("a recursive function needs `rec`, and is warned of, with the fold that it can be"):
    val u = compileCode(list + "rec " + total)
    assertEquals(found(list + "rec " + total), List(W117 -> "total"))
    val hint = u.diagnostics.find(_.code == W117).flatMap(_.suggestion).getOrElse("")
    assert(hint.endsWith("`xs.fold(() -> …, (h, t) -> …)`"), hint)
    val List(bare) = compileCode(list + total).diagnostics.toList.filter(_.code == T035): @unchecked
    assertEquals((bare.span.start, bare.suggestion.get), (list.length, "write `rec fn total`"))

  test("`Diverge` and a count do not lift the rule; each function of a cycle is marked, and the cycle is one warning"):
    val spin = "fn spin(n: u64) -> u64 with Diverge = spin(n)\n"
    assertEquals(found(spin), List(T035 -> "spin", W117 -> "spin"))
    val even = "fn even(n: u64) -> bool = if n == 0: true else: odd(n - 1)\n"
    val odd = "fn odd(n: u64) -> bool = if n == 0: false else: even(n - 1)\n"
    assertEquals(found("rec " + even + odd), List(T035 -> "odd", W117 -> "even"))
    assertEquals(found("rec " + even + "rec " + odd), List(W117 -> "even"))

  test("members, static ones too, nested functions and modifiers"):
    val size =
      "cap Sz:\n    fn sz -> u64\n\ndata T:\n    F\n    N(l: T)\n\nT satisfies Sz:\n    fn sz = match self:\n" +
        "        T.F => 0\n        T.N(l) => l.sz()\n"
    assertEquals(found(size), List(T035 -> "T.sz", W117 -> "T.sz"))
    assertEquals(found(size.replace("    fn sz = ", "    rec fn sz = ")), List(W117 -> "T.sz"))
    val generic = size.replace("data T:", "data T of A:").replace("N(l: T)", "N(l: T of A)")
    assertEquals(found(generic), List(T035 -> "T.sz", W117 -> "T.sz"))
    assertEquals(found(generic.replace("    fn sz = ", "    rec fn sz = ")), List(W117 -> "T.sz"))
    val made = "cap Mk:\n    Self.fn mk(n: u64) -> Self\n\ndata D:\n    D(n: u64)\n\nD satisfies Mk:\n" +
      "    rec Self.fn mk(n: u64) = if n == 0: D.D(n) else: D.mk(n - 1)\n"
    assertEquals(found(made), List(W117 -> "D.mk"))
    val missing = compileCode(made.replace("rec ", "")).diagnostics.filter(_.code == T035).flatMap(_.suggestion)
    assertEquals(missing.toList, List("write `rec Self.fn mk`"))
    val nested = "pub fn f(n: u64) -> u64 =\n    rec fn go(k: u64) -> u64 = if k == 0: 0 else: go(k - 1)\n    go(n)\n"
    assertEquals(found(nested), List(W117 -> "go"))
    assertEquals(found(list + "fip rec " + total), List(W117 -> "total"))

  test("a call through a bound, a derivation, a member the compiler makes and the prelude's functions do not count"):
    val same = "cap Same:\n    fn same(other: Self) -> bool =\n" +
      "        fn field(a: F is Same, b: F, rest: () -> bool) -> bool = if a.same(b): rest() else: false\n" +
      "        self.foldFieldsWith(other, field, () -> true, (_, _) -> false)\n\nu64 satisfies Same:\n" +
      "    fn same(other: u64) = self == other\n\n"
    assertEquals(found(same + list + "L satisfies Same\n"), Nil)
    assertEquals(found("data Tr of A:\n    F\n    N(l: Tr of A, a: A)\nTr satisfies Folding\n"), Nil)
    assertEquals(found("fn f(n: u64) -> String = n.show()\n"), Nil)

  test("a refused recursion is reported alone; a `rec` that is not needed is a warning, and `rec` is a name elsewhere"):
    assertEquals(found("fn up(n: u64) -> u64 with Overflow = up(n + 1)\n"), List(T027 -> "up"))
    assertEquals(found("cap Sz:\n    fn sz() -> u64 = self.sz()\n"), List(T028 -> "Sz.sz"))
    assertEquals(found("rec fn f(rec: u64) -> u64 = rec\n"), List(W118 -> "f"))
    assertEquals(found("cap Sz:\n    rec fn sz() -> u64\n").map(_._1), List(P001))
