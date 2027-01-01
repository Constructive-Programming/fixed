package fixed.backend

import fixed.backend.Native.list
import fixed.core.render

/** Demand inference over Core (`docs/plans/phase-3.4-qtt.md` 3.4.M2, `spec/quantities.md`
  * Rule Q4.1): per parameter, per part, with exclusivity lost to later uses, keeps and aliasing.
  */
class DemandSuite extends munit.FunSuite:

  /** The demands of every function instance of `code` whose `main` prints `body`. */
  private def demands(code: String, body: String, effects: String = "Console + Overflow"): DemandTable =
    val src = code + s"fn main() -> () with $effects =\n    Console.printLine(($body).show())\n"
    val unit = Native.compiled("<unit>", src)
    val lower = Lower(unit)
    val fns = lower.program.fold(ds => fail(s"lowering failed: $ds"), identity)
    Demands.analyse(lower, fns, unit.symbols.render(_))._2

  private def roots(t: DemandTable, fn: String): List[String] =
    t.params.find(_._1.startsWith(fn)).fold(fail(s"no $fn in ${t.params.keys}"))(_._2.map(_.root.show))

  test("a rebuilt cell is exclusive, the tail it keeps is own, a field read is read"):
    val t = demands(list, "first(bump(L.C(1, L.E)))")
    assertEquals(roots(t, "bump"), List("exclusive"))
    assertEquals(t.params("bump").head.parts, Map(("L", 0) -> Demand.Read, ("L", 1) -> Demand.Own))
    assertEquals(roots(t, "first"), List("read"))
    assert(t.reuses("bump").values.toList.forall(_.startsWith("xs.")), t.reuses("bump"))
    assertEquals(t.reuses("bump").size, 1)

  test("a value only stored is own; an unused parameter is 0; a used scalar is not 0"):
    val code = list + "fn push(xs: L, x: u64, _y: u64) -> L = L.C(x, xs)\n\n"
    val t = demands(code, "first(push(L.E, 1, 2))", "Console")
    assertEquals(roots(t, "push"), List("own", "own", "0"))

  test("exclusive passes through a last use, not through a later use, a keep or an alias"):
    val code = list +
      "fn pass(xs: L) -> L with Overflow = bump(xs)\n\n" +
      "fn later(xs: L) -> u64 with Overflow = first(bump(xs)) + first(xs)\n\n" +
      "fn two(a: L, _b: L) -> L with Overflow = bump(a)\n\n" +
      "fn alias(xs: L) -> L with Overflow = two(xs, xs)\n\n" +
      "fn apart(xs: L) -> L with Overflow = two(xs, L.E)\n\n" +
      "fn keep(xs: L) -> L with Overflow =\n    let c = L.C(1, xs)\n    two(bump(xs), c)\n\n"
    val t = demands(
      code,
      "first(pass(L.E)) + later(L.E) + first(alias(L.E)) + first(apart(L.E)) + first(keep(L.E))"
    )
    assertEquals(roots(t, "pass"), List("exclusive"))
    assertEquals(roots(t, "later"), List("own"))
    assertEquals(roots(t, "alias"), List("own"))
    assertEquals(roots(t, "apart"), List("exclusive"))
    assertEquals(roots(t, "keep"), List("own"))

  test("a value used after a match is not exclusive inside the match's branches"):
    val code = list +
      "fn after(xs: L) -> u64 with Overflow =\n    let y = match xs:\n        L.C(_, _) => first(bump(xs))\n" +
      "        L.E => 0\n    y + first(xs)\n\n"
    assertEquals(roots(demands(code, "after(L.E)"), "after"), List("own"))

  test("derived map: exclusive on the cell and the recursive slot, read on the element, a number"):
    val code = "use std.io.Console\n\nfn upto(n: u64) -> List of u64 =\n" +
      "    List.unfold(0, (i, build) ->\n        if i >= n:\n            List.Nil\n        else:\n" +
      "            List.Cons(i, build(i + 1))\n    )\n\n"
    val src = code +
      "fn sum(xs: List of u64) -> u64 with Overflow = xs.fold(0, (a, x) -> a + x)\n\n" +
      "fn main() -> () with Console + Overflow =\n    Console.printLine(sum(upto(3).map((x) -> x + 1)).show())\n"
    val unit = Native.packaged(Native.compiled("<unit>", src))

    /** Unfused: [[Fusion]] would inline `sum` and build no list. In a package: a program's `map` knows its callbacks. */
    val t = Backend.analyse(unit, fusion = false).fold(ds => fail(s"lowering failed: $ds"), _.demands)
    val map = t.params.get("List of u64.map[u64]").map(_.head).getOrElse(fail(s"${t.params.keys}"))
    assertEquals(map.root, Demand.Excl)
    assertEquals(map.parts, Map(("List of u64", 0) -> Demand.Read, ("List of u64", 1) -> Demand.Excl))

  test("a single-variant value rebuilt after its fields are read is reused without a match"):
    val code = "use std.io.Console\n\ndata P:\n    P(a: u64, b: String)\n\n" +
      "fn swap(p: P) -> P with Overflow = P.P(p.a + 1, p.b)\n\nfn get(p: P) -> u64 = p.a\n\n"
    val t = demands(code, "get(swap(P.P(1, \"x\")))")
    assertEquals(roots(t, "swap"), List("exclusive"))
    assertEquals(roots(t, "get"), List("read"))

  test("Rule MM11.5: that a function builds in a cell says nothing of a variable with the same name in another"):
    def cell(name: String): Atom.Var = Atom.Var(name, CType.Boxed)
    val c = cell("c")
    val head: Atom.Var = Atom.Var("h", CType.Int(64, false))
    def rebuilt(name: String): Fn =
      val made = Expr.Let(cell("y"), Rhs.Con(0, List(head)), Expr.Ret(cell("y")))
      Fn(name, List(c), CType.Boxed, Expr.Let(head, Rhs.Field(c, 0), made))
    val reuses = Demands.untyped(List(rebuilt("f"), rebuilt("g")), Map(("f", "y") -> "c")).run().reuses
    assertEquals((reuses("f"), reuses("g")), (Map("y" -> "c"), Map.empty[String, String]))
