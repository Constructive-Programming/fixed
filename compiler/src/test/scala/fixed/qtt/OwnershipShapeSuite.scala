package fixed.qtt

import fixed.compileCode
import fixed.core.Type
import fixed.diagnostics.DiagCode

class OwnershipShapeSuite extends munit.FunSuite:
  private val base = """use std.io.Console
    |data H:
    |    H(n: u64)
    |H satisfies Resource of Console:
    |    fn release = Console.printLine(self.n.show())
    |data Box of T:
    |    Box(value: T)
    |fn twice(x: T) -> (T, T) = (x, x)
    |""".stripMargin

  test("a third nested Box still carries its concrete ownership and cleanup row"):
    val box = "Box of Box of Box of H"
    val result = compileCode(base + s"fn dup(x: $box) -> ($box, $box) = twice(x)\n")
    assertEquals(result.diagnostics.filter(_.isError).map(_.code), List(DiagCode.E072))
    val s = result.symbols
    val deep = (1 to 12).foldLeft[Type](Type.TypeRef(s.scope("H"), Nil)) { (inner, _) =>
      Type.TypeRef(s.scope("Box"), List(inner))
    }
    assertEquals(Ownership.cleanupRow(deep, s)._1.map(e => s(e.sym).name), List("Console"))

  test("recursive rotation can store a resource several edges away, while a phantom argument stores nothing"):
    val code = base + """data Ring of (A, B, C):
      |    End
      |    More(value: A, next: Ring of (B, C, A))
      |data Phantom of A:
      |    Marker
      |""".stripMargin
    val unit = compileCode(code)
    assertEquals(unit.diagnostics.filter(_.isError), Nil)
    val s = unit.symbols
    val types = Types(s)
    val h = Type.TypeRef(s.scope("H"), Nil)
    val n = Type.PrimType("u64")
    val ring = Type.TypeRef(s.scope("Ring"), List(n, n, h))
    assert(types.concrete(ring))
    assert(types.mandatory(ring))
    assertEquals(Ownership.cleanupRow(ring, s)._1.map(e => s(e.sym).name), List("Console"))
    assert(!types.tracked(Type.TypeRef(s.scope("Phantom"), List(h))))
    assert(!types.tracked(Type.TypeRef(s.scope("Ring"), List(n, n, n))))

  test("generated cleanup keeps a private function's effect in its row through callers"):
    val drop = "fn discard(consume x: H) -> () with Console = ()\n"
    val caller = "fn forward(x: H) -> () with Console = discard(x)\n"
    val ok = compileCode(base + drop + caller)
    assertEquals(ok.diagnostics.filter(d => d.isError || d.code == DiagCode.W081), Nil)
    val bad = compileCode(base + drop + caller + "fn pure() -> () = forward(H.H(3))\n")
    assert(bad.diagnostics.exists(_.code == DiagCode.E080))
    val borrow = compileCode(base + "fn ignore(x: H) -> () with Console = ()\n")
    assert(borrow.diagnostics.exists(_.code == DiagCode.W081))

  test("the walks of the prelude's functions, done once, are those that a program would do again"):
    val code = "data P:\n    P(n: u64)\nP satisfies AffineResource\n" +
      "fn twice(f: u64 -> A, n: u64) -> (A, A) = (f(n), f(n))\n" +
      "fn f(xs: Array of u64) -> String = xs.map((x) -> x / 2).fold(0, (a, x) -> if a < x: x else: a).show()\n"
    val unit = compileCode(code)
    assertEquals(unit.diagnostics.filter(_.isError), Nil)
    val quantities = Quantities(unit, LinearEffects.declaredContracts(unit, unit.symbols))
    val _ = quantities.run()
    val kinds = Some(quantities.handlersTable)
    val (once, again) = (Analysis(unit, Map.empty, kinds), Analysis(unit, Map.empty, kinds, alone = true))
    assert(once.walked.nonEmpty && again.walked.isEmpty)
    val (a, b) = (once.last, again.last)
    assertEquals(a.summaries, b.summaries)
    def same[A](table: Round => java.util.IdentityHashMap[fixed.ast.Tree, A]): Unit =
      assertEquals(table(a).size, table(b).size)
      table(a).forEach((t, found) => assert(table(b).get(t) == found, t.span))
    same(_.byTree)
    same(_.exits)
    same(_.discards)
    same(_.branches)
    same(_.calls)
    same(_.moves)
    same(_.transfers)
    same(_.waits)
    same(_.suppressedAt)
    assert(Analysis(compileCode(base), Map.empty).walked.isEmpty, "a release may change them")

  test("reusable captures constrain generic arguments without rejecting plain instantiations"):
    val later = "fn later(x: A) -> () -> A = () -> x\n"
    val plain = compileCode(base + later + "fn ok() -> () -> u64 = later(3)\n")
    assertEquals(plain.diagnostics.filter(_.isError), Nil)
    val owned = compileCode(base + later + "fn bad(h: H) -> () -> H = later(h)\n")
    assert(owned.diagnostics.exists(_.code == DiagCode.E072))
    val direct = compileCode(base + "fn escape(h: H) -> () -> H = () -> h\n")
    assert(direct.diagnostics.exists(_.code == DiagCode.E085))
