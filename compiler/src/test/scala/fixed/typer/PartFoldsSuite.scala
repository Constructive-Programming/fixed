package fixed.typer

import fixed.compileCode
import fixed.util.DiagCode

/** `Folding` for a type that asks for it (`spec/type_system.md` Rule 7.4.l). What it computes is in
  * `modes/part_folds.fixed`.
  */
class PartFoldsSuite extends munit.FunSuite:

  private def errors(code: String): List[(DiagCode, String)] =
    compileCode(code).diagnostics.filter(_.isError).map(d => (d.code, d.message))

  private val tree = "data Tree of A:\n    Leaf\n    Node(left: Tree of A, value: A, right: Tree of A)\n"
  private val use = "fn sum(t: Tree of u64) -> u64 = t.fold(0, (n, x) -> n.wrappingAdd(x))\n"

  test("a type asks for `Folding`, itself or by a capability that extends it; one that does not has none"):
    assertEquals(errors(tree + "Tree satisfies Folding\n" + use), Nil)
    val named = "cap Named extends Folding:\n    fn name -> String\nTree satisfies Named:\n    fn name = \"t\"\n"
    assertEquals(errors(tree + named + use), Nil)
    assert(errors(tree + use).nonEmpty)

  test("a member that the type writes is taken before the derived one"):
    val own = "Tree satisfies Folding:\n    fn foldRight(init: R, f: (Part, R) -> R) = init\n"
    assertEquals(errors(tree + own + use), Nil)

  test("a field that holds parts where no `Folding` finds them is an error where the type asks"):
    val missing = (DiagCode.T010, "D does not satisfy Folding: missing fold, foldRight")
    List("f: A -> u64", "p: (A, u64)", "s: Two of (A, u64)").foreach { field =>
      val two = "data Two of (X, Y):\n    Two(x: X, y: Y)\nTwo satisfies Folding\n"
      assertEquals(errors(two + s"data D of A:\n    D($field)\nD satisfies Folding\n"), List(missing), field)
    }
    val inner = "data Bag of A:\n    Bag(a: A)\ndata D of A:\n    D(b: Bag of A)\nD satisfies Folding\n"
    assertEquals(errors(inner).map(_._1).distinct.size, 1)

  test("the laws of a program's monoid are owed until it assumes them, those of a capability that extends it too"):
    val laws = List("associates", "zeroLeft", "zeroRight")
    val body = "    Self.fn zero = S.S(0)\n    fn combine(o: S) = S.S(self.n.wrappingSub(o.n))\n"
    def monoid(cap: String) = s"cap Group extends Monoid\ndata S:\n    S(n: u64)\nS satisfies $cap:\n$body"
    List("Monoid", "Group").foreach { cap =>
      assertEquals(errors(monoid(cap)).map(_._1), laws.map(_ => DiagCode.E112), cap)
      assertEquals(errors(monoid(cap) + laws.map(l => s"    assume prop $l\n").mkString), Nil, cap)
    }
