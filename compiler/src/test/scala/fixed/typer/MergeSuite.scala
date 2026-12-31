package fixed.typer

import fixed.ast.Trees
import fixed.compileCode
import fixed.diagnostics.DiagCode
import fixed.prover.{PropStatus, Prover, Result, Unread}

/** The merge item, step 2 of the resolution and the equivalence of two bodies (`spec/type_system.md` Rules 6.2.b,
  * 6.2.c, 6.2.g and 6.2.h), through the typer and the static prover.
  */
class MergeSuite extends munit.FunSuite, TyperTestSupport:

  private val caps =
    "cap Sized:\n    fn size -> u64\ncap Buffer:\n    fn size -> u64\ndata Ring:\n    Ring(n: u64, m: u64)\n" +
      "fn helper(r: Ring) -> u64 = r.m\n"

  private val merging = "fn total(x: is Sized + {Buffer size == Sized.size}) -> u64 = x.size\n" +
    "fn main() -> u64 = total(Ring.Ring(7, 7))\n"

  /** `Ring` with the bodies `sized` and `buffer`, and `extra` in its satisfaction of `Buffer`. */
  private def ring(sized: String, buffer: String, extra: String = ""): String =
    caps + s"Ring satisfies Sized:\n    fn size = $sized\nRing satisfies Buffer:\n    fn size = $buffer\n" +
      extra.linesIterator.map("    " + _ + "\n").mkString

  private def errors(code: String) = compileCode(code).diagnostics.filter(_.isError).map(d => (d.code, d.span.start))

  /** `code` compiled with the equivalence left to its `assume`. */
  private def unread(code: String) = fixed.driver.Compiler.compile(
    fixed.driver.CompilationUnit(fixed.source.SourceFile.fromString("<unit>", code), prover = Unread.prove)
  )

  private def statuses(code: String) = compileCode(code).props.map(v => v.name -> v.status)

  test("a merge item with a proved equivalence compiles; the short form is proved from the two bodies"):
    val code = ring("self.n", "self.n", "prop size == Sized.size") + merging
    assertEquals(errors(code), Nil)
    assertEquals(statuses(code), List("Ring.Buffer.size==Sized.size" -> PropStatus.Proved))

  test("the written-out form, either side first, counts as the short form; a prop of another shape does not"):
    val written = "prop same: forall (r: Ring) -> Sized.size(r) == Buffer.size(r)"
    assertEquals(errors(ring("self.n", "self.n", written) + merging), Nil)
    assertEquals(statuses(ring("self.n", "self.n", written) + merging), List("Ring.Buffer.same" -> PropStatus.Proved))
    val reversed = ring("self.n", "self.n", "prop same: forall (r: Ring) -> Buffer.size(r) == Sized.size(r)")
    assertEquals(statuses(reversed + merging), List("Ring.Buffer.same" -> PropStatus.Proved))
    assertEquals(errors(reversed + merging), Nil)
    val guarded =
      ring("self.n", "self.n", "prop same: forall (r: Ring) suchThat r.n > 3 -> Sized.size(r) == Buffer.size(r)")
    assertEquals(errors(guarded + merging), List((DiagCode.E108, (guarded + merging).indexOf("Ring.Ring(7"))))

  test("an assumed equivalence compiles and counts as assumed"):
    val code = ring("self.n", "helper(self)", "assume prop size == Sized.size") + merging
    val unit = unread(code)
    assertEquals(unit.diagnostics.filter(_.isError), Nil)
    assertEquals(unit.props.map(v => v.name -> v.status), List("Ring.Buffer.size==Sized.size" -> PropStatus.Assumed))
    assertEquals(statuses(code), List("Ring.Buffer.size==Sized.size" -> PropStatus.Failed), "`m` is not `n`")

  test("an open equivalence, or none, rejects the type at the call with E108 naming the missing proof"):
    val open = ring("self.n", "helper(self)", "prop size == Sized.size") + merging
    val unit = unread(open)
    assertEquals(unit.diagnostics.filter(_.isError).map(_.code), List(DiagCode.E108))
    val e = unit.diagnostics.find(_.code == DiagCode.E108).get
    assertEquals(e.span.start, open.indexOf("Ring.Ring(7"))
    assert(e.message.endsWith("prop Ring.Buffer.size==Sized.size is open"), e.message)
    assertEquals(e.suggestion.map(_.contains("`prop size == Sized.size`")), Some(true))
    val none = ring("self.n", "self.n") + merging
    assertEquals(errors(none), List((DiagCode.E108, none.indexOf("Ring.Ring(7"))))
    assertEquals(
      compileCode(none).diagnostics.filter(_.isError).map(_.message),
      List(
        "Ring is passed where Buffer.size and Sized.size are one member, without a proof that they are equivalent on it"
      )
    )

  test("a failed equivalence does not count"):
    val code = ring("self.n", "self.m", "prop size == Sized.size") + merging

    /** The prover refutes the equivalence, whose functions name bodies, and proves the rest as usual. */
    val refuted = fixed.driver.CompilationUnit(
      fixed.source.SourceFile.fromString("<unit>", code),
      prover = (ob, steps) =>
        if ob.toString.contains("#body") then Result.Refuted(ob.vars.map(_._1 -> BigInt(0)).toMap, 1)
        else Prover.prove(ob, steps)
    )
    val unit = fixed.driver.Compiler.compile(refuted)
    assertEquals(unit.props.map(_.status), List(PropStatus.Failed))
    val e108 = unit.diagnostics.filter(_.code == DiagCode.E108)
    assertEquals(e108.map(_.span.start), List(code.indexOf("Ring.Ring(7")))
    assert(e108.head.message.endsWith("prop Ring.Buffer.size==Sized.size is failed"), e108)

  test("a body that delegates needs no prop, from either satisfaction"):
    assertEquals(errors(ring("self.n", "Sized.size(self)") + merging), Nil)
    assertEquals(errors(ring("Buffer.size(self)", "self.n") + merging), Nil)
    assertEquals(statuses(ring("self.n", "Sized.size(self)") + merging), Nil)

  test("a type parameter passed to a merging bound must carry the merge item"):
    val code = caps + "fn total(x: is Sized + {Buffer size == Sized.size}) -> u64 = x.size\n" +
      "fn bare(x: T is Sized + Buffer) -> u64 = total(x)\n" +
      "fn carried(x: T is Buffer + {Sized size == Buffer.size}) -> u64 = total(x)\n"
    val s = typedUnit(code)
    assertEquals(s.diags.map(d => (d.code, d.span.start)), List((DiagCode.E108, code.indexOf("x)\nfn carried"))))

  test("step 2 picks the first declared member, in either order of the sum and of the item"):
    for sum <- List(
        "Sized + {Buffer size == Sized.size}",
        "{Buffer size == Sized.size} + Sized",
        "Buffer + {Sized size == Buffer.size}"
      )
    do
      val code = caps + s"fn total(x: is $sum) -> u64 = x.size\n"
      val (tree, table) = indexed(code)
      val s = TyperPhase.typeBodies(tree, table)
      assertEquals(s.diags.map(_.code), List(DiagCode.W060), sum)
      val call = Trees.subtrees(tree).collect { case m: Trees.MethodCall => m }.maxBy(_.span.start)
      val picked = s.types.resolution(call).collect { case Resolution.CapMember(c, _) => s.symbols(c).name }
      assertEquals(picked, Some("Sized"), sum)

  test("W061 for a merge item no use takes"):
    val code = caps + "fn total(x: is Sized + {Buffer size == Sized.size}) -> u64 = 3\n"
    assertEquals(
      typedUnit(code).diags.map(d => (d.code, d.span.start, d.message)),
      List((DiagCode.W061, code.indexOf("size =="), "merge item `size == Sized.size` is never used"))
    )
    val used = ring("self.n", "self.n", "prop size == Sized.size") + merging
    assertEquals(compileCode(used).diagnostics.map(_.code), List(DiagCode.W060), "`cap Sized` hides the prelude's")

  test("E069: different signatures, a result that is not Substitutive, a member not in the bound"):
    def at(code: String) = typedUnit(code).diags.filter(_.isError).map(d => (d.code, d.message))
    val sig =
      "cap A:\n    fn m(v: u8) -> u64\ncap B:\n    fn m(v: u16) -> u64\nfn f(x: is A + {B m == A.m}) -> u64 = 0\n"
    assertEquals(at(sig).map(_._1), List(DiagCode.E069))
    assert(at(sig).head._2.contains("differ in their signatures here: u16 -> u64 and u8 -> u64"), at(sig))
    def result(t: String, extra: String = "") =
      at(extra + s"cap A:\n    fn m -> $t\ncap B:\n    fn m -> $t\nfn f(x: is A + {B m == A.m}) -> u64 = 0\n")
    assert(result("f64").head._2.endsWith("f64 is not Substitutive"), result("f64"))
    assert(result("Self").head._2.endsWith("is not Substitutive"), result("Self"))
    val declared = "data Q:\n    Q(a: u8)\nQ satisfies Eq:\n    fn eq(other: Q) = true\n"
    assert(result("Q", declared).head._2.endsWith("Q is not Substitutive"), result("Q", declared))
    val unordered = declared.replace("Q(a: u8)", "Q(a: bool)") + "Q satisfies Substitutive\n"
    assertEquals(result("Q", unordered), Nil, "declared in its package")
    assertEquals(result("P", "data P:\n    P(a: u8, b: String)\n"), Nil)
    val boxed = result("Box of f64", "data Box of A:\n    Box(a: A)\n")
    assert(boxed.head._2.endsWith("Box of f64 is not Substitutive"), boxed)
    val generic = (bound: String) =>
      at(
        s"cap A of T:\n    fn m -> T\ncap B of T:\n    fn m -> T\nfn f(x: is A of (V$bound) + {B of V m == A.m}) -> u64 = 0\n"
      )
    assert(generic("").headOption.exists(_._2.endsWith("V is not Substitutive")), generic(""))
    assertEquals(generic(" is Substitutive"), Nil, "a type parameter bounded by Substitutive")
    val outside = "cap A:\n    fn m -> u64\ncap B:\n    fn m -> u64\ncap C:\n    fn m -> u64\n" +
      "fn f(x: is A + {B m == C.m}) -> u64 = 0\n"
    assertEquals(at(outside), List((DiagCode.E069, "C.m is not a member of this bound: C is not in it")))

  test("E069: a member with a row merges only by delegation; the short form is refused for it"):
    val rowed =
      "effect Boom:\n    fn boom() -> u64\ncap A:\n    fn m -> u64 with Boom\ncap B:\n    fn m -> u64 with Boom\n" +
        "data R:\n    R(n: u64)\nR satisfies A:\n    fn m = Boom.boom()\nR satisfies B:\n    fn m = "
    val delegates = "merged only by a body that delegates to the other"
    for prop <- List("prop m == A.m", "prop same: forall (r: R) -> A.m(r) == B.m(r)") do
      val refused = typedUnit(rowed + s"Boom.boom()\n    $prop\n").diags.filter(_.code == DiagCode.E069)
      assert(refused.sizeIs == 1 && refused.head.message.endsWith(delegates), (prop, refused))
    val delegated = rowed + "A.m(self)\nfn f(x: is A + {B m == A.m}) -> u64 with Boom = x.m\n" +
      "fn g() -> u64 with Boom = f(R.R(1))\n"
    assertEquals(errors(delegated), Nil)

  test("the short form is written in a satisfaction, and names members of capabilities the type has"):
    assertEquals(codes(typedUnit("cap A:\n    fn m -> u64\n    prop m == A.m\n")), List(DiagCode.E069))
    val code = ring("self.n", "self.n", "prop q == Sized.size\nprop size == Sized.zz\nprop size == Zed.size")
    assertEquals(codes(typedUnit(code)), List(DiagCode.T001, DiagCode.T001, DiagCode.T001))

  test("a merge item in extends is T005"):
    assertEquals(errors(caps + "cap D extends Sized + {Buffer size == Sized.size}\n").map(_._1), List(DiagCode.T005))

  test("a restated member with two bodies compiles with a proved equivalence, else E068"):
    val two =
      "cap Sized:\n    fn size -> u64\ncap Buffer extends Sized:\n    fn size -> u64\ndata R:\n    R(n: u64, k: u64)\n" +
        "R satisfies Sized:\n    fn size = self.n\nR satisfies Buffer:\n    fn size = "
    val main = "fn main() -> u64 = 0\n"
    assertEquals(errors(two + "self.n\n    prop size == Sized.size\n" + main), Nil)
    val bad = two + "self.k\n    prop size == Sized.size\n" + main
    val unit = compileCode(bad)
    assertEquals(
      unit.diagnostics.filter(_.isError).map(_.code),
      List(DiagCode.E102, DiagCode.E068, DiagCode.E068),
      "the prop is refuted"
    )
    assertEquals(
      unit.diagnostics.find(_.code == DiagCode.E102).map(_.message),
      Some("prop failed: R.Buffer.size==Sized.size; counterexample: self = R(0, 1)")
    )
    val e068 = unit.diagnostics.filter(_.code == DiagCode.E068)
    assert(e068.head.message.endsWith("prop R.Buffer.size==Sized.size is failed"), e068)

    /** A body that calls the restated member calls the member itself, not the other body: no proof. */
    assertEquals(errors(two + "Sized.size(self)\n" + main).map(_._1), List(DiagCode.E068, DiagCode.E068))

  test("a written-out prop over binders narrower than the members' parameters states no equivalence"):
    val two =
      "cap Sized:\n    fn get(k: u64) -> u64\ncap Buffer:\n    fn get(k: u64) -> u64\ndata Ring:\n    Ring(n: u64)\n" +
        "Ring satisfies Sized:\n    fn get(k: u64) = self.n\nRing satisfies Buffer:\n    fn get(k: u64) = self.n\n"
    val use =
      "fn total(x: is Sized + {Buffer get == Sized.get}) -> u64 = x.get(1)\nfn main() -> u64 = total(Ring.Ring(7))\n"
    val full = two + "    prop same: forall (r: Ring, k: u64) -> Buffer.get(r, k) == Sized.get(r, k)\n" + use
    assertEquals(errors(full), Nil)
    val narrow = two +
      "    prop same: forall (r: Ring, k: u64) suchThat k < 10 -> Buffer.get(r, k) == Sized.get(r, k)\n" + use
    assertEquals(errors(narrow).map(_._1), List(DiagCode.E108))
