package fixed.prover

import java.nio.file.{Files, Path}

import fixed.util.{DiagCode, SourceFile}
import fixed.{CompilationUnit, Compiler, compileCode}

/** A program's own satisfaction of `Eq`, `PartialOrd`, `Ord` or `Substitutive` on a primitive type (`spec/stdlib.md`
  * Rule S4.9.f; owner's decision of 2026-12-01, evening, item 10): its laws are obligations, and the block is `W112`.
  */
class PrimitiveLawsSuite extends munit.FunSuite:

  private val eqBlock = "f64 satisfies Eq:\n    fn eq(other: f64) -> bool = self.ieeeEq(other)\n"

  private val first = eqBlock +
    "\ncap H of (N is Eq):\n    fn h() -> u8\n    prop refl: forall (a: N) -> a == a\n\n" +
    "fn same(a: N is Eq, b: N) -> bool = a == b\n\nfn main() -> bool = same(0.0 / 0.0, 0.0 / 0.0)\n"

  private val partialLaws = List(
    "Eq.reflexive",
    "Eq.symmetric",
    "Eq.transitive",
    "StrictPartialOrd.irreflexive",
    "StrictPartialOrd.transitive",
    "PartialOrd.nonStrict",
    "PartialOrd.congruent",
    "PartialOrd.congruentRight"
  )

  private val second = "f64 satisfies PartialOrd:\n    fn eq(other: f64) -> bool = self.ieeeEq(other)\n" +
    "    fn lt(other: f64) -> bool = self.ieeeLt(other)\n    fn le(other: f64) -> bool = self.ieeeLe(other)\n" +
    "\nfn atMost(a: N is PartialOrd, b: N) -> bool = a <= b\n\nfn main() -> bool = atMost(1.0, 2.0)\n"

  private val warning = (
    DiagCode.W112,
    "f64 satisfies Eq in the whole program, not only where this block is seen; " +
      "IEEE comparison breaks these laws at NaN, where an assumed one is false"
  )

  /** `code` with an `assume prop` of each of `laws` after its first line's block, which ends at the first blank line. */
  private def assuming(code: String, laws: List[String]): String =
    val (block, rest) = code.splitAt(code.indexOf("\n\n") + 1)
    block + laws.map(l => s"    assume prop $l\n").mkString + rest

  private def diagnostics(code: String) = compileCode(code).diagnostics.map(d => (d.code, d.message))

  private def undecided(law: String) =
    (DiagCode.E112, s"the prover does not show that `f64.$law` holds: binder a of a type outside the fragment")

  test("f64 satisfies Eq: each law is E112 until assumed, and the block is W112 with the lawful ways"):
    assertEquals(
      diagnostics(first),
      List("Eq.reflexive", "Eq.symmetric", "Eq.transitive").map(undecided) :+ warning,
      "the float's StrictPartialOrd is the prelude's: no obligation of this block"
    )
    val w = compileCode(first).diagnostics.find(_.code == DiagCode.W112).get
    assertEquals(w.suggestion, Some("for a lawful order use `x.ordered()`, or wrap f64 in a `data` type"))
    assertEquals(w.span.start, 0, "at the satisfaction")

  test("f64 satisfies PartialOrd: eight laws are obligations; assumed, it compiles with W112 and the lock says so"):
    val pw = (DiagCode.W112, warning._2.replace("satisfies Eq", "satisfies PartialOrd"))
    assertEquals(diagnostics(second), partialLaws.map(undecided) :+ pw)
    val assumed = assuming(
      second,
      List(
        "reflexive",
        "symmetric",
        "Eq.transitive",
        "irreflexive",
        "StrictPartialOrd.transitive",
        "nonStrict",
        "congruent",
        "congruentRight"
      )
    )
    assertEquals(diagnostics(assumed), List(pw))
    val unit = recorded("partial", assumed)
    assertEquals(
      partialLaws.map(l => unit.props.find(_.name == s"f64.$l").map(_.status)).distinct,
      List(Some(PropStatus.Assumed))
    )
    val lock = Files.readString(Path.of("compiler/target/primitive-laws-test/partial/props.lock"))
    assert(partialLaws.forall(l => lock.contains(s"prog.fixed:f64.$l assumed ")), lock)

  test("f64 satisfies Eq with its laws assumed: compiles with W112 alone; the generic prop rests on the bound"):
    val assumed = assuming(first, List("reflexive", "symmetric", "transitive"))
    assertEquals(diagnostics(assumed), List(warning))
    val unit = compileCode(assumed)
    assertEquals(unit.props.find(_.name == "H.refl").map(_.status), Some(PropStatus.Proved))
    assertEquals(unit.props.count(_.status == PropStatus.Assumed), 3)

  test(
    "Ord, a program's capability that extends Eq, f32, and a bare Substitutive: obligations, one W112 each; Substitutive E109"
  ):
    val ord = "f64 satisfies Ord:\n    fn eq(other: f64) -> bool = self.ieeeEq(other)\n" +
      "    fn compare(other: f64) -> Order = if self.ieeeLt(other): Order.Less else: Order.Greater\n" +
      "fn main() -> () = ()\n"
    assertEquals(
      codes(ord),
      List.fill(9)(DiagCode.E112) :+ DiagCode.W112,
      "total among them; consistent holds by construction beside compare alone"
    )
    val mine = "cap MyEq extends Eq:\n    fn tag -> u8\nf64 satisfies MyEq:\n" +
      "    fn eq(other: f64) -> bool = self.ieeeEq(other)\n    fn tag = 0\nfn main() -> () = ()\n"
    assertEquals(codes(mine), List.fill(3)(DiagCode.E112) :+ DiagCode.W112)
    assert(diagnostics(mine).last._2.startsWith("f64 satisfies MyEq in the whole program"))
    val f32 = eqBlock.replace("f64", "f32") + "fn main() -> () = ()\n"
    assertEquals(diagnostics(f32).map(_._2.take(52)).head, "the prover does not show that `f32.Eq.reflexive` hol")
    assertEquals(codes(f32), List.fill(3)(DiagCode.E112) :+ DiagCode.W112)
    val sub = eqBlock + "f64 satisfies Substitutive\nfn main() -> () = ()\n"
    assertEquals(codes(sub), List.fill(3)(DiagCode.E112) ++ List(DiagCode.W112, DiagCode.W112, DiagCode.E109))
    assertEquals(
      diagnostics(sub).last._2,
      "f64 is not Substitutive: the prelude's operations read its structure without a prop of their substitution",
      "1.0 / -0.0 and 1.0 / 0.0 differ, though -0.0 ieeeEq 0.0"
    )
    assertEquals(codes("f64 satisfies Substitutive\nfn main() -> () = ()\n"), List(DiagCode.T010), "no eq")

  test("a second StrictPartialOrd of a float, and Eq on an integer, char, String or bool, keep E066"):
    val strict = "f64 satisfies StrictPartialOrd:\n    fn lt(other: f64) -> bool = self.ieeeLt(other)\n"
    assertEquals(codes(strict + "fn main() -> () = ()\n"), List(DiagCode.E066))
    for t <- List("u8", "i64", "char", "String", "bool") do
      val eq = s"$t satisfies Eq:\n    fn eq(other: $t) -> bool = true\nfn main() -> () = ()\n"
      assertEquals(codes(eq), List(DiagCode.E066), t)

  test("a data type with a float field derives Eq from the program's; no prop over it is proved from assumed laws"):
    val code = assuming(first, List("reflexive", "symmetric", "transitive")) +
      "data P:\n    P(x: f64)\ncap Q:\n    fn q() -> u8\n    prop r: forall (a: P) -> a == a\n"
    val unit = compileCode(code)
    assertEquals(unit.diagnostics.map(_.code), List(DiagCode.W112))
    assertEquals(
      unit.props.find(_.name == "Q.r").map(_.status),
      Some(PropStatus.Open),
      "a float is outside the prover's fragment: an assumed law of f64 is no premise at P"
    )

  private def codes(code: String) = compileCode(code).diagnostics.map(_.code)

  /** `code` compiled from a file of a fresh directory under the build's target, with its lock written. */
  private def recorded(name: String, code: String): CompilationUnit =
    val d = Path.of("compiler/target/primitive-laws-test", name)
    if Files.exists(d) then scala.util.Using.resource(Files.list(d))(_.forEach(f => Files.delete(f)))
    val file = Files.createDirectories(d).resolve("prog.fixed")
    val _ = Files.writeString(file, code)
    PropsLock.record(Compiler.compile(CompilationUnit(SourceFile.fromPath(file.toString))))
