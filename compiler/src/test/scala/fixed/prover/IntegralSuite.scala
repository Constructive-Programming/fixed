package fixed.prover

import fixed.compileCode
import fixed.util.DiagCode

/** Props over `Integral` and at the top level (`spec/properties.md` Rules P4.2.a, P4.3.b; `spec/stdlib.md` Rule
  * S4.9.k).
  */
class IntegralSuite extends munit.FunSuite:
  private val main = "fn main() -> () = ()\n"

  /** The status of each prop of `code` by name, after checking that a second compile gives the same. */
  private def statuses(code: String, expected: DiagCode*): Map[String, PropStatus] =
    val unit = compileCode(code + main)
    assertEquals(unit.diagnostics.map(_.code), expected.toList, unit.diagnostics.map(_.message))
    assertEquals(compileCode(code + main).props, unit.props)
    unit.props.map(p => p.name -> p.status).toMap

  private def codes(code: String): Set[DiagCode] = compileCode(code + main).diagnostics.map(_.code).toSet

  private val n = "forall (x: N is Integral, y: N) ->"

  test("a row of a grid ends before the grid does, once its height is not negative"):
    val head = "forall (y: N is Integral, h: N, z: N, d: N) -> y < h && z < d"
    val props = s"prop rowFits: $head && 0 <= h implies z * h + y < d * h\nprop bare: $head implies z * h + y < d * h\n"
    assertEquals(statuses(props), Map("rowFits" -> PropStatus.Proved, "bare" -> PropStatus.Open))

  test("the prover proves every law of the prelude's `Integral` of a capability that extends it"):
    val laws = Props.declaredIn(fixed.typer.TyperPhase.preludeLaws.find(_.name == "Integral").get.body).map(_.name)
    val text = scala.io.Source.fromResource("stdlib/prelude.fixed").mkString
    val written = laws.map(l => text.linesIterator.find(_.trim.startsWith(s"prop $l:")).get.replace(s"$l:", s"${l}2:"))
    val found = statuses(s"cap Ring extends Integral:\n${written.mkString("\n")}\n")
    assertEquals(found, laws.map(l => s"Ring.${l}2" -> PropStatus.Proved).toMap)
    assertEquals(laws.size, 12)

  test("each prelude prop on products follows from `scales`, the ring and the order, without the others"):
    val text = scala.io.Source.fromResource("stdlib/prelude.fixed").mkString.linesIterator
    val scales = text.find(_.trim.startsWith("prop scales:")).get.trim
      .replace("a: Self, b: Self, c: Self", "a: N is Integral, b: N, c: N")
    val laws = Laws.declared(compileCode(s"$scales\n$main")).map(_._2)
    assertEquals(laws.map(_.patterns.size), List(2))
    val lemmas = fixed.typer.TyperPhase.preludeLemmas
    assertEquals(lemmas.map(_.name), List("signed", "squares", "ordered", "nonNegative"))
    lemmas.foreach { l =>
      val ob = Obligation(l.binders, Nil, l.body)
      def proved(laws: List[Law]) =
        Prover.prove(Products.linear(Laws.applied(laws, ob).fold(ob)(_._1), Nil), Prover.defaultBudget) match
          case _: Result.Proved => true
          case _                => false
      assertEquals((proved(laws), proved(Nil)), (true, false), l.name)
    }

  test("a false linear prop is E102 with a counterexample among the integers, a product stays open"):
    val code = s"prop grows: $n x + y > x\nprop even: $n x + x != y + y + 1\nprop square: $n x * y == x\n"
    val expected = Map("grows" -> PropStatus.Failed, "even" -> PropStatus.Proved, "square" -> PropStatus.Open)
    assertEquals(statuses(code, DiagCode.E102), expected)

  test("what the laws say nothing of is refused or outside the fragment"):
    assertEquals(codes(s"prop p: $n y != 0 implies x / y <= x\n"), Set(DiagCode.E103))
    assertEquals(codes("prop p: forall (x: N is Numeric + Eq) -> x + x == x\n"), Set(DiagCode.E103))
    val open = s"prop two: $n x + x == 2 * x\nprop minus: $n -x == 0 - x\n"
    assertEquals(statuses(open), Map("two" -> PropStatus.Open, "minus" -> PropStatus.Open))
    val call = "cap Sized2 extends Integral:\n    fn size -> u64\n" +
      "    prop cong: forall (a: Self, b: Self) -> a == b implies a.size() == b.size()\n"
    assertEquals(statuses(call), Map("Sized2.cong" -> PropStatus.Open))
    val boxed = "data Box of (N is Integral):\n    Box(v: N)\nfn read(_b: Box of (N is Integral)) -> u64 = 1\n" +
      "prop fields: forall (b: Box of (N is Integral), c: Box of N) -> b.v == c.v implies read(b) == read(c)\n" +
      s"prop built: $n x == y implies read(Box.Box(x)) == read(Box.Box(y))\n"
    assertEquals(statuses(boxed), Map("fields" -> PropStatus.Open, "built" -> PropStatus.Open))

  test("a float is not Integral, and a program's type discharges the laws"):
    assert(codes("f64 satisfies Integral\n")(DiagCode.T010))
    val mode = java.nio.file.Files.readString(java.nio.file.Path.of("compiler/src/test/fixed/modes/integral.fixed"))
    val assumed = compileCode(mode)
    assertEquals(assumed.diagnostics, Nil)
    assertEquals(assumed.props.count(_.status == PropStatus.Assumed), 12)
    val bare = compileCode(mode.linesIterator.filterNot(_.contains("assume prop scales")).mkString("", "\n", "\n"))
    assertEquals(bare.diagnostics.map(_.code), List(DiagCode.E112))

  test("a prop at the top level is a prop like any other"):
    val code = "prop small: forall (x: u8) -> x <= 255\nassume prop cube: " + s"$n x * x * y == x\n" +
      "prop chain: forall (a: T is Ord, b: T, c: T) -> a < b && b < c implies a < c\n"
    val expected = Map("small" -> PropStatus.Proved, "cube" -> PropStatus.Assumed, "chain" -> PropStatus.Proved)
    assertEquals(statuses(code), expected)
    assertEquals(codes("prop p: true\nprop p: true\n"), Set(DiagCode.T003))
    assertEquals(codes("assume prop transitive\n"), Set(DiagCode.T001))
    assert(codes("pub prop p: true\n")(DiagCode.P002))
    assertEquals(codes("prop p: forall (x: u8) -> x + 1 > x\n"), Set(DiagCode.E103))
