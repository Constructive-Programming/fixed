package fixed.props

import fixed.backend.{EmitHarness, Mode}
import fixed.compileCode
import fixed.prover.{CmpOp, Formula, Law, Laws, Obligation, PropStatus, Term, VarType}

/** Props at the top level as premises of range goals and of other props (`spec/properties.md` Rule P7.2.c). */
class PropPremisesSuite extends munit.FunSuite, EmitHarness:
  private val rowFits = "prop rowFits: forall (y: N is Integral, h: N, z: N, d: N) ->\n" +
    "    y < h && z < d && 0 <= h implies z * h + y < d * h\n"
  private val bare = rowFits.replace(" && 0 <= h", "")
  private val main = "fn main() -> () = ()\n"
  private val position = "(z * v.height + y) * v.width + x"

  /** `modes/prop_premises.fixed` without its prop. */
  private lazy val volume = java.nio.file.Files
    .readString(java.nio.file.Path.of("compiler/src/test/fixed/modes/prop_premises.fixed")).replace(rowFits, "")

  /** The checks of an operation and of a read in the versions of `voxel` in `program` with `laws`, which reads at `at`. */
  private def checks(name: String, laws: String, at: String = position): (Int, Int) =
    assert(volume.contains(position))
    val text = ir(name, volume.replace("fn main", s"$laws\nfn main").replace(position, at), Mode.Default)
    val fns = text.split("\n(?=define )").filter(_.linesIterator.next().contains("voxel"))
    assert(fns.nonEmpty)
    def count(what: String) = fns.map(what.r.findAllIn(_).size).sum
    (count("call [^@]*@llvm[^(]*with"), count("%array.len[.]\\d+ = getelementptr"))

  /** Each prop at the top level of `code` with its status and what its proof rests on. */
  private def premises(code: String): Map[String, (PropStatus, List[String])] =
    val unit = compileCode(code + main)
    assertEquals(unit.diagnostics.filter(_.isError), Nil)
    unit.props.filterNot(_.name.contains('.')).map(p => p.name -> (p.status, p.premises)).toMap

  test("a position in a grid of three sides has no check with one prop in scope, and no name for a row"):
    assertEquals(checks("without", ""), (2, 1))
    assertEquals(checks("with", rowFits), (0, 0))
    assertEquals(checks("reordered", rowFits, "x + v.width * (y + v.height * z)"), (0, 0))
    assertEquals(checks("beyond", rowFits, s"$position + 1"), (0, 1))

  test("an open prop is no premise, an assumed one is"):
    assertEquals(checks("open", bare), (2, 1))
    assertEquals(checks("assumed", s"assume $bare"), (0, 0))

  test("a prop over a program's capability says nothing of the integers"):
    val small = "cap Small extends Integral:\n    prop small: forall (a: Self, b: Self) -> a + b == b + a\n"
    assertEquals(checks("small", small + s"assume ${bare.replace("Integral", "Small")}"), (2, 1))

  test("a prop rests on the props before it, with their statuses, and never on a later one"):
    val cube = "prop cube: forall (x: N is Integral, w: N, y: N, h: N, z: N, d: N) ->\n" +
      "    x < w && y < h && z < d && 0 <= h && 0 <= w implies (z * h + y) * w + x < d * h * w\n"
    import PropStatus.*
    assertEquals(premises(rowFits + cube), Map("rowFits" -> (Proved, Nil), "cube" -> (Proved, List("rowFits"))))
    assertEquals(premises(cube + rowFits), Map("cube" -> (Open, Nil), "rowFits" -> (Proved, Nil)))
    val assumed = Map("rowFits" -> (Assumed, Nil), "cube" -> (Assumed, List("rowFits")))
    assertEquals(premises(s"assume $bare$cube"), assumed)

  test("an instance of a prop over a limited type holds in its range only; one without a pattern has none"):
    import Formula.{Cmp, Implies}
    val (a, b, x) = (Term.Var("a"), Term.Var("b"), Term.Var("x"))
    val binders = List("a" -> VarType.U8, "b" -> VarType.U8)
    def hypotheses(body: Formula) =
      val goal = Obligation(List("x" -> VarType.U64), Nil, Cmp(CmpOp.Le, Term.Mul(x, x), Term.Const(9)))
      Laws.applied(List(Law("p", binders, body)), goal).toList.flatMap(_._1.hypotheses)
    val range = Formula.And(Cmp(CmpOp.Le, Term.Const(0), x), Cmp(CmpOp.Le, x, Term.Const(255)))
    val square = Cmp(CmpOp.Le, Term.Mul(x, x), Term.Const(7))
    val found = hypotheses(Cmp(CmpOp.Le, Term.Mul(a, b), Term.Const(7)))
    assertEquals(found, List(Implies(range, Implies(range, square))))
    assertEquals(hypotheses(Cmp(CmpOp.Le, a, b)), Nil)
