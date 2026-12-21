package fixed.backend

import java.nio.file.{Files, Path}

import fixed.ast.Trees

/** A `match`'s two lowerings (the coordinator's queue, item 66): the decision tree ([[Cases]]) and, past
  * [[Cases.defaultBudget]] leaves, the row-by-row lowering ([[RowByRow]]). They must not drift apart: the same programs
  * through both print the same, leak nothing and stay silent under the checked runtime.
  */
class MatchTreeSuite extends munit.FunSuite, EmitHarness:

  private def source(name: String) =
    Files.readString(Path.of("compiler", "src", "test", "fixed", "modes", s"$name.fixed"))
  private def expected(name: String) =
    Files.readString(Path.of("compiler", "src", "test", "fixed", "modes", s"$name.expected"))

  List("match_tree", "nested_variants", "match_guards", "literal_patterns", "tuple_patterns").foreach { name =>
    test(s"$name: both lowerings print the same and leak nothing, under the checked runtime"):
      val out = expected(name)
      check(s"$name-tree", source(name), out)
      Cases.budget.withValue(0)(check(s"$name-rows", source(name), out))
  }

  test("a match just over the budget is lowered row by row, one just under by the tree"):
    val src = header + "data M:\n    J(v: u64)\n    N\n\ndata Q:\n    Q(a: M, b: M)\n\n" +
      "fn pick(q: Q) -> u64 =\n    match q:\n        Q.Q(M.J(x), M.N) => x\n        Q.Q(M.N, M.J(y)) => y\n" +
      "        Q.Q(_, _) => 0\n\nfn main() -> () with Console = Console.printLine(pick(Q.Q(M.J(1), M.N)).show())\n"
    val unit = Native.compiled("budget", src)
    val shapes = Trees.subtrees(unit.tree.get).collect { case m: Trees.MatchExpr => m }.head.cases.zipWithIndex
      .map((c, i) => Cases.Shape(List(c.pattern), c.guard.isDefined, i))
    val n = Cases.leaves(shapes, Int.MaxValue, Lower(unit).read)
    assert(n > 2 && n < Cases.defaultBudget, n)

    /** Row by row tests a nested variant into a flag (`%is.`) before it binds; the tree switches once and binds. */
    val pick = (budget: Int) =>
      val ir = Cases.budget.withValue(budget)(Backend.compile(unit, Mode.Default.copy(scalar = false)))
      Native.definitions(ir.fold(ds => fail(s"$ds"), identity))("@\"fx_u_pick\"")._2
    assert(!pick(n).contains("%is."), pick(n))
    assert(pick(n - 1).contains("%is."), pick(n - 1))

  test("Ordered literals use the field precision and preserve guard fall-through in both lowerings"):
    val code = header + List(32, 64).map { width =>
      s"""fn pick$width(o: Ordered of f$width, take: bool) -> String = match o:
         |    Ordered.Ordered(1.0) if take => "guard"
         |    Ordered { value: 1.00000001 } => "round"
         |    Ordered.Ordered(2.5) | Ordered.Ordered(3.5) if take => "either"
         |    Ordered.Ordered(3.5) => "later"
         |    _ => "miss"
         |
         |fn run$width(x: f$width, take: bool) -> () with Console =
         |    Console.printLine(x.ordered().fold((o) -> pick$width(o, take), () -> "none"))
         |
         |""".stripMargin
    }.mkString + "fn main() -> () with Console =\n" + List(32, 64).map { width =>
      List(
        "1.0, true",
        "1.0, false",
        "1.00000001, false",
        "2.5, true",
        "3.5, true",
        "3.5, false",
        "4.5, false",
        "-0.0, true"
      )
        .map(args => s"    run$width($args)\n").mkString
    }.mkString
    val out =
      "guard\nround\nround\neither\neither\nlater\nmiss\nnone\nguard\nmiss\nround\neither\neither\nlater\nmiss\nnone\n"
    check("ordered-tree", code, out)
    Cases.budget.withValue(0)(check("ordered-rows", code, out))
