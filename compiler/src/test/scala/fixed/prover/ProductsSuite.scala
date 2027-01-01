package fixed.prover

import java.nio.file.{Files, Path}

import scala.util.Random

import fixed.ast.Trees
import fixed.source.Span
import fixed.typer.IntegralLaws.products

/** The lemmas for products of variables (`spec/effects.md` Rule E3.6.d, item 2): what they prove, what they must leave
  * open, and that each premise [[Products.linear]] adds is true of all integers.
  */
class ProductsSuite extends fixed.SlowTests:
  import Formula.{And, Cmp, Implies, Not, Or}

  private val List(a, b, i, k, m, n, q, r) = List("a", "b", "i", "k", "m", "n", "q", "r").map(Term.Var(_)): @unchecked
  private def lt(l: Term, r: Term) = Cmp(CmpOp.Lt, l, r)
  private def eq(l: Term, r: Term) = Cmp(CmpOp.Eq, l, r)
  private def of(t: VarType)(hyps: Formula*)(goal: Formula) =
    val vars = Obligation.mentioned(Obligation(Nil, hyps.toList, goal)).toList.sorted.map(_ -> t)
    Obligation(vars, hyps.toList, goal)
  private def proved(ob: Obligation): Boolean = Prover.prove(products.linear(ob), Prover.defaultBudget) match
    case _: Result.Proved => true
    case _                => false

  private val division = List(eq(i, Term.Add(Term.Mul(q, n), r)), lt(r, n))
  private val square = Term.Mul(n, n)
  private val at = Term.Add(Term.Mul(a, n), b)

  test("a position in rows, a quotient and a remainder are in range"):
    assert(proved(of(VarType.U64)(lt(a, n), lt(b, n))(lt(at, square))))
    assert(proved(of(VarType.U64)(lt(a, m), lt(b, n))(lt(at, Term.Mul(m, n)))))
    assert(proved(of(VarType.U64)((lt(i, Term.Mul(n, m)) :: division)*)(lt(q, m))))
    assert(proved(of(VarType.U64)((lt(i, Term.Mul(m, n)) :: division)*)(lt(q, m))), "the factors in the other order")
    assert(proved(of(VarType.U64)((eq(k, n) :: lt(a, k) :: lt(b, n) :: Nil)*)(lt(at, Term.Mul(k, k)))), "an equal name")
    assert(proved(of(VarType.U64)(eq(a, Term.Const(3)), eq(b, Term.Const(4)))(lt(Term.Mul(a, b), Term.Const(13)))))
    assert(proved(of(VarType.U64)()(eq(Term.Mul(Term.Add(a, b), n), Term.Add(Term.Mul(n, b), Term.Mul(n, a))))))
    val signed = List(lt(Term.Const(-1), a), lt(Term.Const(-1), b), lt(a, n), lt(b, n))
    assert(proved(of(VarType.I64)(signed*)(lt(at, square))))

  test("where a square fits its type, twice its root does, and a coordinate and a small step"):
    val most = Term.Const((BigInt(1) << 64) - 1)
    val fits = Cmp(CmpOp.Le, square, most)
    assert(proved(of(VarType.U64)(fits, lt(a, n))(Cmp(CmpOp.Le, Term.Add(a, n), most))))
    assert(!proved(of(VarType.U64)(fits, lt(a, n))(lt(Term.Add(a, Term.Mul(Term.Const(3), n)), square))))

  test("a product is bounded by the constants that its factors are compared with"):
    def within(t: Term, by: BigInt) = And(lt(Term.Const(-by), t), lt(t, Term.Const(by)))
    val (ab, limit) = (Term.Mul(a, b), BigInt(999 * 999 + 1))
    assert(proved(of(VarType.U64)(lt(a, Term.Const(1000)), lt(b, Term.Const(1000)))(lt(ab, Term.Const(limit)))))
    assert(proved(of(VarType.I64)(within(a, 1000), within(b, 1000))(within(ab, limit))))
    assert(proved(of(VarType.I64)(within(a, 1000))(within(Term.Mul(a, a), limit))))
    assert(proved(of(VarType.I32)()(within(ab, (BigInt(1) << 62) + 1))), "by their types")
    assert(!proved(of(VarType.I64)(within(a, 1000), within(b, 1000))(within(ab, limit - 1))))
    assert(!proved(of(VarType.I64)(within(a, 1000), lt(b, Term.Const(1000)))(within(ab, limit))), "one side")

  test("near misses stay open"):
    assert(!proved(of(VarType.U64)(lt(a, n), Cmp(CmpOp.Le, b, n))(lt(at, square))))
    assert(!proved(of(VarType.U64)(Cmp(CmpOp.Le, a, n), lt(b, n))(lt(at, square))))
    assert(!proved(of(VarType.U64)(lt(a, m), lt(b, n))(lt(at, square))), "another side")
    assert(!proved(of(VarType.I64)(lt(a, n), lt(b, n))(lt(at, square))), "a negative coordinate")
    assert(!proved(of(VarType.U64)((Cmp(CmpOp.Le, i, Term.Mul(n, m)) :: division)*)(lt(q, m))))
    assert(!proved(of(VarType.I64)(lt(a, b))(lt(Term.Mul(a, n), Term.Mul(b, n)))), "a negative or zero factor")
    assert(!proved(of(VarType.U64)(lt(a, b))(lt(Term.Mul(a, n), Term.Mul(b, n)))), "a zero factor")

  test("an obligation without a product is left as it is; a premise it cannot read is left out"):
    val plain = of(VarType.U64)(lt(a, b))(lt(a, Term.Add(b, Term.Mul(Term.Const(3), n))))
    assert(!Products.in(plain))
    val divided = lt(Term.Mul(a, Term.Div(b, Term.Const(2))), i)
    assertEquals(products.linear(of(VarType.U64)(divided, lt(a, b))(lt(at, i))).hypotheses.contains(divided), false)
    assertEquals(Products.without(of(VarType.U64)(lt(at, i), lt(a, b))(lt(a, i))).hypotheses, List(lt(a, b)))

  test("what is said of a quotient and a remainder is true of truncating division, for every small pair"):
    for x <- -9 to 9; y <- -9 to 9 if y != 0; signed <- List(true, false) if signed || (x >= 0 && y >= 0) do
      val values = Map("x" -> BigInt(x), "y" -> BigInt(y), "q" -> BigInt(x / y), "r" -> BigInt(x % y))
      val said = products.division(Term.Var("x"), Term.Var("y"), if signed then Set.empty else Set("x", "y", "q", "r"))(
        Term.Var("q"),
        Term.Var("r")
      )
      said.foreach(f => assert(Obligation.eval(f, values), s"${Obligation.show(f)} at $values"))
      if signed then
        val others = for q <- -10 to 10; r <- -10 to 10 if (q, r) != (x / y, x % y) yield (q, r)
        others.foreach((q, r) =>
          val wrong = values ++ Map("q" -> BigInt(q), "r" -> BigInt(r))
          assert(!said.forall(Obligation.eval(_, wrong)), s"a second quotient at $wrong")
        )

  test("a factor equal to a constant has the lemmas of any other, and its product the constant's value"):
    val (row, rows, height) = (Term.Var("row"), Term.Var("rows"), Term.Var("height"))
    def premises(plane: Int) = List(
      eq(k, Term.Const(plane)),
      eq(row, Term.Add(Term.Mul(k, height), b)),
      lt(b, height),
      lt(k, m),
      eq(rows, Term.Mul(m, height)),
      lt(a, n)
    )
    val inside = lt(Term.Add(Term.Mul(row, n), a), Term.Mul(rows, n))
    List(0, 1, 2, 7).foreach(z => assert(proved(of(VarType.U64)(premises(z)*)(inside)), s"plane $z"))
    assert(!proved(of(VarType.U64)(premises(2).filterNot(_ == lt(k, m))*)(inside)), "the plane may be past the last")
    assert(!proved(of(VarType.U64)((lt(Term.Const(1), m) :: premises(2).filterNot(_ == lt(k, m)))*)(inside)), "by one")
    assert(proved(of(VarType.U64)(eq(k, Term.Const(2)))(eq(Term.Mul(k, n), Term.Add(n, n)))))
    assert(
      proved(of(VarType.U64)(eq(k, Term.Const(2)), lt(a, n), lt(b, m))(
        lt(Term.Add(Term.Mul(Term.Mul(k, a), m), Term.Add(b, b)), Term.Mul(Term.Mul(k, n), m))
      )),
      "a product of three, one a constant"
    )

  test("a quotient by a variable in a premise is read, and says nothing where the divisor is zero"):
    val (rows, rest) = (Term.Div(i, n), Term.Mod(i, n))
    val full = List(eq(rows, m), eq(rest, Term.Const(0)))
    val nonzero = lt(Term.Const(0), n)
    assert(proved(of(VarType.U64)((nonzero :: full)*)(eq(i, Term.Mul(m, n)))))
    assert(proved(of(VarType.U64)((nonzero :: lt(a, m) :: lt(b, n) :: full)*)(lt(at, i))))
    assert(!proved(of(VarType.U64)(full*)(eq(i, Term.Mul(m, n)))), "the divisor may be zero")
    assert(!proved(of(VarType.U64)((nonzero :: lt(a, n) :: lt(b, m) :: full)*)(lt(at, i))), "the sides swapped")

  test("the recorded results of the prelude's goals are the prover's, each cheap (write them with FIXED_REGEN=1)"):
    val path = Path.of("compiler", "src", "main", "resources", "stdlib", "prelude.goals")
    val prelude = fixed.typer.TyperPhase.prelude(Map.empty)
    val wrong = fixed.typer.Totality.check(Trees.CompilationUnit(Nil, Span.NoSpan), prelude.copy(inPrelude = true))
    assertEquals(wrong, Nil, "no compile of a program judges the prelude's own recursion again")
    val goals = prelude.goals.all
    assert(goals.nonEmpty)
    goals.foreach((k, r) => assert(r.steps < 1000, s"$k: $r"))
    val found = PropsLock.goalsText("prelude.fixed", goals)
    if sys.env.contains("FIXED_REGEN") then
      val _ = Files.writeString(path, found)
    assert(found == Files.readString(path), "prelude.goals is stale")

  test("the prelude declares a function before its callers, where a call reads what was found of it"):
    val s = fixed.typer.TyperPhase.prelude
    val fns = fixed.typer.Stdlib.prelude.collect { case d: Trees.FnDecl => d }
    val place = fns.map(_.name).zipWithIndex.toMap
    val late =
      for
        d <- fns
        case Trees.Ident(callee, _) <- d.body.toList.flatMap(Trees.subtrees).distinct
        if place.get(callee).exists(_ > place(d.name))
        (from, to) = (s.symbols.prelude(d.name), s.symbols.prelude(callee))
        if s.known.tables.contains(to) && !s.known.reaches(to, from)
      yield s"${d.name} calls $callee"
    assertEquals(late, Nil, "each level of such calls types the whole prelude once more, in every cold compile")

  /** A random obligation over `names`: sums, products and comparisons of them, and equalities that define some, one of
    * them often as a constant.
    */
  private def random(g: Random, names: List[String]): Obligation =
    def term(depth: Int): Term =
      if depth == 0 || g.nextInt(4) == 0 then
        if g.nextInt(4) == 0 then Term.Const(g.nextInt(7) - 3) else Term.Var(names(g.nextInt(names.size)))
      else
        val (l, r) = (term(depth - 1), term(depth - 1))
        List(Term.Add(l, r), Term.Sub(l, r), Term.Mul(l, r), Term.Mul(l, r))(g.nextInt(4))
    def comparison = Cmp(CmpOp.values(g.nextInt(6)), term(2), term(2))
    def formula = g.nextInt(4) match
      case 0 => Or(comparison, comparison)
      case 1 => Implies(comparison, Not(comparison))
      case 2 => And(comparison, comparison)
      case _ => comparison
    val value = if g.nextInt(3) == 0 then Term.Const(g.nextInt(5)) else term(1)
    val defined = eq(Term.Var(names(g.nextInt(names.size))), value)
    Obligation(
      names.map(_ -> (if g.nextBoolean() then VarType.I8 else VarType.U8)),
      List(defined, formula, formula),
      comparison
    )

  /** Whether `f` states the value of a product with a constant factor, which rests on the obligation's equalities. */
  private def valued(f: Formula): Boolean = f match
    case Cmp(CmpOp.Eq, Term.Var(p), _) => p.contains('*')
    case _                             => false

  test("what linear states is true where every unknown is its product: no premise is added that integers can break"):
    val g = Random(7)
    val names = List("a", "b", "c", "d")
    val constants = scala.collection.mutable.ListBuffer.empty[Int]
    val held = (1 to 4000).count { _ =>
      val ob = random(g, names)
      val out = products.linear(ob)
      val values = names.map(v =>
        v -> (if ob.vars.contains(v -> VarType.U8) then BigInt(g.nextInt(5)) else BigInt(g.nextInt(9) - 4))
      ).toMap
      val all = values ++ out.vars.map(_._1).filter(_.contains("*")).map(p => p -> p.split('*').map(values).product)
      val (stated, lemmas) = out.hypotheses.drop(ob.hypotheses.size).partition(valued)
      lemmas.foreach(f => assert(Obligation.eval(f, all), s"${Obligation.show(f)} at $all"))
      val equalities = ob.hypotheses.collect { case e @ Cmp(CmpOp.Eq, _, _) => e }
      if equalities.forall(Obligation.eval(_, values)) then
        stated.foreach(f => assert(Obligation.eval(f, all), s"${Obligation.show(f)} at $all"))
        constants += stated.size
      val holds = ob.hypotheses.forall(Obligation.eval(_, values))
      if holds then
        assert(out.hypotheses.forall(Obligation.eval(_, all)), s"${Obligation.show(out)} at $all")
        assertEquals(Obligation.eval(out.goal, all), Obligation.eval(ob.goal, values), Obligation.show(ob))
      holds
    }
    assert(held > 100, s"only $held obligations had premises that hold")
    assert(constants.sum > 100, s"only ${constants.sum} products had a constant's value")
