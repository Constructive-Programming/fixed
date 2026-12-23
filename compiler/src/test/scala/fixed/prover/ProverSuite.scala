package fixed.prover

import fixed.prover.Formula.{And, Cmp, Implies, Not, Or}
import fixed.prover.Term.{Add, App, Const, Div, Ite, Mod, Mul, Sub, Var}

/** The static prover on obligations written directly. Every obligation is proved twice: the result and the step count
  * must be the same both times (Rule P7.1.a).
  */
class ProverSuite extends munit.FunSuite:

  private def x = Var("x")
  private def c(v: BigInt) = Const(v)

  /** The result for `ob`, after checking that a second run gives the same result and the same step count. */
  private def prove(ob: Obligation, budget: Long = Prover.defaultBudget): Result =
    val first = Prover.prove(ob, budget)
    assertEquals(Prover.prove(ob, budget), first)
    first

  private def proved(ob: Obligation) = prove(ob) match
    case r: Result.Proved => r.steps
    case other            => fail(s"expected proved, got $other")

  private def refuted(ob: Obligation) = prove(ob) match
    case Result.Refuted(values, _, _) => values
    case other                        => fail(s"expected a counterexample, got $other")

  private val upTo150 = List(Cmp(CmpOp.Le, x, c(150)))
  private val u8x = List("x" -> VarType.U8)

  test("the probe: 0 <= x <= 150 gives x + 100 <= 255, not x + 106 <= 255; a divisor >= 1 is not zero"):
    proved(Obligation(u8x, upTo150, Cmp(CmpOp.Le, Add(x, c(100)), c(255))))
    assertEquals(refuted(Obligation(u8x, upTo150, Cmp(CmpOp.Le, Add(x, c(106)), c(255)))), Map("x" -> BigInt(150)))
    proved(Obligation(List("d" -> VarType.U64), List(Cmp(CmpOp.Ge, Var("d"), c(1))), Cmp(CmpOp.Neq, Var("d"), c(0))))

  test("i64 division: the divisor is not zero and the operands are not MIN and -1 (Rule E3.6.d)"):
    val (a, b) = (Var("a"), Var("b"))
    val safe = And(Cmp(CmpOp.Neq, b, c(0)), Not(And(Cmp(CmpOp.Eq, a, c(VarType.I64.lo)), Cmp(CmpOp.Eq, b, c(-1)))))
    val vars = List("a" -> VarType.I64, "b" -> VarType.I64)
    proved(Obligation(vars, List(Cmp(CmpOp.Ge, b, c(1))), safe))
    val cex = refuted(Obligation(vars, List(Cmp(CmpOp.Neq, a, c(VarType.I64.lo))), safe))
    assertEquals(cex("b"), BigInt(0), "with a not MIN, only a zero divisor fails")

  test("boundaries of u64 and i64 do not overflow a Long"):
    val u64 = List("x" -> VarType.U64)
    proved(Obligation(u64, Nil, Cmp(CmpOp.Le, x, c(VarType.U64.hi))))
    assertEquals(
      refuted(Obligation(u64, Nil, Cmp(CmpOp.Le, Add(x, c(1)), c(VarType.U64.hi)))),
      Map("x" -> VarType.U64.hi)
    )
    assertEquals(VarType.U64.hi, BigInt("18446744073709551615"))
    val i64 = List("x" -> VarType.I64)
    proved(Obligation(i64, Nil, Cmp(CmpOp.Ge, x, c(VarType.I64.lo))))
    assertEquals(
      refuted(Obligation(i64, Nil, Cmp(CmpOp.Ge, Sub(x, c(1)), c(VarType.I64.lo)))),
      Map("x" -> VarType.I64.lo)
    )
    assert(refuted(Obligation(i64, Nil, Cmp(CmpOp.Le, Mul(c(2), x), c(VarType.I64.hi)))).apply("x") * 2 >
      VarType.I64.hi)

  test("every integer type's range, a product with the constant on either side, Iff and Implies; a variable twice"):
    VarType.values.foreach { t =>
      val in = Formula.And(Cmp(CmpOp.Ge, x, c(t.lo)), Formula.Not(Cmp(CmpOp.Gt, x, c(t.hi))))
      proved(Obligation(List("x" -> t), Nil, in))
      assertEquals(refuted(Obligation(List("x" -> t), Nil, Cmp(CmpOp.Lt, x, c(t.hi)))), Map("x" -> t.hi))
    }
    val doubled = Cmp(CmpOp.Eq, Mul(x, Add(c(1), c(1))), Add(x, x))
    proved(Obligation(u8x, Nil, Formula.Iff(doubled, Formula.Lit(true))))
    proved(Obligation(u8x, Nil, Formula.Implies(Cmp(CmpOp.Gt, x, c(200)), Cmp(CmpOp.Ge, Mul(c(-1), x), c(-255)))))
    assertEquals(prove(Obligation(u8x ++ u8x, Nil, Formula.Lit(true))), Result.Open("a variable declared twice", 0))

  test("bool variables range over 0 and 1"):
    val b = Formula.BoolVar("b")
    proved(Obligation(List("b" -> VarType.Bool), Nil, Or(b, Not(b))))
    assertEquals(refuted(Obligation(List("b" -> VarType.Bool), Nil, b)), Map("b" -> BigInt(0)))

  /** Pigeonhole: eight values in 1..7 have two equal. Unsatisfiable when negated, and hard. */
  private val pigeons =
    val names = (0 to 7).map(i => s"x$i").toList
    val xs = names.map(Var(_))
    val distinct = for (a, i) <- xs.zipWithIndex; b <- xs.drop(i + 1) yield Cmp(CmpOp.Eq, a, b)
    Obligation(
      names.map(_ -> VarType.U8),
      xs.flatMap(v => List(Cmp(CmpOp.Ge, v, c(1)), Cmp(CmpOp.Le, v, c(7)))),
      distinct.reduce(Or(_, _))
    )

  test("a hard obligation exhausts a small budget: open, with the budget's steps; the default budget proves it"):
    assertEquals(prove(pigeons, 1000), Result.Open("budget exhausted", 1000))
    assert(proved(pigeons) > 1000)

  test("outside the fragment: a product of two variables, an undeclared variable"):
    val y = Var("y")
    val product = Obligation(List("x" -> VarType.U8, "y" -> VarType.U8), Nil, Cmp(CmpOp.Ge, Mul(x, y), c(0)))
    assertEquals(prove(product), Result.Open("product of two variables", 0))
    assertEquals(prove(Obligation(Nil, Nil, Cmp(CmpOp.Ge, x, c(0)))), Result.Open("undeclared variable x", 0))

  test("refutedBy: the goal fails, the hypotheses hold, every variable has a value in its range and is declared"):
    val ob = Obligation(u8x, upTo150, Cmp(CmpOp.Le, Add(x, c(106)), c(255)))
    assert(ob.refutedBy(Map("x" -> BigInt(150))))
    assert(!ob.refutedBy(Map("x" -> BigInt(149))))
    assert(!ob.refutedBy(Map("x" -> BigInt(151))), "outside the hypothesis")
    assert(!ob.refutedBy(Map.empty), "a missing value")
    assert(!Obligation(Nil, Nil, Cmp(CmpOp.Ge, x, c(0))).refutedBy(Map("x" -> BigInt(-1))), "an undeclared variable")

  test("safe evaluation: division by zero and uninterpreted calls are undefined"):
    assertEquals(Obligation.evalTerm(Div(c(7), c(2)), Map.empty), Some(BigInt(3)))
    assertEquals(Obligation.evalTerm(Mod(c(-7), c(2)), Map.empty), Some(BigInt(-1)))
    assertEquals(Obligation.evalTerm(Div(c(1), c(0)), Map.empty), None)
    assertEquals(Obligation.evalTerm(App("f", List(c(1))), Map.empty), None)
    assertEquals(Obligation.evalTerm(Ite(Cmp(CmpOp.Gt, c(1), c(0)), c(5), c(6)), Map.empty), Some(BigInt(5)))
    assert(!Obligation.eval(Cmp(CmpOp.Eq, Div(c(1), c(0)), c(0)), Map.empty))
    assertEquals(Obligation.constant(Mod(c(-7), c(2))), Some(BigInt(-1)))
    assertEquals(Obligation.constant(Div(c(1), c(0))), None)
    val undefined = Cmp(CmpOp.Eq, Div(c(1), c(0)), c(0))
    assertEquals(Obligation.evalFormula(Or(Formula.Lit(true), Formula.Lit(false)), Map.empty), Some(true))
    assertEquals(Obligation.evalFormula(Or(Formula.Lit(false), Formula.Lit(false)), Map.empty), Some(false))
    assertEquals(Obligation.evalFormula(Formula.Implies(Formula.Lit(false), undefined), Map.empty), Some(true))
    assertEquals(Obligation.evalFormula(Formula.Implies(Formula.Lit(true), undefined), Map.empty), None)
    assertEquals(Obligation.evalFormula(Or(Formula.Lit(true), undefined), Map.empty), Some(true))
    assertEquals(Obligation.evalFormula(And(Formula.Lit(false), undefined), Map.empty), Some(false))

  test("safe evaluation: a data value and a variant test are undefined, where the witness search reads them"):
    val nil = Term.Ctor("List", "Nil", Nil)
    val same = Cmp(CmpOp.Eq, nil, nil)
    assertEquals(Obligation.evalTerm(nil, Map.empty), None)
    assertEquals(Obligation.evalFormula(same, Map.empty), None)
    assertEquals(Obligation.evalFormula(Formula.Test("List", "Nil", nil), Map.empty), None)
    val shaped = Witness.Eval(Map.empty, Some(Obligation(Nil, Nil, same)))
    assertEquals(shaped.formula(same, _ => None, 0), Some(true))
    assertEquals(shaped.formula(Formula.Test("List", "Nil", nil), _ => None, 0), Some(true))

  test("division and modulo truncate toward zero, as LLVM sdiv/srem and BigInt (Rule E3.6.d)"):
    val (x, d) = (Var("x"), Var("d"))
    val i64 = List("x" -> VarType.I64, "d" -> VarType.I64)
    proved(Obligation(i64, Nil, Implies(Cmp(CmpOp.Gt, x, c(0)), Cmp(CmpOp.Lt, Div(x, c(2)), x))))
    proved(
      Obligation(
        i64,
        Nil,
        Implies(And(Cmp(CmpOp.Ge, x, c(0)), Cmp(CmpOp.Ge, d, c(1))), Cmp(CmpOp.Lt, Mod(x, d), d))
      )
    )
    proved(
      Obligation(
        i64,
        Nil,
        Implies(
          And(Cmp(CmpOp.Eq, x, c(-7)), Cmp(CmpOp.Eq, d, c(2))),
          And(Cmp(CmpOp.Eq, Div(x, d), c(-3)), Cmp(CmpOp.Eq, Mod(x, d), c(-1)))
        )
      )
    )

  test("a zero divisor and MIN / -1 are refuted by their range goals"):
    val x = Var("x")
    val zero = Obligation(
      u8x,
      List(Cmp(CmpOp.Eq, x, c(5))),
      And(Cmp(CmpOp.Neq, Const(0), Const(0)), Cmp(CmpOp.Le, Div(x, Const(0)), x))
    )
    assertEquals(refuted(zero), Map("x" -> BigInt(5)))
    val (a, b) = (Var("a"), Var("b"))
    val vars = List("a" -> VarType.I64, "b" -> VarType.I64)
    val noMin = Not(And(Cmp(CmpOp.Eq, a, c(VarType.I64.lo)), Cmp(CmpOp.Eq, b, c(-1))))
    val minDiv = Obligation(
      vars,
      List(Cmp(CmpOp.Eq, a, c(VarType.I64.lo)), Cmp(CmpOp.Eq, b, c(-1))),
      And(noMin, Cmp(CmpOp.Eq, Div(a, b), Div(a, b)))
    )
    assertEquals(refuted(minDiv), Map("a" -> VarType.I64.lo, "b" -> BigInt(-1)))

  test("a conditional integer term"):
    val x = Var("x")
    val i64 = List("x" -> VarType.I64)
    val abs = Ite(Cmp(CmpOp.Ge, x, c(0)), x, Sub(c(0), x))
    proved(Obligation(i64, Nil, Implies(Cmp(CmpOp.Eq, x, c(5)), Cmp(CmpOp.Eq, abs, c(5)))))
    assertEquals(
      refuted(Obligation(i64, Nil, Implies(Cmp(CmpOp.Eq, x, c(-5)), Cmp(CmpOp.Eq, abs, c(-5))))),
      Map("x" -> BigInt(-5))
    )

  test("uninterpreted functions are congruent; a countermodel over them is open"):
    val (a, b) = (Var("a"), Var("b"))
    val congruence = Implies(Cmp(CmpOp.Eq, a, b), Cmp(CmpOp.Eq, App("hash", List(a)), App("hash", List(b))))
    proved(Obligation(List("a" -> VarType.U8, "b" -> VarType.U8), Nil, congruence))
    val nonCongruence =
      Implies(Cmp(CmpOp.Neq, a, b), Cmp(CmpOp.Eq, App("hash", List(a)), App("hash", List(b))))
    prove(Obligation(List("a" -> VarType.U8, "b" -> VarType.U8), Nil, nonCongruence)) match
      case Result.Open("countermodel has uninterpreted symbols", _) => ()
      case other => fail(s"expected an open countermodel, got $other")
    proved(Obligation(List("a" -> Sort.Opaque("Self"), "b" -> Sort.Opaque("Self")), Nil, congruence))

  test("compile-time finite enumeration decides small finite domains (Rule P7.3)"):
    val vars = List("x" -> VarType.U8)
    val good = Obligation(vars, Nil, Implies(Cmp(CmpOp.Lt, x, c(16)), Cmp(CmpOp.Le, Mul(x, x), c(255))))
    val all = Prover.defaultBudget
    assertEquals(Prover.enumerate(good, all), Some(Result.Proved(256)))
    assertEquals(prove(good), Result.Proved(256))
    val bad = Obligation(vars, Nil, Implies(Cmp(CmpOp.Le, x, c(16)), Cmp(CmpOp.Le, Mul(x, x), c(255))))
    assertEquals(Prover.enumerate(bad, all), Some(Result.Refuted(Map("x" -> BigInt(16)), 17)))
    assertEquals(prove(bad), Result.Refuted(Map("x" -> BigInt(16)), 17))
    assertEquals(Prover.enumerate(Obligation(vars, Nil, Cmp(CmpOp.Le, x, c(255))), all, 255), None)
    val wide = Obligation(List("x" -> VarType.U8, "y" -> VarType.U8), Nil, Formula.Lit(true))
    assertEquals(Prover.enumerate(wide, all), None)
    assertEquals(Prover.enumerate(Obligation(List("a" -> Sort.Opaque("Self")), Nil, Formula.Lit(true)), all), None)
    val excluded = Or(Formula.BoolVar("b"), Not(Formula.BoolVar("b")))
    assertEquals(Prover.enumerate(Obligation(List("b" -> VarType.Bool), Nil, excluded), all), Some(Result.Proved(2)))

  test("Rule P7.3: each case is one step of the one budget; over it the goal is open with the budget's steps"):
    val good =
      Obligation(List("x" -> VarType.U8), Nil, Implies(Cmp(CmpOp.Lt, x, c(16)), Cmp(CmpOp.Le, Mul(x, x), c(255))))
    assertEquals(prove(good, 256), Result.Proved(256))
    assertEquals(prove(good, 255), Result.Open(Prover.exhausted, 255))
    assertEquals(prove(good, 0), Result.Open(Prover.exhausted, 0))
    val bad =
      Obligation(List("x" -> VarType.U8), Nil, Implies(Cmp(CmpOp.Le, x, c(16)), Cmp(CmpOp.Le, Mul(x, x), c(255))))
    assertEquals(prove(bad, 17), Result.Refuted(Map("x" -> BigInt(16)), 17))
    assertEquals(prove(bad, 16), Result.Open(Prover.exhausted, 16))

  test("Rule P7.3: the cutoff of 1 024 cases is the largest domain tried; an undefined goal is open"):
    val (b, d) = (Formula.BoolVar("b"), Formula.BoolVar("d"))
    val square = Cmp(CmpOp.Ge, Mul(x, x), c(0))
    val at = List("x" -> VarType.I8, "b" -> VarType.Bool, "d" -> VarType.Bool)
    assertEquals(Prover.enumerate(Obligation(at, Nil, Or(square, And(b, d))), 2000), Some(Result.Proved(1024)))
    val over = at :+ ("e" -> VarType.Bool)
    assertEquals(Prover.enumerate(Obligation(at, Nil, square), 2000, maxCases = 1023), None)
    assertEquals(Prover.enumerate(Obligation(over, Nil, square), 5000), None)
    assertEquals(prove(Obligation(over, Nil, square)), Result.Open("product of two variables", 0))
    val undefined = Obligation(List("x" -> VarType.U8), Nil, Cmp(CmpOp.Le, Div(c(1), x), c(1)))
    assertEquals(Prover.enumerate(undefined, 10), Some(Result.Open("an operation without a value", 1)))

  test("show and renamed cover every term: division, remainder, conditional, uninterpreted call"):
    val d = Var("d")
    val t = Ite(Cmp(CmpOp.Gt, x, c(0)), Div(x, d), App("f", List(Mod(x, d), Add(x, c(1)))))
    val f = Cmp(CmpOp.Le, Mul(c(2), Sub(t, x)), c(9))
    assertEquals(Obligation.show(f), "2 * ((if x > 0: (x / d) else: f((x % d), (x + 1))) - x) <= 9")
    val renamed = Obligation.renamed(f, _ + "'")
    assertEquals(Obligation.show(renamed), "2 * ((if x' > 0: (x' / d') else: f((x' % d'), (x' + 1))) - x') <= 9")
    assertEquals(Obligation.names(renamed), Set("x'", "d'"))

  /** A list of `u64`: the shape the data cases below share. */
  private val listShape = DataSort(
    "List",
    List(DataVariant("Nil", Nil), DataVariant("Cons", List("head" -> VarType.U64, "tail" -> Sort.Data("List"))))
  )

  private def nil = Term.Ctor("List", "Nil", Nil)
  private def cons(h: Term, t: Term) = Term.Ctor("List", "Cons", List(h, t))
  private def head(t: Term) = Term.Field("List", "Cons", "head", t)
  private val listVars = List("h" -> VarType.U64, "t" -> Sort.Data("List"))

  test("data constructors are injective and disjoint, a selector recovers its field, a tester tells a variant"):
    val vars = List("h1" -> VarType.U64, "t1" -> Sort.Data("List"), "h2" -> VarType.U64, "t2" -> Sort.Data("List"))
    val injective = Implies(
      Cmp(CmpOp.Eq, cons(Var("h1"), Var("t1")), cons(Var("h2"), Var("t2"))),
      Cmp(CmpOp.Eq, Var("h1"), Var("h2"))
    )
    proved(Obligation(vars, Nil, injective, List(listShape)))
    proved(Obligation(listVars, Nil, Cmp(CmpOp.Neq, nil, cons(Var("h"), Var("t"))), List(listShape)))
    proved(Obligation(listVars, Nil, Cmp(CmpOp.Eq, head(cons(Var("h"), Var("t"))), Var("h")), List(listShape)))
    proved(Obligation(listVars, Nil, Not(Formula.Test("List", "Nil", cons(Var("h"), Var("t")))), List(listShape)))
    val xs = Var("xs")
    val either = Or(Formula.Test("List", "Nil", xs), Formula.Test("List", "Cons", xs))
    proved(Obligation(List("xs" -> Sort.Data("List")), Nil, either, List(listShape)))

  test("a field of an integer type is in its type's range, both ends; a false goal over data is open, never proved"):
    val byteShape = DataSort("Bytes", List(DataVariant("B", List("b" -> VarType.U8))))
    val bv = Var("bs")
    val top = Cmp(CmpOp.Le, Term.Field("Bytes", "B", "b", bv), c(255))
    proved(Obligation(List("bs" -> Sort.Data("Bytes")), Nil, top, List(byteShape)))
    val xs = Var("xs")
    proved(Obligation(
      List("xs" -> Sort.Data("List")),
      Nil,
      Implies(Formula.Test("List", "Cons", xs), Cmp(CmpOp.Ge, head(xs), c(0))),
      List(listShape)
    ))
    val tooSmall = Implies(Formula.Test("List", "Cons", xs), Cmp(CmpOp.Lt, head(xs), c(5)))
    prove(Obligation(List("xs" -> Sort.Data("List")), Nil, tooSmall, List(listShape))) match
      case Result.Open("countermodel has uninterpreted symbols", _) => ()
      case other                                                    => fail(s"expected open, got $other")

  test("a premise is instantiated at the goal's ground terms of its binder's sort, never at others"):
    val size = (t: Term) => App("Self.size", List(t))
    val premise = Formula.All(List("s" -> Sort.Opaque("Self")), Cmp(CmpOp.Ge, size(Var("s")), c(1)))
    proved(Obligation(List("s0" -> Sort.Opaque("Self")), List(premise), Cmp(CmpOp.Ge, size(Var("s0")), c(1))))
    val onData = Formula.All(List("b" -> Sort.Data("List")), Cmp(CmpOp.Le, head(Var("b")), c(24)))
    proved(Obligation(listVars, List(onData), Cmp(CmpOp.Le, head(cons(Var("h"), Var("t"))), c(24)), List(listShape)))

    /** `x <= 255 || g(d) == 1` is true of every `u8`: instantiated only at `u8` terms, it never gives `g(d) == 1`. */
    val g = App("g", List(Var("d")))
    val ranged = Formula.All(
      List("y" -> VarType.U8),
      Or(Cmp(CmpOp.Le, Var("y"), c(255)), Cmp(CmpOp.Eq, App("g", List(Var("d0"))), c(1)))
    )
    val closed = Formula.All(
      List("d0" -> Sort.Opaque("Self"), "y" -> VarType.U8),
      Or(Cmp(CmpOp.Le, Var("y"), c(255)), Cmp(CmpOp.Eq, App("g", List(Var("d0"))), c(1)))
    )
    val vars = List("d" -> Sort.Opaque("Self"), "z" -> VarType.U16)
    val goal = Implies(Cmp(CmpOp.Gt, Var("z"), c(255)), Cmp(CmpOp.Eq, g, c(1)))
    assertEquals(prove(Obligation(vars, List(closed), goal)).productPrefix, "Open")
    assertEquals(prove(Obligation(vars, List(ranged), goal)), Result.Open("undeclared variable d0", 0))

  test("a data type without a variant, or with a field outside the fragment, leaves the obligation open"):
    assertEquals(
      prove(Obligation(Nil, Nil, Formula.Lit(true), List(DataSort("Empty", Nil)))),
      Result.Open("data type Empty has no variants", 0)
    )
    val odd = DataSort("Odd", List(DataVariant("Only", List("f" -> Sort.Opaque("Self")))))
    assertEquals(
      prove(Obligation(List("x" -> Sort.Opaque("Self")), Nil, Formula.Lit(true), List(odd))),
      Result.Open("a field of type Self is outside the fragment", 0)
    )
    assertEquals(
      Prover.enumerate(
        Obligation(List("xs" -> Sort.Data("List")), Nil, Formula.Lit(true), List(listShape)),
        Prover.defaultBudget
      ),
      None
    )

  test("a walk goes from a formula into its terms and back, and a premise's binders are not free"):
    val inner = Cmp(CmpOp.Lt, Var("x"), Ite(Formula.BoolVar("b"), App("f", List(Var("y"))), Const(1)))
    val f = Not(And(Formula.All(List("x" -> VarType.U8), inner), Formula.Test("D", "V", Var("z"))))
    assertEquals(Obligation.names(f), Set("b", "y", "z"))
    assertEquals(Obligation.names(And(f, inner)), Set("x", "b", "y", "z"))
    assertEquals(
      Prover.formulaTerms(inner),
      List(
        Var("x"),
        Ite(Formula.BoolVar("b"), App("f", List(Var("y"))), Const(1)),
        Var("b"),
        App("f", List(Var("y"))),
        Var("y"),
        Const(1)
      )
    )
