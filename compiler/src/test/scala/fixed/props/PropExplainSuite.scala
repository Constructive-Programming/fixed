package fixed.props

import fixed.diagnostics.{DiagCode, Diagnostic}
import fixed.driver.{CompilationUnit, Compiler}
import fixed.prover.{Formula, Induction, Obligation, PropStatus, PropsLock, Prover, Result, Term}
import fixed.source.SourceFile

/** What is said of an open prop (`spec/properties.md` Rule P7.6.a): `W121`, with what the prover did. */
class PropExplainSuite extends fixed.SlowTests:
  /** A machine whose `Add` asks for the form of its stack, so that the prover does not read `exec(K.Add(n), s)` by
    * its body where `s` is not known: a lemma has to say what it is.
    */
  private val machine =
    """data L:
      |    N
      |    C(h: u64, t: L)
      |data K:
      |    Push(n: u64)
      |    Add(n: u64)
      |    Seq(a: K, b: K)
      |data E:
      |    Num(n: u64)
      |    Plus(e: E, n: u64)
      |fn bump(n: u64, s: L) -> L = match s:
      |    L.C(h, t) => L.C(h.wrappingAdd(n), t)
      |    L.N => s
      |rec fn exec(k: K, s: L) -> L = match k:
      |    K.Push(n) => L.C(n, s)
      |    K.Add(n) => bump(n, s)
      |    K.Seq(a, b) => exec(b, exec(a, s))
      |rec fn eval(e: E) -> u64 = match e:
      |    E.Num(n) => n
      |    E.Plus(d, n) => eval(d).wrappingAdd(n)
      |rec fn comp(e: E) -> K = match e:
      |    E.Num(n) => K.Push(n)
      |    E.Plus(d, n) => K.Seq(comp(d), K.Add(n))
      |""".stripMargin

  private val correct = "prop correct: forall (e: E, s: L) -> exec(comp(e), s) == L.C(eval(e), s)\n"

  private def compiled(code: String, steps: Long, requireProved: Boolean = false): CompilationUnit =
    val source = SourceFile.fromString("<unit>", s"$code\nfn main() -> () = ()\n")
    Compiler.compile(CompilationUnit(source, proverSteps = steps, requireProved = requireProved))

  /** The `W121`s of `code`. */
  private def explained(code: String, steps: Long = Prover.defaultBudget): List[Diagnostic] =
    val unit = compiled(code, steps)
    assertEquals(unit.diagnostics.filter(_.isError), Nil)
    unit.diagnostics.filter(_.code == DiagCode.W121)

  test("a proved prop has no W121, and under --require-proved an open one has E106 with the same hint instead"):
    assertEquals(explained(machine + "prop pushed: forall (n: u64, s: L) -> exec(K.Push(n), s) == L.C(n, s)\n"), Nil)
    val List(warned) = explained(machine + correct): @unchecked
    val strict = compiled(machine + correct, Prover.defaultBudget, requireProved = true).diagnostics
    assertEquals(strict.filter(_.code == DiagCode.W121), Nil)
    val List(refused) = strict.filter(_.code == DiagCode.E106): @unchecked
    assert(refused.suggestion.exists(_.endsWith(warned.suggestion.getOrElse("?"))), refused.suggestion)

  test("the lock keeps what was said of an open prop, and a record of one that is not open may not hold it"):
    val unit = compiled(machine + correct, Prover.defaultBudget)
    val told = unit.props.find(_.name == "correct").flatMap(_.explained).getOrElse(fail("nothing said"))
    assert(told.contains("\nopen case: e = Plus(e'e, e'n)"), told)
    val v = unit.props.find(_.name == "correct").get
    val entry =
      PropsLock.Entry(v.name, v.status, v.result, v.key, Prover.version, 100, file = "a.fixed", explained = v.explained)
    assertEquals(PropsLock.parse(entry.line).flatMap(_.explained), Some(told))
    val proved = entry.copy(status = PropStatus.Proved, result = Result.Proved(1))
    assertEquals(PropsLock.parse(proved.line), None)

  test("a prop of a capability has no W121; under --require-proved its E106 has the hint"):
    val law = "cap Sum of (N is Numeric + Eq):\n    prop z: forall (a: N) -> a.wrappingAdd(1) != a\n"
    assertEquals(explained(law), Nil)
    val List(refused) = compiled(law, Prover.defaultBudget, requireProved = true).diagnostics: @unchecked
    assertEquals(refused.code, DiagCode.E106)
    assert(refused.suggestion.exists(_.startsWith("the search ended without a proof (")), refused.suggestion)

  test("a prop outside the fragment is said not to be read, with the reason"):
    val List(d) = explained("prop minus: forall (x: N is Integral) -> -x == 0 - x\n"): @unchecked
    assertEquals(d.message, "prop minus is open: the prover does not read it: UnaryOp is outside the fragment")
    assertEquals(d.suggestion, None)

  test("a result with no induction to tell of, as a lock written before has it, is told by its reason and steps"):
    val told = PropExplain.text(Result.Open("`f` calls itself", 5), 100, true, true, None, Nil)
    assertEquals(told, "the search ended without a proof (5 of 100 steps)\nwithout induction: `f` calls itself")

  test("a case that was given fewer instances than were found says so, and no more than four calls are listed"):
    val calls = (1 to 6).toList.map(i => Term.App("f", List(Term.Const(i))) -> List.empty[String])
    val case1 = Induction.Told(Nil, Formula.Lit(false), List("l" -> 24), 0, cut = true, calls)
    val ob = Obligation(Nil, Nil, Formula.Lit(false))
    val tried = PropExplain.Tried(Induction.Attempt(List(ob), Set("l"), told = List(case1)), 50, 0, Result.Open("", 9))
    val lines = PropExplain.text(Result.Open("", 9), 100, true, true, None, List(tried)).linesIterator.toList
    assert(lines.contains("  more instances of a lemma were found than a case is given"), lines)
    assert(lines.contains("  and of 2 more calls"), lines)
    assert(lines.contains("  given: l ×24"), lines)
    assert(lines.contains("  the prover: open after 9 steps"), lines)

  test("a lemma with a binder that no call of it names is said to have no instance anywhere"):
    val both = "assume prop both: forall (n: u64, k: u64) -> eval(E.Num(n)) == n || k < 5\n"
    val List(d) = explained(machine + both + correct): @unchecked
    val hint = d.suggestion.getOrElse("")
    assert(
      hint.contains("lemmas with no instance anywhere, since no call or operation in them names some binder: both"),
      hint
    )

  test("the first case that an induction does not show, and the call that nothing is given of"):
    val List(d) = explained(machine + correct): @unchecked
    assert(d.message.startsWith("prop correct is open: the search ended without a proof ("), d.message)
    val hint = d.suggestion.getOrElse("")
    assert(hint.contains("induction on e"), hint)
    assert(hint.contains("0 of 2 cases shown"), hint)
    assert(hint.contains("open case: e = Plus(e'e, e'n)"), hint)
    assert(hint.contains("nothing is given of: exec(Add(e'n), exec(comp(e'e), "), hint)

  test("a lemma of the call's form that has no instance for it is named"):
    val twice = "exec(K.Add(n), exec(K.Add(n), s)) == bump(n, bump(n, s))"
    val List(d) = explained(s"${machine}assume prop twice: forall (n: u64, s: L) -> $twice\n$correct"): @unchecked
    val hint = d.suggestion.getOrElse("")
    assert(hint.contains("a call of this form, but with no instance for it: twice"), hint)

  test("a budget that ran out is told apart from a search that ended"):
    val List(d) = explained(machine + correct, steps = 100): @unchecked
    assert(d.message.startsWith("prop correct is open: the budget ran out ("), d.message)

  test("too many cases for an induction, with the number of each variable"):
    val five = "data F:\n    A\n    B\n    C\n    D\n    G(f: F)\n"
    val same = "rec fn deep(f: F) -> bool = match f:\n    F.G(g) => deep(g)\n    _ => true\n"
    val prop = "prop all: forall (a: F, b: F, c: F) -> deep(a) && deep(b) && deep(c)\n"
    val List(d) = explained(five + same + prop): @unchecked
    val hint = d.suggestion.getOrElse("")
    assert(
      hint.contains("no induction: the data variables have 125 cases together, more than 64 (a: 5, b: 5, c: 5)"),
      hint
    )
