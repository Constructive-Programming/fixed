package fixed.prover

import java.nio.file.{Files, Path}

import fixed.util.{DiagCode, SourceFile}
import fixed.{CompilationUnit, Compiler}

/** `props.lock` (`spec/properties.md` Rule P7.1.b): written after a compile, read before proving. */
class PropsLockSuite extends munit.FunSuite:

  /** A fresh directory under the build's target, never the system's temporary directory. */
  private def dir(name: String): Path =
    val d = Path.of("compiler/target/props-lock-test", name)
    if Files.exists(d) then scala.util.Using.resource(Files.list(d))(_.forEach(f => Files.delete(f)))
    Files.createDirectories(d)

  private def compile(
      file: Path,
      props: List[String],
      prover: (Obligation, Long) => Result = Prover.prove,
      steps: Long = Prover.defaultBudget
  ): CompilationUnit =
    val code = ("cap Checked:" :: props.map("    " + _)).mkString("", "\n", "\nfn main() -> () = ()\n")
    val _ = Files.writeString(file, code)
    val unit =
      Compiler.compile(CompilationUnit(SourceFile.fromPath(file.toString), proverSteps = steps, prover = prover))
    PropsLock.record(unit)

  private val fits = "prop fits: forall (x: u8) suchThat x <= 150 -> x + 100 <= 255"
  private val small = "prop small: forall (x: i8) suchThat x < 60 && x > -60 -> x * 2 < 120"
  private val ofSelf = "prop ofSelf: forall (s: Self) -> true"

  private def recorded(unit: CompilationUnit) = unit.props.map(v => v.name -> v.recorded)

  /** What `run` gives with a prover that counts its calls, and the count. */
  private def counted(run: ((Obligation, Long) => Result) => CompilationUnit): (CompilationUnit, Int) =
    val calls = java.util.concurrent.atomic.AtomicInteger()
    val unit = run((ob, budget) =>
      val _ = calls.incrementAndGet()
      Prover.prove(ob, budget)
    )
    (unit, calls.get)

  /** The lines of the lock's section whose header starts with `header`, the header first. */
  private def section(lock: Path, header: String = "# props.lock:"): List[String] =
    Files.readString(lock).linesIterator.toList.dropWhile(!_.startsWith(header)) match
      case h :: rest => h :: rest.takeWhile(!_.startsWith("#"))
      case Nil       => Nil

  test("a second compile takes the results from the lock, not the prover; the file is sorted and stable"):
    val file = dir("second").resolve("a.fixed")
    val first = compile(file, List(small, fits, ofSelf))
    assertEquals(recorded(first).map(_._2), List(false, false, false))
    val text = Files.readString(file.resolveSibling("props.lock"))
    val lines = section(file.resolveSibling("props.lock"))
    assert(lines.head.startsWith("# props.lock:"), text)
    assertEquals(
      lines.tail.map(_.split(" ").take(3).mkString(" ")),
      List(
        "a.fixed:Checked.fits proved " + first.props(1).result.steps,
        "a.fixed:Checked.ofSelf open 0",
        "a.fixed:Checked.small proved " + first.props(0).result.steps
      )
    )
    assert(lines(2).endsWith(s" 0 - ${Prover.version} 100000 binder s of a type outside the fragment"), text)
    val second = compile(file, List(small, fits, ofSelf))
    assertEquals(recorded(second), List("Checked.small" -> true, "Checked.fits" -> true, "Checked.ofSelf" -> false))
    assertEquals(second.props.map(_.result), first.props.map(_.result))
    assertEquals(Files.readString(file.resolveSibling("props.lock")), text)

    /** A result planted in the lock under the right key is what the next compile reports: it was not proved again. */
    val planted = text.linesIterator.toList.map(l =>
      if l.startsWith("a.fixed:Checked.small ") then
        l.split(" ").updated(1, "open").updated(2, "7").mkString("", " ", " planted")
      else l
    )
    val _ = Files.writeString(file.resolveSibling("props.lock"), planted.mkString("", "\n", "\n"))
    assertEquals(compile(file, List(small, fits, ofSelf)).props(0).result, Result.Open("planted", 7))

  test("an assumed prop is recorded with its status and the reason, a refuted one as failed; neither is taken back"):
    val file = dir("assumed").resolve("a.fixed")
    val props = List(
      "assume prop few: forall (x: u8) -> x < 10",
      "assume prop none: forall (s: Self) -> true",
      "assume prop easy: forall (x: u8) -> x <= 255"
    )
    val first = compile(file, props)
    val lines = section(file.resolveSibling("props.lock")).tail
    assertEquals(
      lines.map(l => l.split(" ").take(2).mkString(" ")),
      List("a.fixed:Checked.easy proved", "a.fixed:Checked.few failed", "a.fixed:Checked.none assumed")
    )
    assert(lines(2).endsWith(" binder s of a type outside the fragment"), lines)
    assert(lines(1).endsWith(s" ${Prover.version} 100000"), "a failed line holds no reason and no counterexample")
    val second = compile(file, props)
    assert(second.props.forall(!_.recorded), "a failed line reads no line of the file")
    assertEquals(second.props.map(_.status), first.props.map(_.status))
    assertEquals(second.diagnostics.map(_.code), List(DiagCode.E102, DiagCode.W108), "W108 also from the lock")
    val failed = compile(file, List("prop many: forall (x: u8) -> x < 10"))
    val many = section(file.resolveSibling("props.lock")).tail.filter(_.startsWith("a.fixed:Checked.many "))
    assert(failed.hasErrors && many.size == 1 && many.head.split(" ")(1) == "failed", many)
    assert(!many.head.contains("counterexample"), many)

  test("Rule P7.1.b: an `assume prop` refuted by enumeration is a failed line; its counterexample is in E102 only"):
    val file = dir("enumerated").resolve("a.fixed")
    val square = "assume prop square: forall (x: u8) -> x < 16 implies x * x != 49"
    val unit = compile(file, List(square))
    assertEquals(
      unit.diagnostics.map(d => (d.code, d.message)),
      List((DiagCode.E102, "prop failed: Checked.square; counterexample: x = 7"))
    )
    val line = section(file.resolveSibling("props.lock")).tail
    assertEquals(line.map(_.split(" ").take(2).mkString(" ")), List("a.fixed:Checked.square failed"))
    assert(line.head.endsWith(s" ${Prover.version} 100000"), line)
    assertEquals(unit.props.map(_.status), List(PropStatus.Failed))
    assertEquals(unit.props.map(_.result), List(Result.Refuted(Map("x" -> BigInt(7)), 8)), "the eighth case enumerated")

  test("a unit with a failed prop records the range goals of its props, the same on every compile"):
    val file = dir("failedGoals").resolve("a.fixed")
    val props = List(fits, "prop bad: forall (x: u8) -> x < 10")
    val goals = () => section(file.resolveSibling("props.lock"), "# range goals:").tail
    val first = compile(file, props)
    assertEquals(first.diagnostics.map(_.code), List(DiagCode.E102))
    val written = goals()
    val base = dir("failedGoalsBase").resolve("a.fixed")
    val _ = compile(base, List("prop bad: forall (x: u8) -> x < 10"))
    val baseline = section(base.resolveSibling("props.lock"), "# range goals:").tail
    assertEquals(written.diff(baseline).size, 1, "the goal of `x + 100`, beside the prelude's")
    assertEquals(written.size, first.goals.size)
    val _ = compile(file, props)
    assertEquals(goals(), written)

  test("a unit with E103 reaches no verdict and writes no line; the prover's version is part of every line"):
    val file = dir("arith").resolve("a.fixed")
    val _ = compile(file, List(fits, small))
    val before = Files.readString(file.resolveSibling("props.lock"))
    assert(before.contains(" princess-2025-06-25+11 "), before)
    val broken = compile(file, List(fits, small, "prop grows: forall (x: u8) -> x + 1 > x"))
    assertEquals((broken.diagnostics.map(_.code), broken.props), (List(DiagCode.E103), Nil))
    assertEquals(Files.readString(file.resolveSibling("props.lock")), before, "the lock is not written")
    val old = before.replace(Prover.version, "princess-2025-06-25+5")
    val _ = Files.writeString(file.resolveSibling("props.lock"), old)
    assertEquals(recorded(compile(file, List(fits, small))), List("Checked.fits" -> false, "Checked.small" -> false))
    val rewritten = Files.readString(file.resolveSibling("props.lock"))
    assert(rewritten.contains(Prover.version) && !rewritten.contains("+5"), rewritten)

  test("an unchanged file with no failed prop is read back without the prover; `assume` changes every key"):
    val file = dir("premises").resolve("a.fixed")
    val props = List(
      "fn size -> u64",
      "assume prop pos: forall (s: Self) -> s.size > 0",
      "prop one: forall (s: Self) -> s.size >= 1",
      "prop refl: forall (s: Self) -> s.size == s.size",
      "prop arith: forall (x: u8) -> x <= 255",
      "prop big: forall (s: Self) -> s.size > 5"
    )
    val first = compile(file, props)
    assertEquals(first.props.map(v => v.name -> v.status).toMap.apply("Checked.one"), PropStatus.Assumed)
    val one = section(file.resolveSibling("props.lock")).filter(_.startsWith("a.fixed:Checked.one "))
    assert(
      one.size == 1 && one.head.split(" ")(1) == "assumed" && one.head.endsWith(" rests on Checked.pos"),
      one
    )
    val (second, calls) = counted(compile(file, props, _))
    assertEquals(calls, 0, "no prop is proved again")
    assertEquals(second.props, first.props.map(_.copy(recorded = true)))

    /** A `failed` line reads no line: the file is proved again, in the rounds of a compile without the lock. */
    val withBad = props :+ "prop bad: forall (x: u8) -> x < 10"
    val _ = compile(file, withBad)
    val again = compile(file, withBad)
    val _ = Files.delete(file.resolveSibling("props.lock"))
    val lockless = compile(file, withBad)
    assert(again.props.forall(!_.recorded), again.props)
    assertEquals((again.props, again.diagnostics), (lockless.props, lockless.diagnostics))

    val plain = compile(file, props.map(_.replace("assume prop pos", "prop pos")))
    val (before, after) = (first.props.map(v => v.name -> v).toMap, plain.props.map(v => v.name -> v).toMap)
    assert(before.keySet.forall(n => after(n).key != before(n).key && !after(n).recorded), after)
    assertEquals((after("Checked.pos").status, after("Checked.one").status), (PropStatus.Open, PropStatus.Open))

    /** A lock that lacks one prop's line is not read at all: the results are those of a compile without it. */
    val lock = file.resolveSibling("props.lock")
    val _ = compile(file, props)
    val text = Files.readString(lock)
    val _ = Files.writeString(lock, text.linesIterator.filterNot(_.startsWith("a.fixed:Checked.big ")).mkString("\n"))
    val partial = compile(file, props)
    val _ = Files.delete(lock)
    val fresh = compile(file, props)
    assert(partial.props.forall(!_.recorded), partial.props)
    assertEquals(partial.props, fresh.props)

  test(
    "a prop refuted only in a round with premises gives the same verdicts and diagnostics with and without the lock"
  ):
    val file = dir("late").resolve("a.fixed")
    val props = List(
      "fn size -> u64",
      "assume prop pos: forall (s: Self) -> s.size > 0",
      "prop one: forall (s: Self) -> s.size >= 1",
      "prop late: forall (s: Self, x: u8) -> x < 10 || s.size == 0"
    )

    /** The real prover never refutes with premises; this one refutes `late` only where a premise is given. */
    def late(ob: Obligation, budget: Long): Result =
      if !ob.goal.toString.contains("Const(10)") then Prover.prove(ob, budget)
      else if ob.hypotheses.isEmpty then Result.Open("stub", 1)
      else Result.Refuted(Map("x" -> 255, "s" -> 0), 1)
    val lockless = compile(file, props, late)
    assertEquals(lockless.props.map(v => v.name -> v.status).toMap.apply("Checked.late"), PropStatus.Failed)
    val again = compile(file, props, late)
    assert(again.props.forall(!_.recorded), again.props)
    assertEquals((again.props, again.diagnostics), (lockless.props, lockless.diagnostics))

  test("a reason is read back as a compile without the lock reports it, and never as `rests on`"):
    def back(why: String) =
      PropsLock.parse(PropsLock.Entry("a.fixed:C.p", PropStatus.Open, Result.Open(why, 3), "k", "v", 7).line)
        .map(e => (e.result, e.used))
    assertEquals(back("rests on C.q"), Some((Result.Open("rests on C.q", 3), Nil)))
    assertEquals(back("\\ a"), Some((Result.Open("\\ a", 3), Nil)))
    assertEquals(back("a\n  b"), Some((Result.Open("a b", 3), Nil)))
    assertEquals(PropsLock.normalised(Result.Open("a\n  b", 3)), Result.Open("a b", 3))

  test("editing a prop's body invalidates every line of its file, and so does another budget"):
    val file = dir("edit").resolve("a.fixed")
    val _ = compile(file, List(fits, small))
    val edited = compile(file, List(fits.replace("150", "155"), small))
    assertEquals(recorded(edited), List("Checked.fits" -> false, "Checked.small" -> false))
    val budget = compile(file, List(fits.replace("150", "155"), small), steps = 5000)
    assertEquals(recorded(budget).map(_._2), List(false, false))
    assert(Files.readString(file.resolveSibling("props.lock")).contains(" 5000"))

  test("the lines of another file beside it are kept; a refuted prop is recorded as failed"):
    val d = dir("two")
    val _ = compile(d.resolve("a.fixed"), List(fits))
    val b = compile(d.resolve("b.fixed"), List("prop bounded: forall (x: u8) -> x < 255", small))
    assertEquals(b.diagnostics.map(_.code), List(DiagCode.E102))
    val names = section(d.resolve("props.lock")).tail.map(_.takeWhile(_ != ' '))
    assertEquals(names, List("a.fixed:Checked.fits", "b.fixed:Checked.bounded", "b.fixed:Checked.small"))
    assert(Files.readString(d.resolve("props.lock")).contains("b.fixed:Checked.bounded failed "))
    val again = compile(d.resolve("b.fixed"), List("prop bounded: forall (x: u8) -> x < 255", small))
    assertEquals(again.diagnostics.map(_.code), List(DiagCode.E102), "proved again, so reported again")

  test("lines the compile does not own, readable or not, are kept as they are"):
    val file = dir("foreign").resolve("a.fixed")
    val lock = file.resolveSibling("props.lock")
    val foreign = List("y.fixed:Q.q proved 3 k v 7", "z.fixed:Q.p tested 100 k v 7")
    val (goal, budget) = ("goal y.fixed k proved 3 v", "budget y.fixed 5")
    val _ = Files.writeString(lock, ("# a note by hand" :: budget :: goal :: foreign).mkString("", "\n", "\n"))
    val _ = compile(file, List(fits))
    val text = Files.readString(lock).linesIterator.toList
    val props = text.drop(1).takeWhile(!_.startsWith("# range goals:"))
    assertEquals(props.filterNot(_.startsWith("a.fixed:")), "# a note by hand" :: foreign)
    assertEquals(props.map(_.takeWhile(_ != ' ')), List("#", "a.fixed:Checked.fits", "y.fixed:Q.q", "z.fixed:Q.p"))
    assert(section(lock, "# range goals:").contains(goal), text)
    assertEquals(section(lock, "# budgets:").tail, List("budget a.fixed 100000", budget))

  /** `code` compiled from `file` with `steps`, recorded; and the number of times it called the prover. */
  private def compileCounting(file: Path, code: String, steps: Long = Prover.defaultBudget): (CompilationUnit, Int) =
    val _ = Files.writeString(file, code)
    val source = SourceFile.fromPath(file.toString)
    counted(p => PropsLock.record(Compiler.compile(CompilationUnit(source, proverSteps = steps, prover = p))))

  /** Each checked operation's decision, by position: its checks of Overflow and DivideByZero. */
  private def rows(unit: CompilationUnit): List[(Int, Boolean, Boolean)] =
    val s = unit.typing.get
    s.types.trees.flatMap(t =>
      s.types.resolution(t).collect { case fixed.typer.Resolution.Arith(o, z) => (t.span.start, o, z) }
    )
      .sorted

  private val arithmetic = "fn f(x: u8) -> u8 = if x < 100: x + 1 else: 0\n" +
    "fn g(x: u64, y: u64) -> u64 with Overflow = x + y\nfn m(x: u8, y: u8) -> u8 with Overflow = x * y\n" +
    "fn main() -> () = ()\n"

  test("props reach the prover through the compilation unit's seam; a second compile takes them from the lock"):
    val code = (props: String) => s"cap Checked:\n    fn size -> u64\n$props\nfn main() -> () = ()\n"
    val (_, base) = compileCounting(dir("seam0").resolve("a.fixed"), code(""))
    val file = dir("seam").resolve("a.fixed")
    val props = s"    prop total: forall (x: u8, y: u8) -> x < y || x >= y\n    $ofSelf"
    val (_, calls) = compileCounting(file, code(props))
    assertEquals(calls - base, 1, "the prop in the fragment, not the open one")
    assertEquals(compileCounting(file, code(props))._2, 0, "every result taken from the lock")

  test("Rule P7.3: a goal left open by a budget of 0 is not kept; a later budget enumerates it"):
    val file = dir("zero").resolve("a.fixed")
    val code = "fn sq(x: u8) -> u8 with Overflow = if x < 16: x * x else: 0\nfn main() -> () = ()\n"
    val (none, _) = compileCounting(file, code, steps = 0)
    assertEquals(none.diagnostics.map(_.code), Nil, "the goal is open, so Overflow is performed")
    assert(Files.readString(file.resolveSibling("props.lock")).contains(" open 0 "), "recorded as out of budget")
    val (full, _) = compileCounting(file, code)
    assertEquals(full.diagnostics.map(_.code), List(DiagCode.W081), "proved again: Overflow is declared and unused")

  test("Rule E3.6.e: range goals are recorded in a section of their own; the next compile calls the prover for none"):
    val file = dir("goals").resolve("a.fixed")
    val (first, calls) = compileCounting(file, arithmetic)
    assert(calls > 0)
    val lock = Files.readString(file.resolveSibling("props.lock"))
    val goals = section(file.resolveSibling("props.lock"), "# range goals:").tail
    assertEquals(goals.size, first.goals.size)
    assert(goals.forall(_.startsWith("goal a.fixed ")), lock)
    assert(goals.exists(_.contains(" proved ")) && goals.exists(_.contains(" refuted ")), lock)
    assert(goals.exists(_.endsWith(" product of two variables")), lock)
    assert(lock.linesIterator.contains("budget a.fixed 100000"), lock)
    (1 to 2).foreach { _ =>
      val (again, none) = compileCounting(file, arithmetic)
      assertEquals(none, 0, "every goal taken from the lock")
      assertEquals(rows(again), rows(first), "the same rows on every run")
      assertEquals(again.diagnostics, first.diagnostics)
      assertEquals(Files.readString(file.resolveSibling("props.lock")), lock)
    }

  test(
    "Rule P7.1.a: the budget is the flag's, else the lock's, else the default; a goal out of budget is proved again"
  ):
    val file = dir("budget").resolve("a.fixed")
    val declared = arithmetic.replace("-> u8 =", "-> u8 with Overflow =")
    val source = SourceFile.fromPath(Files.writeString(file, declared).toString)
    assertEquals(PropsLock.budget(source, None), Prover.defaultBudget, "no lock")
    val _ = compileCounting(file, declared, steps = 1)
    assertEquals(PropsLock.budget(source, None), 1L, "the lock's")
    assertEquals(PropsLock.budget(source, Some(7)), 7L, "the flag's")
    val exhausted = Files.readString(file.resolveSibling("props.lock")).linesIterator.count(l =>
      l.startsWith("goal a.fixed ") && l.endsWith(" budget exhausted")
    )
    assert(exhausted > 0)
    assert(exhausted < section(file.resolveSibling("props.lock"), "# range goals:").tail.size, "some goals are taken")
    assertEquals(compileCounting(file, declared, steps = 1)._2, exhausted, "a failed goal is never reused")

  test("an undeclared effect whose goal ran out of a budget smaller than the lock's says so"):
    val file = dir("note").resolve("a.fixed")
    val _ = compileCounting(file, arithmetic)
    val (unit, _) = compileCounting(file, arithmetic, steps = 1)
    assertEquals(
      unit.diagnostics.map(d => (d.code, d.suggestion)),
      List(
        DiagCode.E080 ->
          Some("the range goal was not proved within the budget of 1 steps; props.lock recorded a budget of 100000")
      )
    )
    assertEquals(PropsLock.recordedBudget(SourceFile.fromPath(file.toString)), Some(100000L), "a unit with errors")
    val low = dir("low").resolve("a.fixed")
    val _ = compileCounting(low, arithmetic.replace("-> u8 =", "-> u8 with Overflow ="), steps = 1)
    val (same, _) = compileCounting(low, arithmetic, steps = 1)
    assertEquals(same.diagnostics.map(d => (d.code, d.suggestion)), List(DiagCode.E080 -> None), "the lock's is 1")

  test("the prelude's range goals keep the default budget, so a small one does not break the prelude"):
    val (unit, _) = compileCounting(dir("prelude").resolve("a.fixed"), "fn main() -> () = ()\n", steps = 1)
    assertEquals(unit.diagnostics, Nil)
    assert(unit.goals.exists { case (_, Result.Proved(_)) => true; case _ => false }, unit.goals)

  test("through the command line, a lambda's undeclared effect gets the hint, and the flag's budget is used"):
    val file = dir("main").resolve("a.fixed")
    val code = "use std.io.Console\nfn say(x: u64) -> u64 with Console =\n    Console.printLine(x.show())\n    x\n" +
      "fn total(n: u64) -> u64 =\n    upto(n).map((x) -> say(x + 1)).fold(0, (a, x) -> a.wrappingAdd(x))\n" +
      "fn upto(n: u64) -> List of u64 =\n    List.unfold(0, (i) -> if i >= n: List.Nil else: List.Cons(i, i + 1))\n" +
      "fn main() -> () = ()\n"
    def run(args: String*): (Int, String) =
      val out = java.io.ByteArrayOutputStream()
      (Console.withErr(out)(Console.withOut(out)(fixed.Main.run(args.toArray))), out.toString)
    val ir = file.resolveSibling("a.ll").toString
    val _ = Files.writeString(file, code.replace("fn total(n: u64) -> u64 =", "fn total(n: u64) -> u64 with Console ="))
    assertEquals(run("compile", file.toString, "-o", ir)._1, 0)
    val _ = Files.writeString(file, code)
    val (failed, text) = run("compile", "--prover-steps=1", file.toString, "-o", ir)
    assertEquals(failed, 8, text)
    val hint =
      "  hint: the range goal was not proved within the budget of 1 steps; props.lock recorded a budget of 100000"
    assertEquals(text.linesIterator.count(_ == hint), 2, text)
    val lines = text.linesIterator.toList
    assertEquals(lines.count(_.contains("error[E080]")), 3, text)
    val console = lines.indexWhere(_.contains("effect Console is not declared"))
    assert(console >= 0 && lines.lift(console + 1).forall(_ != hint), "no hint on an effect no goal removes")

  test("Rule P10.2: props of one name in two capabilities, and at two instantiations, have a line each, read back"):
    val file = dir("one-name").resolve("a.fixed")
    val code = "cap Pa:\n    prop p: forall (x: u8) -> x <= 255\ncap Pb:\n    prop p: forall (x: u8) suchThat x <= 9 -> x <= 254\n" +
      "data Box of A:\n    Box(a: A)\ndata Both:\n    Both(n: u8)\ncap Holder of A:\n    fn put(a: A) -> u8\n" +
      "Both satisfies Holder of Box of u8:\n    fn put(a: Box of u8) = 1\n    prop q: forall (x: u8) -> x <= 255\n" +
      "Both satisfies Holder of ((u8, u16)):\n    fn put(a: (u8, u16)) = 2\n    prop q: forall (x: u16) -> x <= 65535\n" +
      "fn main() -> () = ()\n"
    def run() =
      val _ = Files.writeString(file, code)
      PropsLock.record(Compiler.compile(CompilationUnit(SourceFile.fromPath(file.toString))))
    val first = run()
    assertEquals(first.diagnostics, Nil)
    assertEquals(
      section(file.resolveSibling("props.lock")).tail.map(_.split(" ").head),
      List("a.fixed:Both.Holder[((u8,u16))].q", "a.fixed:Both.Holder[Box[u8]].q", "a.fixed:Pa.p", "a.fixed:Pb.p")
    )
    assertEquals(recorded(run()), first.props.map(_.name -> true), "each line read back for its own prop")
