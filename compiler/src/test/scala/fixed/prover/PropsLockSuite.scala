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

  private def compile(file: Path, props: List[String], steps: Long = Prover.defaultBudget): CompilationUnit =
    val code = ("cap Checked:" :: props.map("    " + _)).mkString("", "\n", "\nfn main() -> () = ()\n")
    val _ = Files.writeString(file, code)
    val unit = Compiler.compile(CompilationUnit(SourceFile.fromPath(file.toString), proverSteps = steps))
    PropsLock.record(unit)

  private val fits = "prop fits: forall (x: u8) suchThat x <= 150 -> x + 100 <= 255"
  private val small = "prop small: forall (x: i8) suchThat x < 60 && x > -60 -> x * 2 < 120"
  private val ofSelf = "prop ofSelf: forall (s: Self) -> true"

  private def recorded(unit: CompilationUnit) = unit.props.map(v => v.name -> v.recorded)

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

  test("an assumed prop is recorded with its status and what the prover found, and is never taken from the lock"):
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
      List("a.fixed:Checked.easy proved", "a.fixed:Checked.few assumed", "a.fixed:Checked.none assumed")
    )
    assert(lines(1).endsWith(" counterexample"), lines)
    assert(lines(2).endsWith(" binder s of a type outside the fragment"), lines)
    val second = compile(file, props)
    assertEquals(recorded(second), List("Checked.few" -> false, "Checked.none" -> false, "Checked.easy" -> true))
    assertEquals(second.props.map(_.status), first.props.map(_.status))
    assertEquals(second.diagnostics.map(_.code), List(DiagCode.W109, DiagCode.W108), "W108 also from the lock")
    val failed = compile(file, List("prop many: forall (x: u8) -> x < 10"))
    val many = section(file.resolveSibling("props.lock")).tail.filter(_.startsWith("a.fixed:Checked.many "))
    assert(failed.hasErrors && many.size == 1 && many.head.split(" ")(1) == "failed", many)
    assert(!many.head.contains("counterexample"), many)

  test("a prop proved from premises is recorded with `rests on` and their names, and is proved again"):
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
      one.size == 1 && one.head.split(" ")(1) == "assumed" && one.head.endsWith(" rests on Checked.pos, Checked.refl"),
      one
    )
    val second = compile(file, props)
    val taken = Set("Checked.refl", "Checked.arith")
    assertEquals(
      recorded(second).filter(_._2).map(_._1).toSet,
      taken,
      "an open prop with a candidate premise is proved again"
    )
    assertEquals(second.props, first.props.map(v => v.copy(recorded = taken(v.name))))

    /** Even a `proved` line that rests on premises is proved again: the premises' statuses may have changed. */
    val lock = file.resolveSibling("props.lock")
    val edited = Files.readString(lock).linesIterator.map(l =>
      if l.startsWith("a.fixed:Checked.one ") then l.replace(" assumed ", " proved ") else l
    )
    val _ = Files.writeString(lock, edited.mkString("", "\n", "\n"))
    assertEquals(recorded(compile(file, props)).toMap.apply("Checked.one"), false)

  test("editing a prop's body invalidates its line; another budget invalidates every line"):
    val file = dir("edit").resolve("a.fixed")
    val _ = compile(file, List(fits, small))
    val edited = compile(file, List(fits.replace("150", "155"), small))
    assertEquals(recorded(edited), List("Checked.fits" -> false, "Checked.small" -> true))
    val budget = compile(file, List(fits.replace("150", "155"), small), steps = 5000)
    assertEquals(recorded(budget).map(_._2), List(false, false))
    assert(Files.readString(file.resolveSibling("props.lock")).contains(" 5000"))

  test("the lines of another file beside it are kept; a refuted prop is recorded as failed"):
    val d = dir("two")
    val _ = compile(d.resolve("a.fixed"), List(fits))
    val b = compile(d.resolve("b.fixed"), List("prop bounded: forall (x: u8) -> x + 1 <= 255", small))
    assertEquals(b.diagnostics.map(_.code), List(DiagCode.E102))
    val names = section(d.resolve("props.lock")).tail.map(_.takeWhile(_ != ' '))
    assertEquals(names, List("a.fixed:Checked.fits", "b.fixed:Checked.bounded", "b.fixed:Checked.small"))
    assert(Files.readString(d.resolve("props.lock")).contains("b.fixed:Checked.bounded failed "))
    val again = compile(d.resolve("b.fixed"), List("prop bounded: forall (x: u8) -> x + 1 <= 255", small))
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
    val calls = java.util.concurrent.atomic.AtomicInteger()
    val counting = (ob: Obligation, budget: Long) =>
      val _ = calls.incrementAndGet()
      Prover.prove(ob, budget)
    val source = SourceFile.fromPath(file.toString)
    val unit = PropsLock.record(Compiler.compile(CompilationUnit(source, proverSteps = steps, prover = counting)))
    (unit, calls.get)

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
