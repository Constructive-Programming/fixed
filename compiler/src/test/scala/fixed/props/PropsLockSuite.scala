package fixed.props

import java.nio.file.{Files, Path}
import java.util.concurrent.{Callable, CountDownLatch, Executors, TimeUnit}

import scala.jdk.CollectionConverters.*

import fixed.cli.Commands
import fixed.diagnostics.DiagCode
import fixed.driver.{CompilationUnit, Compiler}
import fixed.prover.{Obligation, PropStatus, PropsLock, PropsLockJson, Prover, Result}
import fixed.source.SourceFile

/** `props.lock` (`spec/properties.md` Rule P7.1.b): a versioned JSON Lines file written after a compile and read
  * before proving.
  */
class PropsLockSuite extends fixed.SlowTests:

  /** A fresh directory under the build's target, never the system's temporary directory. */
  private def dir(name: String): Path =
    val d = Path.of("compiler/target/props-lock-test", name)
    if Files.exists(d) then scala.util.Using.resource(Files.list(d))(_.forEach(f => Files.delete(f)))
    Files.createDirectories(d)

  private def compile(
      file: Path,
      props: List[String],
      prover: (Obligation, Long) => Result = Prover.prove,
      steps: Long = Prover.defaultBudget,
      noPropCache: Boolean = false
  ): CompilationUnit =
    val code = ("cap Checked:" :: props.map("    " + _)).mkString("", "\n", "\nfn main() -> () = ()\n")
    val _ = Files.writeString(file, code)
    val unit =
      Compiler.compile(CompilationUnit(
        SourceFile.fromPath(file.toString),
        proverSteps = steps,
        prover = prover,
        noPropCache = noPropCache
      ))
    Compiler.recorded(unit)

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

  /** The parsed JSON Lines objects of `lock`, each a field map. */
  private def lockValues(lock: Path): List[Map[String, PropsLockJson.Value]] =
    Files.readAllLines(lock).asScala.toList.map { line =>
      PropsLockJson.parse(line) match
        case Some(PropsLockJson.Value.Obj(fs)) => fs.toMap
        case other                             => fail(s"not a JSON object line: $line ($other)")
    }

  private def records(lock: Path, kind: String): List[Map[String, PropsLockJson.Value]] =
    lockValues(lock).filter(_.get("kind").contains(PropsLockJson.Value.Str(kind)))

  private def str(fields: Map[String, PropsLockJson.Value], name: String): Option[String] =
    fields.get(name).collect { case PropsLockJson.Value.Str(s) => s }

  private def num(fields: Map[String, PropsLockJson.Value], name: String): Option[Long] =
    fields.get(name).collect { case PropsLockJson.Value.Num(n) => n }

  /** `line` with the `check` its other fields call for, as the compiler or a forger writes it. */
  private def checked(line: String): String =
    PropsLockJson.parse(line) match
      case Some(PropsLockJson.Value.Obj(fs)) =>
        val body = fs.filterNot(_._1 == "check")
        val check = PropsLock.hash(PropsLockJson.render(PropsLockJson.Value.Obj(body)))
        PropsLockJson.render(PropsLockJson.Value.Obj(body :+ ("check" -> PropsLockJson.Value.Str(check))))
      case other => fail(s"not a JSON object line: $line ($other)")

  private def names(fields: Map[String, PropsLockJson.Value], name: String): List[String] =
    fields.get(name) match
      case Some(PropsLockJson.Value.Arr(xs)) => xs.collect { case PropsLockJson.Value.Str(s) => s }
      case _                                 => Nil

  private def validJsonLines(lock: Path): Boolean =
    Files.readAllLines(lock).asScala.forall(line => PropsLockJson.parse(line).isDefined)

  private def header(lock: Path): Map[String, PropsLockJson.Value] = lockValues(lock).head

  test("a second compile takes the results from the lock, not the prover; the file is sorted and stable"):
    val file = dir("second").resolve("a.fixed")
    val first = compile(file, List(small, fits, ofSelf))
    assertEquals(recorded(first).map(_._2), List(false, false, false))
    val lock = file.resolveSibling("props.lock")
    val text = Files.readString(lock)
    assert(text.startsWith("""{"kind":"header","format":"fixed-props-lock","version":2}"""), text)
    assert(validJsonLines(lock))
    val props = records(lock, "prop")
    assertEquals(
      props.map(p => (str(p, "file"), str(p, "name"), str(p, "status"), num(p, "steps"))),
      List(
        (Some("a.fixed"), Some("Checked.fits"), Some("proved"), Some(first.props(1).result.steps)),
        (Some("a.fixed"), Some("Checked.ofSelf"), Some("open"), Some(0L)),
        (Some("a.fixed"), Some("Checked.small"), Some("proved"), Some(first.props(0).result.steps))
      )
    )
    val open = props(1)
    assertEquals(
      (str(open, "key"), str(open, "prover"), num(open, "budget")),
      (Some("-"), Some(Prover.version), Some(100000L))
    )
    assertEquals(str(open, "reason"), Some("binder s of a type outside the fragment"))
    val second = compile(file, List(small, fits, ofSelf))
    assertEquals(recorded(second), List("Checked.small" -> true, "Checked.fits" -> true, "Checked.ofSelf" -> false))
    assertEquals(second.props.map(_.result), first.props.map(_.result))
    assertEquals(Files.readString(lock), text)

    /** A result planted in the lock under the right key is what the next compile reports: it was not proved again. */
    val planted = Files.readAllLines(lock).asScala.toList.map { line =>
      if line.contains(""""name":"Checked.small"""") then
        checked(
          line
            .replace(""""status":"proved"""", """"status":"open"""")
            .replaceAll(""""steps":[0-9]+""", """"steps":7""")
            .replace(""","budget":100000,""", ""","budget":100000,"reason":"planted",""")
        )
      else line
    }
    val _ = Files.writeString(lock, planted.mkString("", "\n", "\n"))
    assertEquals(compile(file, List(small, fits, ofSelf)).props(0).result, Result.Open("planted", 7))

  test("an assumed prop is recorded with its status and the reason, a refuted one as failed; neither is taken back"):
    val file = dir("assumed").resolve("a.fixed")
    val props = List(
      "assume prop few: forall (x: u8) -> x < 10",
      "assume prop none: forall (s: Self) -> true",
      "assume prop easy: forall (x: u8) -> x <= 255"
    )
    val first = compile(file, props)
    val lock = file.resolveSibling("props.lock")
    val lines = records(lock, "prop")
    assertEquals(
      lines.map(l => (str(l, "name"), str(l, "status"))),
      List(
        Some("Checked.easy") -> Some("proved"),
        Some("Checked.few") -> Some("failed"),
        Some("Checked.none") -> Some("assumed")
      )
    )
    assert(str(lines(2), "reason").exists(_.contains("binder s of a type outside the fragment")), lines(2))
    val failed = lines(1)
    assertEquals((str(failed, "prover"), num(failed, "budget")), (Some(Prover.version), Some(100000L)))
    assert(!failed.contains("reason") && !failed.contains("dependencies"), failed)
    val second = compile(file, props)
    assert(second.props.forall(!_.recorded), "a failed record reads no record of the file")
    assertEquals(second.props.map(_.status), first.props.map(_.status))
    assertEquals(second.diagnostics.map(_.code), List(DiagCode.E102, DiagCode.W108), "W108 also from the lock")
    val failedUnit = compile(file, List("prop many: forall (x: u8) -> x < 10"))
    val many = records(lock, "prop").filter(l => str(l, "name").contains("Checked.many"))
    assert(failedUnit.hasErrors && many.size == 1 && str(many.head, "status") == Some("failed"), many)
    assert(!many.head.contains("reason") && !many.head.contains("counterexample"), many)

  test("Rule P7.1.b: an `assume prop` refuted by enumeration is a failed record; its counterexample is in E102 only"):
    val file = dir("enumerated").resolve("a.fixed")
    val square = "assume prop square: forall (x: u8) -> x < 16 implies x * x != 49"
    val unit = compile(file, List(square))
    assertEquals(
      unit.diagnostics.map(d => (d.code, d.message)),
      List((DiagCode.E102, "prop failed: Checked.square; counterexample: x = 7"))
    )
    val lines = records(file.resolveSibling("props.lock"), "prop")
    assertEquals(lines.map(l => (str(l, "name"), str(l, "status"))), List(Some("Checked.square") -> Some("failed")))
    assertEquals((str(lines.head, "prover"), num(lines.head, "budget")), (Some(Prover.version), Some(100000L)))
    assertEquals(unit.props.map(_.status), List(PropStatus.Failed))
    assertEquals(unit.props.map(_.result), List(Result.Refuted(Map("x" -> BigInt(7)), 8)), "the eighth case enumerated")

  test("Rule P7.1.b: a counterexample of the falsifier fails every compile of the code it was found on, then is kept"):
    val file = dir("falsified").resolve("a.fixed")
    val lock = file.resolveSibling("props.lock")

    /** The `keep` of a type may be wrong at 7, which the prover cannot see: no body is in the file. */
    def run(body: String, prop: String = "assume prop same: forall (s: Self, n: u64) -> s.keep(n) == n")
        : CompilationUnit =
      val rest = "prop next: forall (s: Self, n: u64) -> s.keep(n) <= n"
      val keep = "fn keep(n: u64) -> u64"
      val _ = Files.writeString(
        file,
        s"fn other(n: u64) -> u64 =\n    $body\n\ncap Checked:\n    $keep\n    $prop\n    $rest\n"
      )
      Compiler.recorded(Compiler.compile(CompilationUnit(SourceFile.fromPath(file.toString))))
    def statuses(unit: CompilationUnit) = unit.props.map(_.status)
    val wrong = "if n == 7: 0\n    else: n"
    val trusted = run(wrong)
    assertEquals(statuses(trusted), List(PropStatus.Assumed, PropStatus.Assumed), trusted.diagnostics)

    /** What the falsifier will write. */
    val code = Props.codeOf(trusted)
    def example(inputs: String, code: String) =
      checked(s"""{"kind":"counterexample","file":"a.fixed","name":"Checked.same","inputs":$inputs,"code":"$code"}""")
    val found = example("""{"n":"7"}""", code)
    val _ = Files.writeString(lock, Files.readString(lock) + found + "\n")
    def kept = Files.readAllLines(lock).asScala.contains(found)

    /** Refused on each compile, a comment added or not, and no premise of `next`, whose own line said `assumed`. */
    for body <- List(wrong, wrong, s"$wrong // the same code") do
      val unit = run(body)
      assertEquals(
        unit.diagnostics.map(d => (d.code, d.message)),
        List((DiagCode.E102, "prop failed: Checked.same; counterexample: n = 7"))
      )
      assert(unit.diagnostics.head.suggestion.exists(_.contains("fixed falsify")), unit.diagnostics)
      assertEquals(statuses(unit), List(PropStatus.Failed, PropStatus.Open))
      assert(kept, Files.readString(lock))

    /** The code changed: nothing blocks, and the input stays for the falsifier to try first. */
    assertEquals(statuses(run("n")), List(PropStatus.Assumed, PropStatus.Assumed))
    assert(kept, Files.readString(lock))

    /** A record changed by hand blocks whatever its `code`, and no compile gives it a `check` that fits. */
    val good = Files.readString(lock)
    val changed = found.replace(code, "0" * code.length)
    val _ = Files.writeString(lock, good.replace(found, changed))
    for _ <- 1 to 2 do
      val unit = run("n")
      assertEquals(unit.diagnostics.map(_.code), List(DiagCode.E102))
      assert(unit.diagnostics.head.suggestion.exists(_.contains("restore it")), unit.diagnostics)
      assert(Files.readAllLines(lock).asScala.contains(changed), Files.readString(lock))

    /** Two branches each found one: after the merge both stay, and the one on this code blocks. */
    val here = example("""{"n":"3"}""", Props.codeOf(run("n")))
    val _ = Files.writeString(lock, good + here + "\n")
    assertEquals(run("n").diagnostics.map(_.message), List("prop failed: Checked.same; counterexample: n = 3"))
    assert(kept && Files.readAllLines(lock).asScala.contains(here), Files.readString(lock))
    val _ = Files.writeString(lock, good)

    /** The prop is gone, and its record with it. */
    val _ = run("n", "assume prop other: forall (s: Self, n: u64) -> s.keep(n) >= n")
    assert(!kept, Files.readString(lock))

  test("a unit with a failed prop records the range goals of its props, the same on every compile"):
    val file = dir("failedGoals").resolve("a.fixed")
    val props = List(fits, "prop bad: forall (x: u8) -> x < 10")
    val goals = () => records(file.resolveSibling("props.lock"), "goal")
    val first = compile(file, props)
    assertEquals(first.diagnostics.map(_.code), List(DiagCode.E102))
    val written = goals()
    val base = dir("failedGoalsBase").resolve("a.fixed")
    val _ = compile(base, List("prop bad: forall (x: u8) -> x < 10"))
    val baseline = records(base.resolveSibling("props.lock"), "goal")
    assertEquals(written.diff(baseline).size, 1, "the goal of `x + 100`, beside the prelude's")
    assertEquals(written.size, first.goals.size)
    val _ = compile(file, props)
    assertEquals(goals(), written)

  test("a unit with E103 reaches no verdict and writes no line; the prover's version is part of every prop record"):
    val file = dir("arith").resolve("a.fixed")
    val lock = file.resolveSibling("props.lock")
    val _ = compile(file, List(fits, small))
    val before = Files.readString(lock)
    assert(before.contains(s""""prover":"${Prover.version}""""), before)
    val broken = compile(file, List(fits, small, "prop grows: forall (x: u8) -> x + 1 > x"))
    assertEquals((broken.diagnostics.map(_.code), broken.props), (List(DiagCode.E103), Nil))
    assertEquals(Files.readString(lock), before, "the lock is not written")
    val old = before.replace(Prover.version, "princess-2025-06-25+5")
    val _ = Files.writeString(lock, old)
    assertEquals(recorded(compile(file, List(fits, small))), List("Checked.fits" -> false, "Checked.small" -> false))
    val rewritten = Files.readString(lock)
    assert(rewritten.contains(Prover.version) && !rewritten.contains("+5"), rewritten)

  test("an unchanged file with no failed prop is read back without the prover; `assume` changes every key"):
    val file = dir("premises").resolve("a.fixed")
    val lock = file.resolveSibling("props.lock")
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
    val one = records(lock, "prop").filter(p => str(p, "name").contains("Checked.one"))
    assert(
      one.size == 1 && str(one.head, "status") == Some("assumed") &&
        names(one.head, "dependencies") == List("Checked.pos") && !one.head.contains("reason"),
      one
    )
    val (second, calls) = counted(compile(file, props, _))
    assertEquals(calls, 0, "no prop is proved again")
    assertEquals(second.props, first.props.map(_.copy(recorded = true)))

    /** A `failed` record reads no record of its file: the file is proved again, in the rounds of a compile without it. */
    val withBad = props :+ "prop bad: forall (x: u8) -> x < 10"
    val _ = compile(file, withBad)
    val again = compile(file, withBad)
    val _ = Files.delete(lock)
    val lockless = compile(file, withBad)
    assert(again.props.forall(!_.recorded), again.props)
    assertEquals((again.props, again.diagnostics), (lockless.props, lockless.diagnostics))

    val plain = compile(file, props.map(_.replace("assume prop pos", "prop pos")))
    val (before, after) = (first.props.map(v => v.name -> v).toMap, plain.props.map(v => v.name -> v).toMap)
    assert(before.keySet.forall(n => after(n).key != before(n).key && !after(n).recorded), after)
    assertEquals((after("Checked.pos").status, after("Checked.one").status), (PropStatus.Open, PropStatus.Open))

    /** A lock that lacks one prop's record is not read at all: the results are those of a compile without it. */
    val _ = compile(file, props)
    val text = Files.readString(lock)
    val kept = text.linesIterator.filterNot(_.contains(""""name":"Checked.big"""")).mkString("\n")
    val _ = Files.writeString(lock, kept)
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

  test("a reason is read back as a compile without the lock reports it, and never as `dependencies`"):
    def back(why: String) =
      PropsLock
        .parse(
          PropsLock.Entry("C.p", PropStatus.Open, Result.Open(why, 3), "k", "v", 7, file = "a.fixed").line
        )
        .map(e => (e.result, e.used))
    assertEquals(back("rests on C.q"), Some((Result.Open("rests on C.q", 3), Nil)))
    assertEquals(back("\\ a"), Some((Result.Open("\\ a", 3), Nil)))
    assertEquals(back("a\n  b"), Some((Result.Open("a b", 3), Nil)))
    assertEquals(back("a, b \"c\" \\ d"), Some((Result.Open("a, b \"c\" \\ d", 3), Nil)))
    assertEquals(PropsLock.normalised(Result.Open("a\n  b", 3)), Result.Open("a b", 3))
    val withDependencies = PropsLock
      .parse(
        PropsLock
          .Entry("C.p", PropStatus.Assumed, Result.Proved(3), "k", "v", 7, List("C.a", "C.b"), "a.fixed")
          .line
      )
      .map(e => (e.status, e.result, e.used))
    assertEquals(withDependencies, Some((PropStatus.Assumed, Result.Proved(3), List("C.a", "C.b"))))

  test("editing a prop's body invalidates every record of its file, and so does another budget"):
    val file = dir("edit").resolve("a.fixed")
    val _ = compile(file, List(fits, small))
    val edited = compile(file, List(fits.replace("150", "155"), small))
    assertEquals(recorded(edited), List("Checked.fits" -> false, "Checked.small" -> false))
    val budget = compile(file, List(fits.replace("150", "155"), small), steps = 5000)
    assertEquals(recorded(budget).map(_._2), List(false, false))
    assert(Files.readString(file.resolveSibling("props.lock")).contains(""""budget":5000"""))

  test("the records of another file beside it are kept; a refuted prop is recorded as failed"):
    val d = dir("two")
    val _ = compile(d.resolve("a.fixed"), List(fits))
    val b = compile(d.resolve("b.fixed"), List("prop bounded: forall (x: u8) -> x < 255", small))
    assertEquals(b.diagnostics.map(_.code), List(DiagCode.E102))
    val props = records(d.resolve("props.lock"), "prop")
    assertEquals(
      props.map(p => s"${str(p, "file").get}:${str(p, "name").get}"),
      List("a.fixed:Checked.fits", "b.fixed:Checked.bounded", "b.fixed:Checked.small")
    )
    val bounded = props.find(p => str(p, "name").contains("Checked.bounded")).get
    assertEquals((str(bounded, "file"), str(bounded, "status")), (Some("b.fixed"), Some("failed")))
    val again = compile(d.resolve("b.fixed"), List("prop bounded: forall (x: u8) -> x < 255", small))
    assertEquals(again.diagnostics.map(_.code), List(DiagCode.E102), "proved again, so reported again")

  test("Rule P7.1.b: a lock without checks, version 1 or the older text, gives its budgets and no result"):
    val v1 = List(
      """{"kind":"header","format":"fixed-props-lock","version":1}""",
      """{"kind":"goal","file":"y.fixed","key":"k","status":"proved","steps":3,"prover":"v"}""",
      """{"kind":"budget","file":"a.fixed","budget":7000}""",
      """{"kind":"budget","file":"y.fixed","budget":5}"""
    )
    val text = List(
      "# a note by hand",
      "y.fixed:Q.q proved 3 k v 7",
      "goal y.fixed k proved 3 v",
      "budget a.fixed 7000",
      "budget y.fixed 5"
    )
    for (old, i) <- List(v1, text).zipWithIndex do
      val file = dir(s"old$i").resolve("a.fixed")
      val lock = file.resolveSibling("props.lock")
      val _ = Files.writeString(file, "")
      val _ = Files.writeString(lock, old.mkString("", "\n", "\n"))
      val budget = PropsLock.budget(SourceFile.fromPath(file.toString), None)
      assertEquals(budget, 7000L)
      val _ = compile(file, List(fits), steps = budget)
      assertEquals(num(header(lock), "version"), Some(2L))
      assertEquals(records(lock, "prop").map(str(_, "file")), List(Some("a.fixed")))
      assert(records(lock, "goal").forall(str(_, "file").contains("a.fixed")), Files.readString(lock))
      val budgets = records(lock, "budget").map(b => str(b, "file").get -> num(b, "budget").get).toMap
      assertEquals(budgets, Map("a.fixed" -> 7000L, "y.fixed" -> 5L))

  test("Rule P7.1.b: an edited record is not taken, and a compile of another file does not vouch for it"):
    val d = dir("edited")
    val (a, b, lock) = (d.resolve("a.fixed"), d.resolve("b.fixed"), d.resolve("props.lock"))
    val refuted = """"file":"a.fixed","name":"Checked.wrong","status":"failed""""
    val wrong = List("prop wrong: false")
    assertEquals(compile(a, wrong).diagnostics.map(_.code), List(DiagCode.E102))
    val _ = Files.writeString(lock, Files.readString(lock).replace(refuted, refuted.replace("failed", "proved")))
    val edited = Files.readAllLines(lock).asScala.filter(_.contains(""""file":"a.fixed""""))
    val _ = compile(b, List(fits))
    assertEquals(Files.readAllLines(lock).asScala.filter(_.contains(""""file":"a.fixed"""")), edited, "as it was")
    val again = compile(a, wrong)
    assertEquals(
      (recorded(again), again.diagnostics.map(_.code)),
      (List("Checked.wrong" -> false), List(DiagCode.E102))
    )

  test("Rule P7.1.b: a compile keeps the lines of other files as they are, and writes no lock that says it already"):
    val d = dir("others")
    val (a, b, lock) = (d.resolve("a.fixed"), d.resolve("b.fixed"), d.resolve("props.lock"))
    val _ = compile(a, List(fits))
    val _ = compile(b, List(fits))
    val twice =
      Files.readAllLines(lock).asScala.flatMap(l => if l.contains(""""file":"b.fixed"""") then List(l, l) else List(l))
    val _ = Files.writeString(lock, twice.mkString("", "\n", "\n"))
    def written = Files.readAttributes(lock, classOf[java.nio.file.attribute.BasicFileAttributes]).fileKey
    val before = written
    val _ = compile(a, List(fits))
    assertEquals((Files.readAllLines(lock).asScala, written), (twice, before))
    val _ = compile(a, List(small))
    val others = Files.readAllLines(lock).asScala.filter(_.contains(""""file":"b.fixed""""))
    assertEquals(others, twice.filter(_.contains(""""file":"b.fixed"""")))
    assert(compile(b, List(fits)).props.forall(!_.recorded), "neither copy of a record is taken")
    assert(compile(b, List(fits)).props.forall(_.recorded))

  test("Rule P7.1.b: an edit elsewhere in a file leaves its range goals, and one of a prop those that need none"):
    val file = dir("survive").resolve("a.fixed")
    val law = "prop within: forall (a: u64, b: u64, c: u64) -> a < b && b <= c implies a < c\n"
    val code = "fn f(x: u64, n: u64) -> u64 = if x < n: x + 1 else: 0\n" +
      "fn g(x: u8) -> u8 with Overflow = x + 1\nfn main() -> () = ()\n"
    val (first, calls) = compileCounting(file, law + code)
    assert(calls > 0 && first.goals.nonEmpty)
    val (moved, none) = compileCounting(file, "fn above(z: bool) -> bool = z\n" + law + code)
    assertEquals((none, moved.goals.map(_._1)), (0, first.goals.map(_._1)), "though their variables have other ids")
    val (edited, some) = compileCounting(file, law.replace("within", "inside") + code)
    assert(some < calls, s"$some of $calls")
    assert(edited.goals.map(_._1).toSet.intersect(first.goals.map(_._1).toSet).nonEmpty, edited.goals)

  test("Rule P7.6: `--no-prop-cache` finds a forged prop and a forged range goal, and rewrites both"):
    val file = dir("forged").resolve("a.fixed")
    val lock = file.resolveSibling("props.lock")
    val wrong = List("prop wrong: false")
    val _ = compile(file, wrong)
    val forged = Files.readAllLines(lock).asScala.map { l =>
      if l.contains(""""kind":"prop"""") then checked(l.replace(""""status":"failed"""", """"status":"proved""""))
      else l
    }
    val _ = Files.writeString(lock, forged.mkString("", "\n", "\n"))
    assertEquals(compile(file, wrong).diagnostics, Nil, "the hash has no key: a forged record is taken")
    val fresh = compile(file, wrong, noPropCache = true)
    assertEquals(
      (recorded(fresh), fresh.diagnostics.map(_.code)),
      (List("Checked.wrong" -> false), List(DiagCode.E102))
    )
    assertEquals(records(lock, "prop").map(str(_, "status")), List(Some("failed")))

    val add = "fn add(a: u8, b: u8) -> u8 with Overflow = a + b\nfn main() -> () = ()\n"
    val _ = compileCounting(file, add)
    val goals = Files.readAllLines(lock).asScala.map(l =>
      if l.contains(""""kind":"goal"""") then checked(l.replace(""""status":"refuted"""", """"status":"proved""""))
      else l
    )
    val _ = Files.writeString(lock, goals.mkString("", "\n", "\n"))
    val _ = Files.writeString(file, add.replace(" with Overflow", ""))
    def unit(noPropCache: Boolean) =
      Compiler.compile(CompilationUnit(SourceFile.fromPath(file.toString), noPropCache = noPropCache))
    assertEquals(unit(noPropCache = false).diagnostics, Nil, "forged")
    assertEquals(unit(noPropCache = true).diagnostics.map(_.code), List(DiagCode.E080))

  /** What CI asks of the locks under version control: no recorded goal contradicts a proof made without the lock. A
    * record of an obligation the compiler no longer meets is stale, not wrong.
    */
  /** The benchmarks' locks, but that of `arrays`, whose 1,400 goals take long to prove again. */
  private val categories =
    scala.util.Using.resource(Files.list(Path.of("bench", "programs")))(_.toArray.toList).map(_.toString)
      .filter(d => !d.endsWith("arrays") && Files.isDirectory(Path.of(d))).sorted

  ("examples" :: categories).foreach { where =>
    test(s"Rule P7.1.b: the range goals recorded in $where/props.lock are what the prover finds"):
      val committed = records(Path.of(where, "props.lock"), "goal").groupBy(str(_, "file").get)
      assert(committed.nonEmpty)
      val met = committed.toList.map { (name, goals) =>
        val unit = Compiler.compile(
          CompilationUnit(SourceFile.fromPath(Path.of(where, name).toString), noPropCache = true)
        )
        val fresh = unit.goals.map { (key, result) =>
          key ->
            (result match
              case _: Result.Proved  => "proved"
              case _: Result.Refuted => "refuted"
              case _: Result.Open    => "open")
        }.toMap
        val shared = goals.filter(g => fresh.contains(str(g, "key").get))
        shared.foreach(g => assertEquals(str(g, "status"), fresh.get(str(g, "key").get), s"$name: $g"))
        shared.size
      }
      assert(met.sum > 0, "no recorded goal is met any more: compile the files again")
  }

  /** `code` compiled from `file` with `steps`, recorded; and the number of times it called the prover. */
  private def compileCounting(file: Path, code: String, steps: Long = Prover.defaultBudget): (CompilationUnit, Int) =
    val _ = Files.writeString(file, code)
    val source = SourceFile.fromPath(file.toString)
    counted(p => Compiler.recorded(Compiler.compile(CompilationUnit(source, proverSteps = steps, prover = p))))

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
    val lock = file.resolveSibling("props.lock")
    assert(
      records(lock, "goal").exists(g => str(g, "status") == Some("open") && num(g, "steps") == Some(0L)),
      "recorded as out of budget"
    )
    val (full, _) = compileCounting(file, code)
    assertEquals(full.diagnostics.map(_.code), List(DiagCode.W081), "proved again: Overflow is declared and unused")

  test("Rule E3.6.e: range goals are recorded as goal records; the next compile calls the prover for none"):
    val file = dir("goals").resolve("a.fixed")
    val lock = file.resolveSibling("props.lock")
    val (first, calls) = compileCounting(file, arithmetic)
    assert(calls > 0)
    val text = Files.readString(lock)
    val goals = records(lock, "goal")
    assertEquals(goals.size, first.goals.size)
    assert(goals.forall(_.get("file").contains(PropsLockJson.Value.Str("a.fixed"))), text)
    assert(goals.exists(g => str(g, "status") == Some("proved")), text)
    assert(goals.exists(g => str(g, "status") == Some("refuted")), text)
    assert(goals.exists(g => str(g, "reason") == Some(Prover.unchecked)), text)
    assertEquals(
      records(lock, "budget").map(b => (str(b, "file"), num(b, "budget"))),
      List((Some("a.fixed"), Some(100000L)))
    )
    (1 to 2).foreach { _ =>
      val (again, none) = compileCounting(file, arithmetic)
      assertEquals(none, 0, "every goal taken from the lock")
      assertEquals(rows(again), rows(first), "the same rows on every run")
      assertEquals(again.diagnostics, first.diagnostics)
      assertEquals(Files.readString(lock), text)
    }

  test(
    "Rule P7.1.a: the budget is the flag's, else the lock's, else the default; a goal out of budget is proved again"
  ):
    val file = dir("budget").resolve("a.fixed")
    val declared = arithmetic.replace("-> u8 =", "-> u8 with Overflow =")
    val source = SourceFile.fromPath(Files.writeString(file, declared).toString)
    assertEquals(PropsLock.budget(source, None), Prover.defaultBudget, "no lock")
    val (_, all) = compileCounting(file, declared, steps = 2)
    assertEquals(PropsLock.budget(source, None), 2L, "the lock's")
    assertEquals(PropsLock.budget(source, Some(7)), 7L, "the flag's")
    val lock = file.resolveSibling("props.lock")
    val goals = records(lock, "goal")
    val exhausted = goals.count(g => str(g, "status") == Some("open") && str(g, "reason") == Some("budget exhausted"))
    assert(exhausted > 0)
    assert(exhausted < goals.size, "some goals are taken")
    val again = compileCounting(file, declared, steps = 2)._2
    assert(exhausted <= again && again < all, s"$again of $all: a failed goal is never reused, the others are")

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
    assertEquals(
      PropsLock.recordedBudget(CompilationUnit(SourceFile.fromPath(file.toString)).recorded),
      Some(100000L),
      "a unit with errors"
    )
    val low = dir("low").resolve("a.fixed")
    val _ = compileCounting(low, arithmetic.replace("-> u8 =", "-> u8 with Overflow ="), steps = 1)
    val (same, _) = compileCounting(low, arithmetic, steps = 1)
    assertEquals(same.diagnostics.map(d => (d.code, d.suggestion)), List(DiagCode.E080 -> None), "the lock's is 1")

  test("the prelude's range goals keep the default budget, so a small one does not break the prelude"):
    val (unit, _) = compileCounting(dir("prelude").resolve("a.fixed"), "fn main() -> () = ()\n", steps = 1)
    assertEquals(unit.diagnostics, Nil)
    assertEquals(unit.goals, Nil, "none of them is the package's")

  test("through the command line, a lambda's undeclared effect gets the hint, and the flag's budget is used"):
    val file = dir("main").resolve("a.fixed")
    val code = "use std.io.Console\nfn say(x: u64) -> u64 with Console =\n    Console.printLine(x.show())\n    x\n" +
      "fn total(n: u64) -> u64 =\n    FoldingSequence.indices(n).map((x) -> say(x + 1)).fold(0, (a, x) -> a.wrappingAdd(x))\n" +
      "fn main() -> () = ()\n"
    def run(args: String*): (Int, String) =
      val out = java.io.ByteArrayOutputStream()
      (Console.withErr(out)(Console.withOut(out)(Commands.run(args.toArray))), out.toString)
    val ir = file.resolveSibling("a.ll").toString
    val _ = Files.writeString(file, code.replace("fn total(n: u64) -> u64 =", "fn total(n: u64) -> u64 with Console ="))
    assertEquals(run("compile", file.toString, "-o", ir)._1, 0)
    val _ = Files.writeString(file, code)
    val (failed, text) = run("compile", "--prover-steps=1", file.toString, "-o", ir)
    assertEquals(failed, 8, text)
    val hint =
      "  hint: the range goal was not proved within the budget of 1 steps; props.lock recorded a budget of 100000"
    assertEquals(text.linesIterator.count(_ == hint), 1, text)
    val lines = text.linesIterator.toList
    assertEquals(lines.count(_.contains("error[E080]")), 2, text)
    val console = lines.indexWhere(_.contains("effect Console is not declared"))
    assert(console >= 0 && lines.lift(console + 1).forall(_ != hint), "no hint on an effect no goal removes")

  test("Rule P10.2: props of one name in two capabilities, and at two instantiations, have a record each, read back"):
    val file = dir("one-name").resolve("a.fixed")
    val code = "cap Pa:\n    prop p: forall (x: u8) -> x <= 255\ncap Pb:\n    prop p: forall (x: u8) suchThat x <= 9 -> x <= 254\n" +
      "data Box of A:\n    Box(a: A)\ndata Both:\n    Both(n: u8)\ncap Holder of A:\n    fn put(a: A) -> u8\n" +
      "Both satisfies Holder of Box of u8:\n    fn put(a: Box of u8) = 1\n    prop q: forall (x: u8) -> x <= 255\n" +
      "Both satisfies Holder of ((u8, u16)):\n    fn put(a: (u8, u16)) = 2\n    prop q: forall (x: u16) -> x <= 65535\n" +
      "fn main() -> () = ()\n"
    def run() =
      val _ = Files.writeString(file, code)
      Compiler.recorded(Compiler.compile(CompilationUnit(SourceFile.fromPath(file.toString))))
    val first = run()
    assertEquals(first.diagnostics, Nil)
    assertEquals(
      records(file.resolveSibling("props.lock"), "prop").map(p => str(p, "name")),
      List(
        Some("Both.Holder[((u8,u16))].q"),
        Some("Both.Holder[Box[u8]].q"),
        Some("Pa.p"),
        Some("Pb.p")
      )
    )
    assertEquals(recorded(run()), first.props.map(_.name -> true), "each record read back for its own prop")

  test("Rule P7.1.a: a filename with a space and a plain filename keep both budgets and their records"):
    val d = dir("budget-names")
    val spaced = d.resolve("space name.fixed")
    val plain = d.resolve("plain.fixed")
    val code = "cap Checked:\n    prop fits: forall (x: u8) suchThat x <= 150 -> x + 100 <= 255\nfn main() -> () = ()\n"
    val _ = Files.writeString(spaced, code)
    val _ = Files.writeString(plain, code)
    val lock = d.resolve("props.lock")
    def run(file: Path, steps: Option[Long]): (CompilationUnit, Int) =
      val source = SourceFile.fromPath(file.toString)
      val budget = steps.getOrElse(PropsLock.budget(source, None))
      counted(p => Compiler.recorded(Compiler.compile(CompilationUnit(source, proverSteps = budget, prover = p))))
    val _ = run(spaced, Some(999))
    val _ = run(plain, Some(999))
    assertEquals(PropsLock.budget(SourceFile.fromPath(spaced.toString), None), 999L)
    assertEquals(PropsLock.budget(SourceFile.fromPath(plain.toString), None), 999L)
    val (spacedAgain, spacedCalls) = run(spaced, None)
    val (plainAgain, plainCalls) = run(plain, None)
    assertEquals((spacedCalls, plainCalls), (0, 0))
    assert(spacedAgain.props.forall(_.recorded) && plainAgain.props.forall(_.recorded))
    assertEquals(
      records(lock, "budget").map(b => str(b, "file").get -> num(b, "budget").get).toMap,
      Map("space name.fixed" -> 999L, "plain.fixed" -> 999L)
    )
    assertEquals(
      records(lock, "prop").map(p => (str(p, "file"), str(p, "name"), str(p, "status"))),
      List(
        (Some("plain.fixed"), Some("Checked.fits"), Some("proved")),
        (Some("space name.fixed"), Some("Checked.fits"), Some("proved"))
      )
    )

  test("unusual filenames and delimiters round-trip losslessly; matching is by exact file, not a prefix"):
    val d = dir("unusual")
    val name = "odd \"quote\" \\ colon: comma, [x]\t\n space.fixed"
    val file = d.resolve(name)
    val code = "cap Checked:\n    prop fits: forall (x: u8) suchThat x <= 150 -> x + 100 <= 255\nfn main() -> () = ()\n"
    val _ = Files.writeString(file, code)
    val source = SourceFile.fromPath(file.toString)
    val (first, _) = counted(p => Compiler.recorded(Compiler.compile(CompilationUnit(source, prover = p))))
    val lock = d.resolve("props.lock")
    val text = Files.readString(lock)
    assert(validJsonLines(lock))
    val props = records(lock, "prop")
    assertEquals(str(props.head, "file"), Some(name))
    assertEquals(str(props.head, "name"), Some("Checked.fits"))
    assert(text.contains("\\\"quote\\\""), text)
    assert(text.contains("\\\\ colon"), text)
    assert(text.contains("\\t\\n"), text)
    val (second, calls) = counted(p => Compiler.recorded(Compiler.compile(CompilationUnit(source, prover = p))))
    assertEquals(calls, 0)
    assert(first.props.forall(_.recorded == false) && second.props.forall(_.recorded))
    assertEquals(Files.readString(lock), text)

    val other = d.resolve("plain.fixed")
    val _ = Files.writeString(other, code.replace("cap Checked:", "cap Other:"))
    val otherSource = SourceFile.fromPath(other.toString)
    val _ = counted(p => Compiler.recorded(Compiler.compile(CompilationUnit(otherSource, prover = p))))
    assertEquals(
      records(lock, "prop").map(p => s"${str(p, "file").get}:${str(p, "name").get}"),
      List(s"$name:Checked.fits", "plain.fixed:Other.fits")
    )
    val (otherAgain, otherCalls) = counted(p =>
      Compiler.recorded(Compiler.compile(CompilationUnit(otherSource, prover = p)))
    )
    assertEquals(otherCalls, 0)
    assert(otherAgain.props.forall(_.recorded))

  test("Rule E3.6.e: a unit typed again in another form asks the prover for no goal twice, and tells of them the same"):
    val between = "fn between(min: N is Ord, max: N) -> cap of N =\n    prop inRange: min <= Self && Self <= max\n" +
      "fn small(n: u64 is between(0, 1000)) -> u64 = n * 3\n"
    val falling = "data Range:\n    Range(lo: u64, hi: u64)\n    prop falls: self.lo >= self.hi\n"

    /** A `para` whose rest is counted only where it is needed: its form is known once the types are. */
    val again = "fn count(xs: List of u64) -> u64 with Overflow =\n" +
      "    xs.para((h, rest, acc) -> acc() + rest.fold(0, (c, y) -> if y < h: c + 1 else: c), () -> 0)\n"
    val wrong = "fn far(m: u64, k: u64) -> u64 = if k < m: small(m) else: small(k % 9)\n" +
      "fn turned(a: u64, b: u64) -> Range = if a < b: Range.Range(a, b) else: Range.Range(a, b)\nfn main() -> () = ()\n"
    def compiled(code: String): (List[(String, String)], List[Obligation]) =
      val asked = java.util.concurrent.ConcurrentLinkedQueue[Obligation]()
      val unit = Compiler.compile(CompilationUnit(
        SourceFile.fromString("<unit>", code),
        prover = (ob, steps) =>
          val _ = asked.add(ob)
          Prover.prove(ob, steps)
      ))
      (
        unit.diagnostics.filter(_.isError).map(d => d.code.toString -> s"${d.message} ${d.suggestion}"),
        asked.asScala.toList
      )
    val (once, _) = compiled(between + falling + wrong)
    val (twice, asked) = compiled(between + falling + wrong + again)
    assertEquals(twice, once)
    assertEquals(once.map(_._1), List("E107", "E111"))
    assert(once.forall(_._2.contains("counterexample")), once.toString)
    assertEquals(asked.diff(asked.distinct), Nil)

  test("malformed records are never reused and the next write repairs the file"):
    val d = dir("malformed")
    val file = d.resolve("a.fixed")
    val lock = d.resolve("props.lock")
    val props = List(fits, small)
    val _ = compile(file, props)
    val good = Files.readString(lock)
    val lines = Files.readAllLines(lock).asScala.toList

    val truncated = lines.map(l => if l.contains(""""name":"Checked.fits"""") then l.dropRight(4) else l)
    val _ = Files.writeString(lock, truncated.mkString("", "\n", "\n"))
    val (reproved, calls) = counted(p => compile(file, props, p))
    assert(calls > 0 && reproved.props.exists(!_.recorded))
    assert(validJsonLines(lock))

    val badStatus = Files.readString(lock).linesIterator.map(l =>
      if l.contains(""""name":"Checked.fits"""") then l.replace(""""status":"proved"""", """"status":"tested"""") else l
    ).mkString("\n")
    val _ = Files.writeString(lock, badStatus)
    val (badUnit, badCalls) = counted(p => compile(file, props, p))
    assert(badCalls > 0 && badUnit.props.exists(!_.recorded))
    assert(validJsonLines(lock))

    val current = Files.readString(lock).linesIterator.toList
    val propLine = current.find(_.contains(""""name":"Checked.fits"""")).get
    val duplicated = propLine :: current
    val _ = Files.writeString(lock, duplicated.mkString("", "\n", "\n"))
    val (duplicatedUnit, duplicateCalls) = counted(p => compile(file, props, p))
    assert(duplicateCalls > 0 && duplicatedUnit.props.forall(!_.recorded))
    assert(validJsonLines(lock))

    val future = good.replace(""""version":2""", """"version":3""")
    val _ = Files.writeString(lock, future)
    val (futureUnit, futureCalls) = counted(p => compile(file, props, p))
    assert(futureCalls > 0 && futureUnit.props.exists(!_.recorded))
    assertEquals(Files.readString(lock), future, "a newer format is not overwritten")

    val legacyBad = List(
      "# props.lock: name status steps key prover budget [reason]",
      "space name.fixed:Checked.fits proved 2 k v 999",
      "a.fixed:Checked.fits tested 2 k v 100000",
      "a.fixed:Checked.fits proved 2 k v 100000",
      "a.fixed:Checked.fits open 2 k v 100000 stale"
    )
    val _ = Files.writeString(lock, legacyBad.mkString("", "\n", "\n"))
    val (legacyUnit, legacyCalls) = counted(p => compile(file, props, p))
    assert(legacyCalls > 0 && legacyUnit.props.exists(!_.recorded))
    assert(validJsonLines(lock))

  test("writes are deterministic and leave no temporary files"):
    val d = dir("deterministic")
    val a = d.resolve("a.fixed")
    val b = d.resolve("b.fixed")
    val _ = compile(a, List(fits))
    val _ = compile(b, List(small))
    val lock = d.resolve("props.lock")
    val first = Files.readString(lock)
    val entries = scala.util.Using.resource(Files.list(d))(_.map(_.getFileName.toString).toList.asScala.toList)
    assert(!entries.exists(_.endsWith(".tmp")), entries)
    assert(entries.contains("props.lock.lock"), "the stable sibling lock file")
    val _ = Files.delete(lock)
    val _ = compile(b, List(small))
    val _ = compile(a, List(fits))
    assertEquals(Files.readString(lock), first)

  test("concurrent records in one JVM do not lose updates"):
    val d = dir("concurrent")
    val n = 8
    val files = (0 until n).map(i => d.resolve(s"f$i.fixed")).toList
    val units = files.zipWithIndex.map { (file, i) =>
      val code = s"cap Checked:\n    prop p$i: forall (x: u8) -> x <= 255\nfn main() -> () = ()\n"
      val _ = Files.writeString(file, code)
      Compiler.compile(CompilationUnit(SourceFile.fromPath(file.toString)))
    }
    val pool = Executors.newFixedThreadPool(n)
    try
      val start = CountDownLatch(1)
      val tasks = units.map { unit =>
        pool.submit(new Callable[Unit]:
          def call(): Unit =
            start.await()
            val _ = Compiler.recorded(unit))
      }
      start.countDown()
      tasks.foreach { t =>
        val _ = t.get(60, TimeUnit.SECONDS)
      }
    finally
      pool.shutdown()
      val _ = pool.awaitTermination(60, TimeUnit.SECONDS)
    val lock = d.resolve("props.lock")
    assert(validJsonLines(lock))
    assertEquals(
      records(lock, "prop").map(p => str(p, "file").get).sorted,
      files.map(_.getFileName.toString).sorted
    )
    assertEquals(
      records(lock, "budget").map(b => str(b, "file").get).sorted,
      files.map(_.getFileName.toString).sorted
    )

  test("concurrent compilers in separate processes do not lose updates"):
    val d = dir("concurrent-proc")
    val names = List("a.fixed", "b.fixed")
    names.foreach { name =>
      val code = "cap Checked:\n    prop p: forall (x: u8) -> x <= 255\nfn main() -> () = ()\n"
      val _ = Files.writeString(d.resolve(name), code)
    }
    val jvm = Path.of(sys.props("java.home"), "bin", "java").toString
    val cp = sys.props("java.class.path")
    def process(name: String) =
      ProcessBuilder(
        jvm,
        "-cp",
        cp,
        "fixed.Main",
        "compile",
        d.resolve(name).toString,
        "-o",
        d.resolve(s"$name.ll").toString
      ).redirectErrorStream(true).start()
    val processes = names.map(process)
    processes.foreach { p =>
      assert(p.waitFor(120, TimeUnit.SECONDS))
      val output = String(p.getInputStream.readAllBytes())
      assertEquals(p.exitValue(), 0, output)
    }
    val lock = d.resolve("props.lock")
    assert(validJsonLines(lock))
    assertEquals(
      records(lock, "prop").map(p => (str(p, "file"), str(p, "name"), str(p, "status"))),
      List(
        (Some("a.fixed"), Some("Checked.p"), Some("proved")),
        (Some("b.fixed"), Some("Checked.p"), Some("proved"))
      )
    )
