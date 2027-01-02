package fixed.backend

import java.nio.file.{Files, Path}

import fixed.cli.Commands
import fixed.driver.CompilationUnit

/** Clones of the type axis chosen by score within one budget per function, shared with the
  * ownership axis (`spec/compilation_model.md` Rules CM5.3 to CM5.6, CM5.8), read from the Core of
  * the default mode, which also holds every baseline version, and from its report.
  */
class SpecialiseSuite extends fixed.SlowTests:

  /** A program under test, compiled. */
  final private case class Program(source: String):
    lazy val unit: CompilationUnit = Native.compiled("<unit>.fixed", source)

    /** The program analysed at clone budget `budget`. */
    def at(budget: Int): Analysed =
      Backend.analyse(unit, budget).fold(ds => fail(s"lowering failed: ${ds.map(_.message)}"), identity)

    /** The program analysed at the reference budget. */
    lazy val analysed: Analysed = at(Versions.budget)

  /** Function `name`, as built in the analysed program `in`. */
  final private case class Built(in: Analysed, name: String):
    def fn: Fn = in.fns.find(_.name == name).getOrElse(fail(s"no $name in ${in.fns.map(_.name)}"))

    /** The number of its `let`s: for a baseline version, the function's size (Rule CM5.3). */
    def size: Int = Core.lets(fn.body).size

    /** Every call it makes of `callee`, a function of the same program, with its arguments. */
    def calls(callee: Built): List[List[Atom]] =
      assert(callee.in eq in, s"${callee.name} is not of the program $name is in")
      Core.lets(fn.body).collect { case (_, Rhs.Call(c, as, false)) if c == callee.name => as }

    /** The code of the closures it builds. */
    def closures: List[Built] = Core.lets(fn.body).collect { case (_, Rhs.Closure(c, _, _)) => Built(in, c) }

    /** Its type-axis candidates: each key with the reason it was not built, empty if it was. */
    def outcome: List[(String, String)] =
      in.candidates.getOrElse(name, Nil).filterNot(_.key.contains(":")).map(c => c.key -> c.reason)

  private val header = "use std.io.Console\n\nfn pick(xs: List of A, d: A) -> A = xs.fold(d, (acc, x) -> x)\n\n"

  /** `pick` at `String` from `main`, and at `i64`, whose key text sorts after, inside a fold step. */
  private val hot = Program(
    header + "fn main() -> () with Console =\n" +
      "    Console.printLine(pick([\"a\".concat(\"b\")], \"c\"))\n" +
      "    Console.printLine([1, 2].fold(0, (s, i) -> pick([i], s)).show())\n"
  )

  /** The size of a baseline function before [[Steps]] rewrites local known closures; this is
    * the size the type-axis specialiser charges (Rule CM5.3).
    */
  private def baseSize(src: Program, name: String): Int =
    val fns = Specialise(src.unit, Versions.budget).fold(ds => fail(s"lowering failed: ${ds.map(_.message)}"), _.fns)
    val f = fns.find(_.name == name).getOrElse(fail(s"no baseline $name"))
    Core.lets(f.body).size

  /** The reference-budget size of `pick` in `hot`. */
  private lazy val pickSize = baseSize(hot, "pick")

  test("with room for one clone, the request inside a fold step is the clone and the other calls the baseline"):
    val a = hot.at(pickSize)
    val (main, pick) = (Built(a, "main"), Built(a, "pick"))
    assertEquals(pick.outcome, List("String" -> "budget exhausted", "i64" -> ""))
    assertEquals(a.candidates("pick").map(c => c.key -> c.weight).toMap, Map("String" -> 1L, "i64" -> 8L))
    assertEquals(a.fns.map(_.name).filter(_.startsWith("pick")).sorted, List("pick", "pick[i64]"))
    val step = a.fns.find(f =>
      f.name.startsWith("lambda.") && Core.lets(f.body).exists {
        case (_, Rhs.Call("pick[i64]", _, false)) => true
        case _                                    => false
      }
    )
    assert(step.isDefined, s"no step code of main calls the clone (${main.closures.map(_.name)})")
    assertEquals(main.calls(pick).map(_.head), List(Atom.StaticWitness("ref")()), "the baseline, with a witness")

  test("a function larger than B has no clone, reported as larger than B"):
    val a = hot.at(pickSize - 1)
    assertEquals(Built(a, "pick").outcome.map(_._2).distinct, List("larger than B"))
    assertEquals(a.fns.map(_.name).filter(_.startsWith("pick")), List("pick"))

  test("equal scores are built in key order"):
    val src = Program(
      header + "fn main() -> () with Console =\n" +
        "    Console.printLine(pick([1, 2], 0).show())\n    Console.printLine(pick([\"a\"], \"b\"))\n"
    )
    val a = src.at(baseSize(src, "pick"))
    assertEquals(Built(a, "pick").outcome, List("String" -> "", "i64" -> "budget exhausted"))

  test("a function whose baseline version has nothing for a key to resolve is not cloned"):
    val a = Program(
      "use std.io.Console\n\nfn same(x: A) -> A = x\n\n" +
        "fn main() -> () with Console =\n    Console.printLine(same(\"a\"))\n"
    ).analysed
    assertEquals(Built(a, "same").outcome, List("String" -> "removed = 0"))
    assertEquals(a.fns.map(_.name).filter(_.startsWith("same")), List("same"))

  /** `outer` calls `inner`, which is larger, at its own type parameter. */
  private val nested = Program(
    "use std.io.Console\n\n" +
      "fn inner(xs: List of A, d: A) -> A = xs.fold(xs.fold(d, (a, x) -> x), (a, x) -> a)\n\n" +
      "fn outer(xs: List of A, d: A) -> A = inner(xs, d)\n\n" +
      "fn main() -> () with Console =\n    Console.printLine(outer([1, 2], 3).show())\n"
  )

  test("a clone that calls itself with its own `E` calls the clone, not the baseline version"):
    val a = Program(
      "use std.io.Console\n\ndata P:\n    P(a: u64, b: u64)\n\n" +
        "rec fn many(n: u64, seed: S, f: S -> S with E) -> S with E = if n == 0: seed else: many(n - 1, f(seed), f)\n\n" +
        "fn main() -> () with Console + Overflow =\n" +
        "    Console.printLine(many(5, P.P(1, 2), (p) -> P.P(p.a + p.b, p.b)).a.show())\n"
    ).analysed
    val clones = a.fns.filter(_.name.startsWith("many[P]"))
    val called = clones.flatMap(f => Core.lets(f.body)).collect { case (_, Rhs.Call(g, _, false)) => g }
      .filter(_.startsWith("many"))
    assert(called.nonEmpty && called.forall(_.startsWith("many[P]")), s"${clones.map(_.name)} call $called")

  test("a clone calls a clone of its callee if one was built, else the callee's baseline version"):
    val roomy = nested.analysed
    assert(Built(roomy, "inner").size > Built(roomy, "outer").size)
    assertEquals(
      Built(roomy, "outer[i64]").calls(Built(roomy, "inner[i64]")).size,
      1,
      "requested from the clone, built in the next round"
    )
    assertEquals(Built(roomy, "outer").calls(Built(roomy, "inner")).size, 1, "the baseline passes its witness on")
    val tight = nested.at(Built(roomy, "outer").size)
    assertEquals(Built(tight, "inner").outcome, List("i64" -> "larger than B"))
    assertEquals(
      Built(tight, "outer[i64]").calls(Built(tight, "inner")).map(_.head),
      List(Atom.StaticWitness("imm8")())
    )

  test("a fip body forces the clones it requests, whatever the budget, uncharged"):
    val a = Program(
      Native.listData +
        "fn left(x: A, y: A) -> A = x\n\nfip fn outer(xs: L) -> L = left(xs, L.E)\n\n" +
        "fn main() -> () with Console =\n    Console.printLine(match outer(L.C(1, L.E)):\n" +
        "        L.C(h, _) => h.show()\n        L.E => \"\")\n"
    ).at(0)
    assertEquals(FipCheck(a), Nil)
    assertEquals(Built(a, "outer").calls(Built(a, "left[L]")).size, 1)
    assertEquals(a.candidates("left").filter(_.key == "L").map(c => (c.reason, c.charged)), List(("", false)))

  test("the report has a score for a function with no let, whose only site is a witness drop"):
    val src = Program(
      "use std.io.Console\n\nfn left(x: A, y: A) -> A = x\n\n" +
        "fn main() -> () with Console =\n    Console.printLine(left(\"a\", \"b\"))\n"
    )
    val report = MemoryReport.json(src.unit, src.analysed)
    assert(report.contains("\"key\":\"String\",\"removed\":1,\"weight\":1,\"score\":1"), report)

  test("polymorphic recursion below a fip fn forces one clone, not one per depth; the check reports the rest"):
    val a = Program(
      Native.listData + "data W of A:\n    W(a: A)\n\n" +
        "rec fn grow(x: A, n: L) -> L =\n    match n:\n        L.E => n\n        L.C(_, t) => grow(W.W(x), t)\n\n" +
        "fip fn outer(xs: L) -> L = grow(xs, xs)\n\n" +
        "fn main() -> () with Console =\n    Console.printLine(match outer(L.E):\n" +
        "        L.C(h, _) => h.show()\n        L.E => \"e\")\n"
    ).at(0)
    assertEquals(a.fns.map(_.name).filter(_.startsWith("grow[")), List("grow[L]"))
    assert(FipCheck(a).exists(_.message.contains("`grow`")), FipCheck(a))

  test("in a program with a resource, a known Cleanup closure gets only optional copies, and each slot its argument"):
    val src = Program(
      "use std.io.Console\n\ndata Handle:\n    Handle(n: u64)\n\n" +
        "Handle satisfies Resource of Console:\n    fn release = Console.printLine(self.n.show())\n\n" +
        "fn both(consume a: A, consume b: B) -> () = ()\n\n" +
        "fn main() -> () with Console =\n    both(Handle.Handle(1), Handle.Handle(2))\n    both(true, false)\n"
    )
    val noCopies = Backend.analyse(src.unit, 0, steps = None).fold(ds => fail(ds.map(_.message).mkString), identity)
    assertEquals(noCopies.fns.map(_.name).filter(_.startsWith("both")), List("both"))
    val both = Built(noCopies, "both")
    val calls = Built(noCopies, "main").calls(both)
    assertEquals(calls.size, 2)
    calls.foreach(as => assertEquals(as.size, both.fn.params.size, "one evidence argument per Cleanup slot"))

  /** For each program and budget: the clones of the type axis the report lists as built are those
    * in the Core, each called, itself or through its copies for known closures (`@`, [[Steps]]);
    * and every function's clones in the Core, on both axes, are charged no more than the budget,
    * counted from the Core (none of these programs has a `fip fn`).
    */
  test("report and Core agree on the clones, and the clones in the Core fit B, on every example and benchmark"):
    val programs = List(
      "examples/01_basics",
      "examples/03_option_result",
      "examples/04_json",
      "examples/05_phantom_types"
    ) ++ Native.benchmarks
    for path <- programs; budget <- List(0, 8, Versions.budget) do
      val a = Program(Files.readString(Path.of(s"$path.fixed"))).at(budget)
      val byName = a.fns.map(f => f.name -> f).toMap
      val base = Steps.origin
      val called = a.fns.flatMap(f => Core.callees(f.body)).map(base).toSet
      val listed = a.candidates.toList.flatMap((f, cs) =>
        cs.filter(c => c.reason.isEmpty && !c.key.contains(":")).map(c => f -> c.key)
      )
      val present = a.fns.map(f => base(f.name)).distinct.flatMap(f => a.typeClones.get(f).map(f -> _))
      assert(present.forall((c, _) => called(c)), s"$path at $budget: a clone nobody calls: $present")
      assertEquals(listed.sorted, present.map(_._2).sorted, s"$path at $budget")
      val family = (f: String) => a.typeClones.get(f).fold(f)(_._1)
      val ownership = a.fns.filter(_.name.contains("#x[")).map(f => family(f.instance))
      val uncharged = a.candidates.toList.flatMap((f, cs) =>
        cs.filter(c => c.reason.isEmpty && !c.charged && !c.key.contains(":")).map(c => f -> c.key)
      ).toSet
      val charged = present.filterNot((_, k) => uncharged(k))
      (charged.map(_._2._1) ++ ownership).groupMapReduce(identity)(_ => 1)(_ + _).foreach { (f, n) =>
        val charge = n * Core.lets(byName(f).body).size
        assert(charge <= budget, s"$path at $budget: $f has $n clones, $charge lets")
      }
      if budget == 0 then assertEquals(charged, Nil, s"$path: a clone with no budget")
      if budget == Versions.budget && path.endsWith("records") then assert(present.nonEmpty, s"$path: no clone")

  /** The code a `Mode` builds is a function of the mode, so `--budget 0` builds the code of `--no-specialise`
    * exactly when it parses to the same mode; that, and that the budget changes the code, is what can fail.
    */
  test("--budget parses a budget anywhere, 0 as --no-specialise's mode, and keeps a malformed one; 0 changes the code"):
    val src = Program(Files.readString(Path.of("bench/programs/fusion/records.fixed")))
    val (mode, rest) = Commands.modeOf(List("ship", "--budget", "0", "f.fixed"))
    assertEquals(rest, List("ship", "f.fixed"))
    assertEquals(mode, Commands.modeOf(List("--no-specialise"))._1)
    assertEquals(Commands.modeOf(List("--budget", "8"))._1, Mode(8))
    val (bad, kept) = Commands.modeOf(List("--budget", "x"))
    assertEquals((bad.budget, kept), (Mode.Default.budget, List("--budget", "x")))
    assertEquals(Commands.modeOf(List("--budget", "-1")), (Mode.Default, List("--budget", "-1")))
    val ir = (m: Mode) => Backend.compile(src.unit, m).fold(ds => fail(s"$ds"), identity)
    assertNotEquals(ir(mode), ir(Mode.Default))

  test("issue 12: fold and unfold copies are mandatory; optional general copies keep the size flags"):
    val unit = Native.compiled("tree_twice.fixed", Files.readString(Path.of("bench/programs/reuse/tree_twice.fixed")))
    def copied(steps: Option[Int]) =
      Backend.analyse(unit, steps = steps).fold(ds => fail(s"$ds"), _.fns).map(_.name)
        .filter(n => n.contains("@") && !n.contains("@direct") && !n.contains("@explicit"))
        .map(Steps.origin).distinct.sorted
    val (map, fold) = ("Tree of u64.map[u64]", "Tree of u64.fold[u64]")
    val (read, parsed) = ("$parsed[u64,u64,Parsed of (ParseError, u64)]", "Parsed of (ParseError, u64).fold[u64]")
    val shown = List(read, "Array of u8.tabulate", "Array of u8.tabulateLoop", parsed, "Tree of A.fold[R]", fold)
    val sizes = Specialise(unit, Versions.budget).fold(ds => fail(s"$ds"), _.fns)
      .filter(f => f.name == map || f.name == fold).map(f => f.name -> Core.lets(f.body).size).toMap
    assertEquals(sizes, Map(map -> 17, fold -> 8))
    assertEquals(copied(Some(Steps.defaultSize)), shown :+ map)
    assertEquals(copied(Some(17)), shown :+ map)
    assertEquals(
      copied(Some(16)),
      shown,
      "map, of 17 lets, is optional; derived folds are mandatory"
    )
    assertEquals(copied(Some(0)), List(parsed, fold))
    assertEquals(copied(None), List(parsed, fold))

  test("decision 16: at the default size every benchmark has the copies it has without a limit"):
    Native.benchmarks.foreach { b =>
      val unit = Native.compiled(s"$b.fixed", Files.readString(Path.of(s"$b.fixed")))
      def names(steps: Option[Int]) = Backend.analyse(unit, steps = steps).fold(ds => fail(s"$ds"), _.fns).map(_.name)
      assertEquals(names(Some(Steps.defaultSize)), names(Some(Int.MaxValue)), b)
    }
