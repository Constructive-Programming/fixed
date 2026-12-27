package fixed.backend

/** Which handler serves the effect of a function value (`spec/effects.md` Rules E3.5 and E8.5 to E8.7): the one around
  * its call that its row speaks of, whatever type it was passed at. Each line of a program is one case.
  */
class FunctionRowRunSuite extends munit.FunSuite, EmitHarness:

  private val ask = header + "effect Ask:\n    fn ask() -> u64\n\n"

  private val builds = List(Mode.Default, Mode.NoSpecialise, Mode.Default.copy(fusion = false))

  /** `cases`, each with what it prints; `Ask` is handled with 42. */
  private def prints(name: String, decls: String, cases: (String, String)*): Unit =
    val main = "\nfn main() -> () with Console =\n" + cases.zipWithIndex.map { case ((c, _), i) =>
      s"    let r$i = handle $c:\n        Ask.ask() => resume(42)\n    Console.printLine(r$i.show())\n"
    }.mkString
    val _ = check(name, ask + decls + main, cases.map(_._2 + "\n").mkString, in = builds)

  test("a function value is called in the same way whatever its row, at any type"):
    prints(
      "row_values",
      """fn twice(g: (u64) -> u64) -> u64 = g(3)
        |fn needs(f: (u64) -> u64 with Ask) -> u64 with Ask = f(1)
        |fn plain(step: ((u64) -> u64 with Ask) -> u64) -> u64 = step((n) -> Ask.ask())
        |fn step(s: ((u64) -> u64 with Ask) -> u64 with Ask) -> u64 with Ask = s((n) -> Ask.ask())
        |fn ap(g: (u64) -> u64 with E) -> u64 with E = g(3)
        |fn all(gs: List of ((u64) -> u64)) -> u64 = gs.fold(0, (_, g) -> g(3))
        |fn some(gs: List of ((u64) -> u64 with Ask)) -> u64 with Ask = gs.fold(0, (_, g) -> g(3))
        |fn any(gs: List of ((u64) -> u64 with E)) -> u64 with E = gs.fold(0, (_, g) -> g(3))
        |fn asks(n: u64) -> u64 with Ask = n.wrappingAdd(Ask.ask())
        |""".stripMargin,
      "needs((n) -> n)" -> "1",
      "twice((n) -> Ask.ask())" -> "42",
      "twice(asks)" -> "45",
      "plain(twice)" -> "42",
      "step(twice)" -> "42",
      "step(ap)" -> "42",
      "all([(n) -> n, asks])" -> "45",
      "some([(n) -> n])" -> "3",
      "any([(n) -> Ask.ask()])" -> "42"
    )

  test("a handler serves the function values whose row names its effect, not those of a row variable"):
    prints(
      "row_handlers",
      """effect Log:
        |    fn log() -> u64
        |
        |fn shadowed(g: (u64) -> u64) -> u64 =
        |    handle g(1).wrappingAdd(Ask.ask()):
        |        Ask.ask() => resume(100)
        |fn named(g: (u64) -> u64 with Ask) -> u64 =
        |    handle g(1).wrappingAdd(Ask.ask()):
        |        Ask.ask() => resume(100)
        |fn both(g: (u64) -> u64 with Log + E) -> u64 with E =
        |    handle g(1).wrappingAdd(Log.log()):
        |        Log.log() => resume(7)
        |fn passed(f: (u64) -> u64) -> u64 = both(f)
        |fn outer(f: (u64) -> u64 with Log) -> u64 =
        |    handle passed(f):
        |        Log.log() => resume(300)
        |fn two(a: () -> u64, b: () -> u64) -> u64 = a().wrappingAdd(b())
        |fn mixed(f: () -> u64) -> u64 =
        |    handle two(f, () -> Ask.ask()):
        |        Ask.ask() => resume(1)
        |fn all(gs: List of (() -> u64), g: () -> u64) -> u64 =
        |    gs.fold(g(), (a, f) -> a.wrappingMul(10).wrappingAdd(f()))
        |fn listed(g: () -> u64) -> u64 =
        |    handle all([g, () -> Ask.ask()], () -> Ask.ask()):
        |        Ask.ask() => resume(1)
        |fn make(k: u64) -> (u64) -> u64 with Ask = (n) -> n.wrappingAdd(k).wrappingAdd(Ask.ask())
        |fn kept() -> (u64) -> u64 with Ask =
        |    handle make(Ask.ask()):
        |        Ask.ask() => resume(5)
        |fn folded(gs: List of ((u64) -> u64 with Ask)) -> u64 with Ask =
        |    gs.fold(0, (a, g) -> a.wrappingAdd(shadowed(g)))
        |fn returned() -> (((u64) -> u64 with Ask) -> u64 with Ask) = open
        |fn open(g: (u64) -> u64 with E) -> u64 with E = g(3)
        |fn quits(f: (u64) -> u64) -> u64 with Fail of String = if f(1) == 43: Fail.fail("no") else: f(2)
        |fn stopped(f: (u64) -> u64) -> u64 =
        |    handle quits((n) -> two(() -> f(n), () -> 0)):
        |        Fail.fail(e) => 9
        |""".stripMargin,
      "shadowed((n) -> n.wrappingAdd(Ask.ask()))" -> "143",
      "named((n) -> n.wrappingAdd(Ask.ask()))" -> "201",
      "both((n) -> n.wrappingAdd(Ask.ask()).wrappingAdd(Log.log()))" -> "57",
      "outer((n) -> n.wrappingAdd(Log.log()))" -> "308",
      "mixed(() -> Ask.ask())" -> "43",
      "listed(() -> Ask.ask())" -> "521",
      "kept()(1)" -> "48",
      "folded([(n) -> n, (n) -> n.wrappingAdd(Ask.ask())])" -> "244",
      "returned()((n) -> n.wrappingAdd(Ask.ask()))" -> "45",
      "stopped((n) -> n.wrappingAdd(Ask.ask())).wrappingAdd(shadowed((n) -> Ask.ask()))" ->
        "151"
    )

  test("a member called through a table gives the handlers of its caller"):
    prints(
      "row_members",
      """cap Run:
        |    fn run(f: (u64) -> u64) -> u64
        |data P:
        |    P(x: u64)
        |P satisfies Run:
        |    fn run(f: (u64) -> u64) = f(self.x)
        |data Q:
        |    Q(x: u64)
        |Q satisfies Run:
        |    fn run(f: (u64) -> u64) = handle f(self.x).wrappingAdd(Ask.ask()):
        |        Ask.ask() => resume(500)
        |fn made(n: u64) -> List of u64 with Ask =
        |    List.unfold(n, (k, build) -> if k == 0: List.Nil else: List.Cons(Ask.ask(), build(k - 1)))
        |fn go(r: is Run, f: (u64) -> u64) -> u64 = r.run((n) -> f(n).wrappingAdd(1))
        |""".stripMargin,
      "go(P.P(3), (n) -> n.wrappingAdd(Ask.ask()))" -> "46",
      "go(Q.Q(4), (n) -> n.wrappingAdd(Ask.ask()))" -> "547",
      "made(2).fold(0, (a, x) -> a.wrappingAdd(x).wrappingAdd(Ask.ask()))" -> "168"
    )
