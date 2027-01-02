package fixed.backend

/** Handlers built with no saved continuation ([[LocalClauses]]): the results are those of the code as written, and what
  * the copies could change is left to the yields.
  */
class LocalClausesSuite extends munit.FunSuite, EmitHarness:

  private val apart = Mode.Default.copy(recursiveInline = false)
  private val saving = Mode.Default.copy(localClauses = false)
  private val builds = List(
    Mode.Default,
    apart,
    saving,
    Mode.NoSpecialise,
    Mode.Default.copy(ownership = false),
    Mode.Default.copy(frames = false),
    Mode.Default.copy(scalar = false, flat = false)
  )

  private val effects =
    """multishot effect Choice:
      |    fn choose() -> bool
      |
      |effect Stuck:
      |    fn stuck() -> !
      |
      |fn both(b: bool) -> u64 = if b: 1 else: 2
      |
      |""".stripMargin

  /** [[check]] in all of `builds`, and how many handlers of the default build are copies. */
  private def direct(name: String, body: String, expected: String): Int =
    val src = header + effects + body.stripMargin
    check(name, src, expected, in = builds)
    def copies(mode: Mode) = "define [^\n]*@answer:".r.findAllIn(ir(name, src, mode)).size
    assertEquals(copies(saving), 0, "--no-local-clauses")
    copies(Mode.Default)

  private def taken(name: String, body: String, expected: String): Unit =
    assert(direct(name, body, expected) > 0, "the handler saves its continuation")

  private def left(name: String, body: String, expected: String): Unit =
    assertEquals(direct(name, body, expected), 0)

  test("a clause that resumes never, once and twice, by the operation's argument"):
    taken(
      "direct_shots",
      """multishot effect Ask:
        |    fn ask(n: u64) -> u64
        |
        |rec fn sum(n: u64, total: u64) -> u64 with Ask =
        |    if n == 0: total else: sum(n.wrappingSub(1), total.wrappingMul(10).wrappingAdd(Ask.ask(n)))
        |
        |fn all(n: u64) -> u64 =
        |    handle sum(n, 0):
        |        Ask.ask(k) =>
        |            if k == 1: resume(7) else: if k == 2: resume(1).wrappingAdd(resume(2)) else: if k == 5: 99 else: resume(k)
        |        return(v) => v.wrappingAdd(1000)
        |
        |fn main() -> () with Console =
        |    Console.printLine(s"${all(0)} ${all(1)} ${all(2)} ${all(4)} ${all(6)}")
        |""",
      "1000 1007 2044 10644 99\n"
    )

  test("a first shot that fails, and a second that does not"):
    taken(
      "direct_fails",
      """fn pick(n: u64) -> u64 with Choice + Stuck =
        |    let a = Choice.choose()
        |    if a: Stuck.stuck() else: if Choice.choose(): n else: Stuck.stuck()
        |
        |fn main() -> () with Console =
        |    let r = handle pick(5):
        |        Choice.choose() => resume(true).wrappingMul(10).wrappingAdd(resume(false))
        |        Stuck.stuck() => 3
        |    Console.printLine(r.show())
        |""",
      "83\n"
    )

  test("a failure in a function that is called stays under its handler"):
    left(
      "direct_callee",
      """rec fn deep(n: u64) -> u64 with Stuck =
        |    if n == 0: Stuck.stuck() else: if n == 100: 7 else: deep(n.wrappingSub(1)).wrappingAdd(1)
        |
        |fn pick() -> u64 with Choice + Stuck = deep(if Choice.choose(): 50 else: 103)
        |
        |fn main() -> () with Console =
        |    let r = handle pick():
        |        Choice.choose() => resume(true).wrappingMul(100).wrappingAdd(resume(false))
        |        Stuck.stuck() => 3
        |    Console.printLine(r.show())
        |""",
      "310\n"
    )

  test("a failure of one instance of an effect goes to the clause that takes it"):
    val stop = """effect Stop of A:
        |    fn stop() -> !
        |
        |fn pick(n: u64) -> u64 with Choice + Stop of u64 = if Choice.choose(): Stop.stop() else: n
        |
        |"""
    taken(
      "direct_instance",
      stop + """fn main() -> () with Console =
        |    let r = handle pick(7):
        |        Choice.choose() => resume(true).wrappingMul(100).wrappingAdd(resume(false))
        |        Stop.stop() => 10
        |    Console.printLine(r.show())
        |""",
      "1007\n"
    )
    direct(
      "direct_instances",
      """fn pick() -> u64 with Choice + Fail of String + Fail of i64 =
        |    if Choice.choose(): (if Choice.choose(): Fail.fail("a") else: Fail.fail(4 is i64)) else: 7
        |
        |fn main() -> () with Console =
        |    let r = handle pick():
        |        Choice.choose() => resume(true).wrappingMul(10).wrappingAdd(resume(false))
        |        Fail.fail(_e: i64) => 2
        |        Fail.fail(_e: String) => 1
        |    Console.printLine(r.show())
        |""",
      "127\n"
    )

  test("an operation of an effect with a parameter, performed by generic code and by a function value"):
    direct(
      "direct_generic",
      """multishot effect Ask of A:
        |    fn ask() -> A
        |
        |fn call(f: () -> A with Ask of A) -> A with Ask of A = f()
        |
        |rec fn again(n: u64, f: () -> A with Ask of A) -> A with Ask of A = if n == 0: f() else: again(n.wrappingSub(1), f)
        |
        |fn main() -> () with Console =
        |    let a = handle call(() -> Ask.ask()):
        |        Ask.ask() => resume(21).wrappingAdd(resume(22))
        |    let b = handle (handle call(() -> again(2, () -> Ask.ask())).wrappingAdd(Ask.ask()):
        |        Ask.ask() => resume(1).wrappingAdd(resume(2)).wrappingMul(Ask.ask())
        |      ):
        |        Ask.ask() => resume(3).wrappingAdd(resume(4))
        |    Console.printLine(s"${a} ${b}")
        |""",
      "43 1176\n"
    )

  test("a function that makes the argument of an operation fails under the handler"):
    left(
      "direct_argument",
      """multishot effect Ask:
        |    fn ask(n: u64) -> u64
        |
        |rec fn small(n: u64) -> u64 with Stuck =
        |    if n == 0: 5 else: if n > 100: Stuck.stuck() else: small(n.wrappingSub(1)).wrappingAdd(1)
        |
        |fn pick(n: u64) -> u64 with Ask + Stuck = Ask.ask(small(n)).wrappingAdd(Ask.ask(small(n.wrappingMul(4))))
        |
        |fn all(n: u64) -> u64 =
        |    handle pick(n):
        |        Ask.ask(k) => resume(k).wrappingAdd(resume(1))
        |        Stuck.stuck() => 3
        |
        |fn main() -> () with Console = Console.printLine(s"${all(2)} ${all(50)} ${all(200)}")
        |""",
      "44 6 3\n"
    )

  test("a capability in a clause that performs an operation of the handler outside"):
    direct(
      "direct_capability",
      """fn weigh(ws: W is Folding of u64) -> u64 with Choice =
        |    ws.fold(0, (sum, w) -> sum.wrappingAdd(w.wrappingMul(both(Choice.choose()))))
        |
        |multishot effect Ask:
        |    fn ask() -> u64
        |
        |fn inner(ws: W is Folding of u64) -> u64 with Choice =
        |    handle Ask.ask():
        |        Ask.ask() => resume(weigh(ws)).wrappingAdd(resume(5))
        |
        |fn main() -> () with Console =
        |    let r = handle inner([10]):
        |        Choice.choose() => resume(true).wrappingMul(100).wrappingAdd(resume(false))
        |    Console.printLine(r.show())
        |""",
      "1525\n"
    )

  test("a function that returns nothing and fails, before what follows"):
    taken(
      "direct_unit",
      """fn step() -> () with Choice + Stuck = if Choice.choose(): Stuck.stuck() else: ()
        |
        |fn steps() -> u64 with Choice + Stuck =
        |    step()
        |    10
        |
        |fn main() -> () with Console =
        |    let r = handle steps():
        |        Choice.choose() => resume(true).wrappingMul(100).wrappingAdd(resume(false))
        |        Stuck.stuck() => 3
        |    Console.printLine(r.show())
        |""",
      "310\n"
    )

  test("each shot takes a list and a text of its own, and none that is not resumed leaks"):
    taken(
      "direct_owned",
      """multishot effect Ask:
        |    fn ask() -> u64
        |
        |fn pick(xs: List of u64, name: String) -> String with Ask =
        |    let n = Ask.ask()
        |    let ys = xs.map((x) -> x.wrappingAdd(n))
        |    name.concat("!").concat(ys.fold(0, (sum, y) -> sum.wrappingAdd(y)).show())
        |
        |fn all(k: u64) -> String =
        |    handle pick(List.unfold(k, (i, build) -> if i == 0: List.Nil else: List.Cons(i, build(i - 1))), "n".concat(k.show())):
        |        Ask.ask() => if k == 1: "none" else: if k == 2: resume(1) else: resume(1).concat(resume(2))
        |
        |fn main() -> () with Console = Console.printLine(s"${all(1)} ${all(2)} ${all(3)}")
        |""",
      "none n2!5 n3!9n3!12\n"
    )

  test("a clause and a return clause that fail do so for the handler outside, after the shots before"):
    taken(
      "direct_clause_fails",
      """fn pick() -> u64 with Choice + Console =
        |    let b = Choice.choose()
        |    Console.printLine(both(b).show())
        |    both(b)
        |
        |fn inner() -> u64 with Stuck + Console =
        |    handle pick():
        |        Choice.choose() =>
        |            let a = resume(true)
        |            if a == 1: Stuck.stuck() else: a.wrappingAdd(resume(false))
        |        Stuck.stuck() => 50
        |
        |fn returns() -> u64 with Stuck + Console =
        |    handle pick():
        |        Choice.choose() => resume(false).wrappingAdd(resume(true))
        |        Stuck.stuck() => 50
        |        return(v) => if v == 1: Stuck.stuck() else: v
        |
        |fn main() -> () with Console =
        |    let a = handle inner():
        |        Stuck.stuck() => 8
        |    let b = handle returns():
        |        Stuck.stuck() => 9
        |    Console.printLine(s"${a} ${b}")
        |""",
      "1\n2\n1\n8 9\n"
    )

  test("a checked sum of the answers fails outside, and one of the subject under the handler that catches it"):
    taken(
      "direct_checked",
      """fn pick(n: u64) -> u64 with Choice + Overflow = if Choice.choose(): n + 1 else: n
        |
        |fn sum(n: u64) -> u64 with Overflow =
        |    handle pick(n):
        |        Choice.choose() => resume(true) + resume(false)
        |
        |fn caught(n: u64) -> u64 =
        |    handle pick(n):
        |        Choice.choose() => resume(true).wrappingAdd(resume(false))
        |        Overflow.overflow() => 5
        |
        |fn safe(n: u64) -> u64 =
        |    handle sum(n):
        |        Overflow.overflow() => 11
        |
        |fn main() -> () with Console =
        |    let top = both(true).wrappingSub(2)
        |    Console.printLine(s"${safe(4)} ${safe(top.wrappingSub(1))} ${safe(top)} ${caught(4)} ${caught(top)}")
        |""",
      "9 11 11 9 4\n"
    )

  test("a return clause performs the effect for the handler outside, which is left to a saved continuation"):
    left(
      "direct_return",
      """fn pick() -> u64 with Choice = both(Choice.choose())
        |
        |fn inner() -> u64 with Choice =
        |    handle pick():
        |        Choice.choose() => resume(true).wrappingMul(10).wrappingAdd(resume(false))
        |        return(v) => v.wrappingAdd(both(Choice.choose()))
        |
        |fn main() -> () with Console =
        |    let r = handle inner():
        |        Choice.choose() => resume(true).wrappingMul(1000).wrappingAdd(resume(false))
        |    Console.printLine(r.show())
        |""",
      "23057034\n"
    )

  test("nested handlers of one effect, with a list, a text and a function that all shots share"):
    taken(
      "direct_nested",
      """fn pick(xs: List of u64, name: String) -> String with Choice =
        |    let more = List.Cons(both(Choice.choose()), xs)
        |    let end = if Choice.choose(): name else: "none"
        |    s"${more.fold(0, (sum, x) -> sum.wrappingMul(10).wrappingAdd(x))}${end}"
        |
        |fn inner(xs: List of u64, name: String) -> String =
        |    handle pick(xs, name):
        |        Choice.choose() => s"${resume(true)},${resume(false)};${name}"
        |
        |fn outer(xs: List of u64, name: String) -> String with Choice =
        |    let first = both(Choice.choose())
        |    let text = inner(List.Cons(first, xs), name)
        |    s"[${text}]"
        |
        |fn main() -> () with Console =
        |    let xs = [8, 9]
        |    let r = handle outer(xs, "n".concat("m")):
        |        Choice.choose() => s"${resume(false)} ${resume(true)} ${xs.size()}"
        |    Console.printLine(r)
        |""",
      "[1289nm,1289none;nm,2289nm,2289none;nm;nm] [1189nm,1189none;nm,2189nm,2189none;nm;nm] 2\n"
    )

  test("the rest finds the handlers around the handle, and prints in the order of the shots"):
    taken(
      "direct_others",
      """effect Scale:
        |    fn scale(n: u64) -> u64
        |
        |fn pick(n: u64) -> u64 with Choice + Scale + Console =
        |    let a = Scale.scale(n)
        |    let b = both(Choice.choose())
        |    Console.printLine(s"shot ${b}")
        |    Scale.scale(a.wrappingAdd(b))
        |
        |fn main() -> () with Console =
        |    let r = handle (handle pick(1):
        |        Choice.choose() => resume(true).wrappingMul(1000).wrappingAdd(resume(false))
        |      ):
        |        Scale.scale(n) => resume(n.wrappingMul(3))
        |    Console.printLine(r.show())
        |""",
      "shot 1\nshot 2\n12015\n"
    )

  test("a continuation given away, or resumed under another handler, is saved"):
    left(
      "direct_away",
      """data Saved:
        |    Saved(step: () -> u64)
        |
        |fn pick() -> u64 with Choice = both(Choice.choose()).wrappingAdd(40)
        |
        |fn later() -> Saved =
        |    handle pick():
        |        Choice.choose() => Saved.Saved(() -> match resume(true):
        |            Saved.Saved(k) => k())
        |        return(v) => Saved.Saved(() -> v)
        |
        |fn main() -> () with Console =
        |    match later():
        |        Saved.Saved(k) => Console.printLine(k().wrappingAdd(k()).show())
        |""",
      "82\n"
    )

  test("a value with a release, alive over a choice, is released once for each shot, and saved"):
    left(
      "direct_release",
      """data Held:
        |    Held(n: u64)
        |
        |Held satisfies Resource of Console:
        |    fn release = Console.printLine("released ".concat(self.n.show()))
        |
        |fn pick() -> u64 with Choice + Stuck + Console =
        |    let b = both(Choice.choose())
        |    let held = Held.Held(b)
        |    if b == 1: Stuck.stuck() else: held.n.wrappingAdd(10)
        |
        |fn main() -> () with Console =
        |    let r = handle pick():
        |        Choice.choose() => resume(true).wrappingAdd(resume(false))
        |        Stuck.stuck() => 100
        |    Console.printLine(r.show())
        |""",
      "released 1\nreleased 2\n112\n"
    )

  test("a generic subject, a value of several words and an answer of another type"):
    taken(
      "direct_types",
      """data Pair:
        |    Pair(a: u64, b: u64, c: u64)
        |
        |fn keep(x: T, y: T) -> T with Choice = if Choice.choose(): x else: y
        |
        |fn run(x: T, y: T, f: T -> u64) -> List of u64 =
        |    handle keep(x, y):
        |        Choice.choose() => resume(true).fold(resume(false), (xs, x) -> List.Cons(x, xs))
        |        return(v) => [f(v)]
        |
        |fn main() -> () with Console =
        |    let some = run(Pair.Pair(1, 2, 3), Pair.Pair(4, 5, 6), (p) -> p.a.wrappingMul(100).wrappingAdd(p.c))
        |    let more = run("a", "bcd", (s) -> if s == "a": 1 else: 3)
        |    Console.printLine(s"${some.fold(0, (n, x) -> n.wrappingMul(1000).wrappingAdd(x))} ${more.size()}")
        |""",
      "103406 2\n"
    )

  test("handlers in the lanes of a par"):
    taken(
      "direct_lanes",
      """rec fn search(n: u64, sum: u64) -> u64 with Choice + Stuck =
        |    if n == 0: (if sum % 3 == 0: 1 else: Stuck.stuck()) else:
        |        search(n.wrappingSub(1), if Choice.choose(): sum.wrappingAdd(n) else: sum)
        |
        |fn count(n: u64) -> u64 =
        |    handle search(n % 8, n):
        |        Choice.choose() => resume(true).wrappingAdd(resume(false))
        |        Stuck.stuck() => 0
        |
        |fn all() -> Array of u64 = Updating.tabulate(5000, (i) -> count(i))
        |
        |fn main() -> () with Console =
        |    Console.printLine(all().fold(0, (sum, x) -> sum.wrappingAdd(x)).show())
        |""",
      s"${(0 until 5000).map(n =>
          (0 until 1 << (n % 8)).count(s => (n + (1 to n % 8).filter(i => (s >> (i - 1) & 1) == 1).sum) % 3 == 0)
        ).sum}\n"
    )

  test("a recursion as deep as with saved continuations, and one that ends in resume with no stack"):
    taken(
      "direct_deep",
      """affine effect Step:
        |    fn step(x: u64) -> u64
        |
        |rec fn walk(n: u64, sum: u64) -> u64 with Step =
        |    if n == 0: sum else: walk(n.wrappingSub(1), sum.wrappingAdd(Step.step(n)))
        |
        |fn main() -> () with Console =
        |    let a = handle walk(100000, 0):
        |        Step.step(x) => resume(x).wrappingMul(3) % 1000003
        |    let b = handle walk(3000000, 0):
        |        Step.step(x) => if x == 7: 1 else: resume(x.wrappingMul(3))
        |    Console.printLine(s"${a} ${b}")
        |""",
      "381096 1\n"
    )

  test("a handler whose copies would be too large, each operation with the clause and all that follows"):
    val rounds = 90
    left(
      "direct_large",
      s"""fn many(x: u64) -> u64 with Choice =
         |    let s0 = x
         |${(1 to rounds).map(i =>
          s"    let s$i = if Choice.choose(): s${i - 1}.wrappingAdd($i) else: s${i - 1}.wrappingMul(3)\n"
        ).mkString}    s$rounds
         |
         |fn main() -> () with Console =
         |    let r = handle many(1):
         |        Choice.choose() => resume(true).wrappingMul(5).wrappingAdd(3).wrappingMul(7).wrappingAdd(1)
         |    Console.printLine(r.show())
         |""".stripMargin,
      s"${(1 to rounds).foldLeft(BigInt(1 +
          rounds * (rounds + 1) / 2))((r, _) => ((r * 5 + 3) * 7 + 1) % (BigInt(1) << 64))}\n"
    )

  test("a chain of functions that only call the next one, too long for its copies"):
    val links = 300
    left(
      "direct_chain",
      s"""fn f0(x: u64) -> u64 with Choice = if Choice.choose(): x else: x.wrappingMul(3)
         |${(1 to links).map(i => s"fn f$i(x: u64) -> u64 with Choice = f${i - 1}(x.wrappingAdd($i))\n").mkString}
         |fn main() -> () with Console =
         |    let r = handle f$links(1):
         |        Choice.choose() => resume(true).wrappingMul(10).wrappingAdd(resume(false))
         |    Console.printLine(r.show())
         |""".stripMargin,
      s"${(1 + links * (links + 1) / 2) * 13}\n"
    )
