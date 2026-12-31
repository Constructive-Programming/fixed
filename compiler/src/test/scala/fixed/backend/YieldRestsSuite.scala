package fixed.backend

/** Fewer continuation frames for a yield ([[YieldRests]]): the results are those of the code as written, and a choice
  * saves one frame where the calls between it and its handler can be merged.
  */
class YieldRestsSuite extends munit.FunSuite, EmitHarness:

  private val apart = Mode.Default.copy(recursiveInline = false)
  private val builds = List(Mode.Default, apart, Mode.NoSpecialise, Mode.Default.copy(ownership = false))

  private val effects =
    """multishot effect Choice:
      |    fn choose() -> bool
      |
      |effect Stuck:
      |    fn stuck() -> !
      |
      |""".stripMargin

  private def allocations(name: String, src: String, expected: String): Mode => Long =
    val counts = check(name, src, expected, in = builds)
    m => counts(m)("allocs")

  test("a choice in the step of a fold, in a function that goes on after it, saves one frame and not three"):
    val src = header + effects +
      """fn fill(weights: List of u64, load: u64) -> u64 with Choice + Stuck =
        |    let left = weights.fold(load, (left, w) ->
        |        if Choice.choose():
        |            if w > left: Stuck.stuck() else: left - w
        |        else: left)
        |    if left == 0: 1 else: Stuck.stuck()
        |
        |fn ways(weights: List of u64, load: u64) -> u64 with Overflow =
        |    handle fill(weights, load):
        |        Choice.choose() => resume(true) + resume(false)
        |        Stuck.stuck() => 0
        |
        |fn main() -> () with Console + Overflow =
        |    Console.printLine(ways([1, 2, 3, 4, 5, 6, 7, 8], 18).show())
        |""".stripMargin
    val count = allocations("rests_fold", src, "14\n")
    assert(2 * count(Mode.Default) < count(apart), s"${count(Mode.Default)} of ${count(apart)}")

  test("what follows a choice runs once for each shot, in order, with the values of its own shot"):
    val src = header + effects +
      """fn pick(a: u64, b: u64) -> u64 with Choice + Console =
        |    let chosen = if Choice.choose(): a else: b
        |    Console.printLine(s"picked ${chosen}")
        |    chosen
        |
        |fn pair(names: List of String) -> u64 with Choice + Console + Overflow =
        |    let x = pick(1, 2)
        |    let y = if x == 1: pick(10, 20) else: 30
        |    Console.printLine(s"${names.size()} names, ${x} and ${y}")
        |    x + y
        |
        |fn main() -> () with Console + Overflow =
        |    let all = handle pair(["a", "b"]):
        |        Choice.choose() => resume(true) + resume(false)
        |    Console.printLine(all.show())
        |""".stripMargin
    val expected =
      """picked 1
        |picked 10
        |2 names, 1 and 10
        |picked 20
        |2 names, 1 and 20
        |picked 2
        |2 names, 2 and 30
        |64
        |""".stripMargin
    allocations("rests_order", src, expected)

  test("a loop that runs a choosing loop at each step keeps its constant stack"):
    val src = header + effects +
      """fn row(xs: List of u64, start: u64) -> u64 with Choice =
        |    xs.fold(start, (sum, x) -> if x == 0: (if Choice.choose(): 1 else: 2) else: sum.wrappingAdd(x))
        |
        |fn grid(n: u64) -> u64 with Choice =
        |    let rows = List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i + 1, build(i + 1)))
        |    rows.fold(0, (sum, r) -> row([r, 1], sum).wrappingAdd(row([1], 0)))
        |
        |fn main() -> () with Console =
        |    let total = handle grid(300000):
        |        Choice.choose() => resume(true).wrappingAdd(resume(false))
        |    Console.printLine(total.show())
        |""".stripMargin
    allocations("rests_nested", src, s"${300000L * 300001 / 2 + 2 * 300000}\n")

  test("a rest that aborts, holds a list, or stands in a recursive caller"):
    val src = header + effects +
      """fn pick(xs: List of u64) -> List of u64 with Choice =
        |    if Choice.choose(): xs else: List.Cons(9, xs)
        |
        |fn sized(xs: List of u64) -> u64 with Choice + Stuck =
        |    let ys = pick(xs)
        |    if ys.size() > 2: Stuck.stuck() else: ys.fold(xs.size(), (sum, y) -> sum.wrappingAdd(y))
        |
        |rec fn count(depth: u64) -> u64 with Choice =
        |    if depth == 0: 1 else:
        |        let bonus = if Choice.choose(): 1 else: 2
        |        count(depth - 1).wrappingAdd(bonus)
        |
        |fn main() -> () with Console =
        |    let some = handle sized([3, 4]):
        |        Choice.choose() => resume(true).wrappingAdd(resume(false))
        |        Stuck.stuck() => 100
        |    let few = handle sized([3]):
        |        Choice.choose() => resume(true).wrappingAdd(resume(false))
        |        Stuck.stuck() => 100
        |    let deep = handle count(3):
        |        Choice.choose() => resume(true).wrappingAdd(resume(false))
        |    Console.printLine(s"${some} ${few} ${deep}")
        |""".stripMargin
    allocations("rests_shapes", src, "109 17 44\n")
