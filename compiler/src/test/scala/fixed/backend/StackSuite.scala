package fixed.backend

/** The stack a program runs on (`spec/memory_management.md` Rule MM6.5). How deep it lets a recursion go is in
  * `matrix/stack.matrix`.
  */
class StackSuite extends munit.FunSuite, EmitHarness:

  private val deep = "rec fn deep(n: u64) -> u64 = if n == 0: 0 else: deep(n - 1).wrappingAdd(n).wrappingMul(3)\n\n"

  private def ended(name: String, body: String, stack: String): (Int, String, String) =
    val ir = lowered(name, header + deep + s"fn main() -> () with Console =\n$body")
      .fold(ds => fail(ds.toString), identity)
    val exe = Backend.ship(ir, dir.resolve(name)).fold(d => fail(d.message), identity)
    val env = Map("FIXED_RT_STACK" -> stack, "FIXED_RT_LANES" -> "4")
    val (code, out, err) = Native.exec(Seq(exe.toAbsolutePath.toString), Array.empty, exe, env)
    (code, String(out, "UTF-8"), String(err, "UTF-8"))

  private val overflow = "fixed: stack overflow (FIXED_RT_STACK=n gives the program n MiB)\n"
  private val alone = "    Console.printLine(\"start\")\n    Console.printLine(deep(5000000).show())\n"
  private val lanes =
    "    let (a, b) = par (deep(5000000), deep(5000001))\n    Console.printLine(a.wrappingAdd(b).show())\n"

  test("Rule MM6.5: a recursion that outgrows the stack says so, after what the program printed"):
    assertEquals(ended("alone", alone, "16"), (102, "start\n", overflow))
    assertEquals(ended("lanes", lanes, "8"), (102, "", overflow))

  test("Rule MM6.5: FIXED_RT_STACK sets the size, for lanes too, and a size the system refuses is halved"):
    assertEquals(ended("wide", lanes, "1024"), (0, "10018053611695578947\n", ""))
    assertEquals(ended("refused", alone, "999999999")._1, 0)

  test("Rule MM6.5: with 0 the program stays on the system's stack"):
    assertEquals(ended("system", alone.replace("5000000", "1000"), "0")._1, 0)

  /** `-O0` makes a jump only of a call that the compiler marks. */
  test("Rule MM6.5: functions that call each other last take no stack, without the optimiser too"):
    val row = "with Diverge + Overflow"
    val loops =
      List("u64" -> "n", "bool" -> "true", "()" -> "()", "String" -> "\"end\"", "Three" -> "Three.Three(n, 1, 2)")
        .zipWithIndex.map { case ((t, end), i) =>
          s"""rec fn ping$i(n: u64) -> $t $row = if n == 0: $end else: pong$i(n - 1)
           |rec fn pong$i(n: u64) -> $t $row = if n == 0: $end else: ping$i(n - 1)
           |data Next$i:
           |    Stop$i
           |    Step$i(f: u64 -> $t $row)
           |rec fn go$i(n: u64) -> $t $row = run$i(if n == 0: Next$i.Stop$i else: Next$i.Step$i((m) -> go$i(m)), n)
           |fn run$i(s: Next$i, n: u64) -> $t $row = match s:
           |    Next$i.Stop$i => $end
           |    Next$i.Step$i(f) => f(n - 1)
           |""".stripMargin
        }.mkString
    val calls = List("$0(N).show()", "$1(N).show()", "$3(N)", "$4(N).b.show()").flatMap(c =>
      List("ping", "go").map(f => s"    Console.printLine(${c.replace("$", f).replace("N", "3000000")})\n")
    ).mkString
    val src =
      s"${header}data Three:\n    Three(a: u64, b: u64, c: u64)\n${loops}fn main() -> () with Console + Diverge + Overflow =\n" +
        s"    ping2(3000000)\n    go2(3000000)\n$calls"
    val ir = lowered("last", src).fold(ds => fail(ds.toString), identity)
    val exe = Backend.ship(ir, dir.resolve("last"), dev = true).fold(d => fail(d.message), identity)
    val (code, out, err) = Native.exec(Seq(exe.toAbsolutePath.toString), Array.empty, exe, Map.empty)
    assertEquals((code, String(out, "UTF-8"), String(err, "UTF-8")), (0, "0\n0\ntrue\ntrue\nend\nend\n1\n1\n", ""))
