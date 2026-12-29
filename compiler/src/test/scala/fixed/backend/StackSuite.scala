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
