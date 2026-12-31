package fixed.backend

import fixed.diagnostics.DiagCode

class RecursiveCleanupSuite extends munit.FunSuite:
  private val nest = """use std.io.Console
    |data H:
    |    H(n: u64)
    |H satisfies Resource of Console:
    |    fn release = Console.printLine(self.n.show())
    |data Nest of T:
    |    End
    |    More(next: Nest of (Tuple of (T, T)), value: T)
    |""".stripMargin

  test("growing cleanup types stop with a diagnostic before expanding an unbounded sequence of fields"):
    val src = nest + """fn drop(consume x: Nest of H) -> () with Console = ()
      |fn main() -> () with Console = drop(Nest.End)
      |""".stripMargin
    val ds = Backend.analyse(Native.compiled("<nest>", src)).swap.toOption.getOrElse(fail("expected a diagnostic"))
    assert(ds.exists(d => d.code == DiagCode.B005 && d.message.contains("recursive type expansion limit")))

  test("the same growing data with no release obligations needs no structural cleanup"):
    val src = nest + """fn drop(consume x: Nest of u64) -> () = ()
      |fn main() -> () = drop(Nest.End)
      |""".stripMargin
    Backend.analyse(Native.compiled("<plain>", src)).fold(ds => fail(ds.toString), _ => ())

  test("only a closed, resource-free executable can omit inferred cleanup evidence"):
    def evidence(src: String, roots: List[String]) =
      val lower = Lower(Native.compiled("<cleanup>", src), roots = roots)
      val fns = lower.program.fold(ds => fail(ds.toString), identity)
      val drop = fns.find(_.name == "drop").getOrElse(fail("missing drop"))
      drop.params.count(p => lower.evidenceVars(p.name))
    val drop = "fn drop(consume x: A) -> () = ()\n"
    val main = "fn main() -> () = drop(1)\n"
    assertEquals(evidence(drop + main, Nil), 0)
    assertEquals(evidence("pub " + drop, List("drop")), 1)
    assertEquals(evidence(nest + drop + main, Nil), 1)
