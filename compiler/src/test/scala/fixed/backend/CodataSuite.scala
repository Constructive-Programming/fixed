package fixed.backend

import java.nio.file.{Files, Path}

/** Fusion of codata (`spec/type_system.md` Rule 7.7.d) by the cells that a run makes. The functions are those of
  * `modes/codata`, whose results every mode checks.
  */
class CodataSuite extends munit.FunSuite, EmitHarness:

  private def functions(file: String, until: String) =
    val all = Files.readString(Path.of("compiler", "src", "test", "fixed", "modes", file))
    all.take(all.indexOf(until))
  private val library = functions("codata.fixed", "codata Signal")

  /** The same where a step has no `Skip`. */
  private val search = functions("codata_search.fixed", "fn sums")

  private def program(body: String, from: String = library) =
    s"${from}fn main() -> () with Console + Diverge =\n    let n = 10000\n$body"

  /** The cells that a run of `body` makes in mode `mode`. */
  private def cells(name: String, body: String, mode: Mode = Mode.Default, from: String = library): Long =
    val (code, _, err) = run(name, program(body, from), "", mode)
    assertEquals(code, 0, err)
    val counts = Native.counters(err)
    assertEquals(counts("allocs"), counts("frees"), err)
    counts("allocs")

  private def printed(s: String) = s"    Console.printLine(total($s, 0).show())\n"

  /** The most cells of the text printed: one more where it is too long for a small one. */
  private val text = 2L

  test("a pipeline whose stages are known makes no cell, whatever its stages"):
    val odds = "range(n) |> filtered((x) -> odd(x))"
    List(
      s"$odds |> mapped((x) -> x.wrappingMul(3))",
      s"$odds |> flat((x) -> range(2) |> mapped((k) -> x.wrappingAdd(k))) |> take(n)",
      s"zipped(nats(), $odds, (x, y) -> x.wrappingMul(y))",
      s"joined($odds, range(5))"
    ).zipWithIndex.foreach((s, i) => assert(cells(s"known$i", printed(s)) <= text, s))

  test("a stage that looks for its next element in a recursive function makes no cell"):
    val odds = "range(n) |> filtered((x) -> odd(x))"
    List(
      s"$odds |> mapped((x) -> x.wrappingMul(3))",
      s"$odds |> filtered((x) -> x % 3 == 0)",
      s"$odds |> flat((x) -> range(2) |> mapped((k) -> x.wrappingAdd(k)))"
    ).zipWithIndex.foreach((s, i) => assert(cells(s"search$i", printed(s), from = search) <= text, s))

  test("a loop over a stream has one jump back, and one that looks for an element is not made of vectors"):
    val odds = "range(n) |> filtered((x) -> odd(x))"
    val taken = ir("taken", program(printed(odds)), Mode.Default)
    assertEquals(definition(taken, "total").linesIterator.count(_.contains("br label %loop")), 2, taken)
    val sought = ir("sought", program(printed(odds), search), Mode.Default)
    assert(sought.contains("llvm.loop.vectorize.enable"), sought)
    assert(definition(sought, "sought").contains("br label %loop, !llvm.loop"), sought)

  test("the loop of a stream takes the clauses of its handler, and looks none up"):
    val asked =
      """    let r = handle total(range(n) |> filtered((x) -> odd(x)) |> mapped((x) -> x.wrappingMul(Ask.ask())), 0):
        |        Ask.ask() => resume(n)
        |    Console.printLine(r.show())
        |""".stripMargin
    val text = ir("asked", program(asked, search), Mode.Default)
    assert(!text.contains("call ptr @fx_ev_get"), text)

  /** The code of the copy that fusion made of the function whose name starts with `name`. */
  private def definition(ir: String, name: String): String =
    ir.split("\ndefine ").find(_.takeWhile(_ != '(').matches(s".*@\"fx_u_$name.*\\.co.*"))
      .getOrElse(fail(s"no copy of $name in\n$ir")).takeWhile(_ != '}')

  test("a stage chosen at run time is one closure and one step for each element, not one for each part of it"):
    val chosen =
      "    let s = [3, 4].fold(range(n) |> filtered((x) -> odd(x)), (t, i) -> t |> mapped((x) -> x.wrappingMul(i)))\n"
    val body = chosen + printed("s")
    val (fused, apart) = (cells("chosen", body), cells("chosen", body, unfused))
    assert(fused < 45000, fused.toString)
    assert(apart > 2 * fused, (apart, fused).toString)

  test("the memory report names each codata value that is built, and why"):
    val unit = Native.compiled(
      "kept.fixed",
      program("    let s = [3].fold(range(n), (t, i) -> t |> mapped((x) -> x.wrappingMul(i)))\n" + printed("s"))
    )
    val a = Backend.analyse(unit).fold(ds => fail(ds.toString), identity)
    assertEquals(
      a.unfused.get("main").map(_.map(_._2)),
      Some(List("`List of u64.foldLeft` takes it, and has it in too many forms"))
    )
    val known = Backend.analyse(Native.compiled("known.fixed", program(printed("range(n)"))))
    assertEquals(known.map(_.unfused), Right(Map.empty))

  test("a function that adds a stage at each call gets few copies"):
    val grow =
      """rec fn grow(s: Stream of (E, u64), k: u64) -> u64 with E + Diverge =
        |    if k == 0: total(s, 0) else: grow(s |> mapped((x) -> x.wrappingAdd(k)), k.wrappingSub(1))
        |""".stripMargin
    val a = Backend.analyse(Native.compiled(
      "grow.fixed",
      library + grow + "fn main() -> () with Console + Diverge = Console.printLine(grow(range(9), 40).show())\n"
    )).fold(ds => fail(ds.toString), identity)
    val copies = a.fns.count(_.name.startsWith("grow.co"))
    assert(copies <= 16, copies.toString)
