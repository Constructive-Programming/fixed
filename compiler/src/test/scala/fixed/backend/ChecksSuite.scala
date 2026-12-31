package fixed.backend

import java.nio.file.{Files, Path}

/** Checks the compiler leaves out, by proof (`spec/effects.md` Rule E3.6.e.6) or because an earlier one passed
  * (`spec/stdlib.md` Rule S4.16.h), in `modes/overflow_proved`, and what it tells LLVM of loops ([[LoopHints]]).
  */
class ChecksSuite extends munit.FunSuite, EmitHarness:

  private def code(path: String): Map[String, String] =
    val text = ir(
      Path.of(path).getFileName.toString,
      Files.readString(Path.of("compiler/src/test/fixed/modes", path)),
      Mode.Default
    )
    text.split("\n(?=define )").tail.map(f => f.dropWhile(_ != '"').drop(6).takeWhile(_ != '"') -> f).toMap

  private lazy val fns = code("overflow_proved.fixed")

  private def count(f: String, what: String): Int =
    what.r.findAllIn(fns.getOrElse(f, fail(s"no $f in ${fns.keys}"))).size

  test("Rule E3.6.e.6: an operation proved at a call has no check in that call's version, one of a loop keeps it"):
    List("near!0,1", "small!0,1", "far!0,1").foreach(f => assertEquals(count(f, "with.overflow"), 0, f))
    assertEquals(count("far!1", "with.overflow"), 1, "`wide` proves the sum's operand, not the sum")
    assertEquals(count("most!0", "with.overflow"), 0, "a position of an array is below 2^63")
    assertEquals(count("past!1", "with.overflow"), 1, "the sum may be 2^64")
    assertEquals(count("next", "with.overflow"), 1, "nothing bounds the count of a program's own `tabulate`")
    assertEquals(count("loops", "with.overflow"), 1, "`n - 1` is proved, `a + a` is not")
    assert(!fns.keys.exists(_.startsWith("loops!")), fns.keys)

  test("Rule E3.6.e.8: LLVM is told of a proved operation that it fits, and nothing of one that wraps or is checked"):
    def told(f: String) = "= (add|sub|mul)( nuw| nsw|) ".r.findAllMatchIn(fns(f)).map(_.group(2).trim).toSet
    assertEquals(told("near!0,1"), Set("nuw"))
    assertEquals(told("signed"), Set("nsw"))
    assertEquals(told("wrapped"), Set(""))
    assertEquals(told("loops"), Set("nuw"), "`n - 1`; `a + a` is checked")

  test("Rule E3.6.e.7: a float truncated where conditions bound it has no check, and reads below the bound no test"):
    val fns = code("truncation_proved.fixed").map((n, f) => n.takeWhile(c => c != '[' && c != '!') -> f)
    val kept = List("denied", "below", "closed", "crossed", "shadowed", "edge", "part")
    val checked = fns.filter((_, f) => "%in\\.\\d+ = and i1".r.findFirstIn(f).isDefined).keySet
    assertEquals(checked, kept.toSet)
    List("inside" -> 0, "lifted" -> 0, "narrow" -> 0, "edge" -> 1, "part" -> 1).foreach((f, tests) =>
      assertEquals("@fx_abort_arith\\(i64 \\d+, i32 2,".r.findAllIn(fns(f)).size, tests, f)
    )

  test("Rule E3.6.e.10: a `u64` proved below 2^63 converts as a signed integer, any other by the runtime's test"):
    val fns = code("sign_bit.fixed")
    def ways(f: String) = List("sitofp i64|fptosi", "@fx_u64_to|@fx_f64_to").map(_.r.findAllIn(fns(f)).size)
    val signed = List("centre!0,1" -> 2, "cycle" -> 1, "low" -> 1, "below!0" -> 2)
    signed.foreach((f, n) => assertEquals(ways(f), List(n, 0), f))
    assertEquals(ways("centre!1"), List(1, 1), "only the count is below 2^63 at that call")
    List("any" -> 1, "past" -> 1, "free" -> 2).foreach((f, n) => assertEquals(ways(f), List(0, n), f))
    assertEquals(fns.keys.count(f => f.contains("lambda") && ways(f) == List(0, 1)), 1, "a program's own `tabulate`")

  test("Rule S4.16.h: an index read once is tested once, in the same array only"):
    val calls = List("br i1 %in[.]", "%array.get_64[.]\\d+ =", "call [^@]*@fx_array_(own|alone)")
    def counts(f: String) = calls.map(count(f, _))
    assertEquals(counts("bump[Array of u64]#x[0:cell]"), List(1, 2, 1))
    assertEquals(counts("bump[Array of u64]!0,1#x[0:cell]"), List(0, 2, 1))
    fns.filter((n, _) => n.startsWith("other[") || n.startsWith("apart[")).foreach((n, f) =>
      assertEquals(calls.map(count(n, _)), List(if n.contains("!0") then 0 else 1, 1, 1), f)
    )

  test("a loop over a small constant range is unrolled, a longer or an unknown one is not"):
    val upto = "use std.io.Console\n\nfn upto(n: u64) -> List of u64 =\n" +
      "    List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i + 1)))\n\n" +
      "fn sum(n: u64, k: u64) -> u64 = upto(BOUND).fold(k, (a, x) -> a.wrappingMul(x))\n\n" +
      "fn main() -> () with Console = Console.printLine(sum(4.saturatingAdd(1), 1).show())\n"
    val hinted = (bound: String) =>
      "!llvm\\.loop !(\\d+)".r.findAllIn(ir(s"unroll_$bound", upto.replace("BOUND", bound), Mode.Default)).toList
    assertEquals(List("5", "8", "9", "n").map(hinted(_).size), List(1, 1, 0, 0))

  test("a loop that takes its position apart by a width divides once, where it starts, and its step does not"):
    val fns = code("rows.fixed")
    val divisions = fns.map((n, f) => n -> "= u(rem|div) ".r.findAllIn(f).size)
    val (loops, others) =
      divisions.filter((n, _) => n.contains("lambda")).partition((n, _) => fns(n).contains("\nrows:\n"))
    assertEquals(loops.values.toList, List(2, 2, 2, 2), "one remainder and one quotient, for a lane's first position")
    assertEquals(others.values.toList.sorted.reverse.take(2), List(2, 0), "`cube` takes the line apart again")

  test("the loop that fills a new array is told that no other name reaches it"):
    val fills = fns.filter((n, _) => n.contains(".tabulateLoop"))
    assert(fills.nonEmpty && fills.values.forall(_.linesIterator.next().contains("(ptr noalias %a")), fills.keys)
