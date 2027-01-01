package fixed.typer

import fixed.compileCode
import munit.FunSuite

/** What the typer says of codata and of the step of its `unfold` (`spec/type_system.md` §7.7); what codata computes is
  * in `modes/codata`.
  */
class CodataSuite extends FunSuite:
  import TotalitySuite.accepted

  private val stream =
    """data Step of (E, A):
      |    Done
      |    Emit(head: A, rest: Stream of (E, A))
      |codata Stream of (E, A):
      |    step: Step of (E, A) with E
      |codata Signal of A:
      |    now: A
      |    later: Signal of A
      |codata Lazy of A: force: A
      |codata Knot of A: run: (Knot of A) -> A
      |""".stripMargin

  private def refused(source: String, code: String, message: String): Unit =
    val errors = compileCode(stream + source).diagnostics.filter(_.isError).map(d => d.code.toString -> d.message)
    assertEquals(errors.headOption, Some(code -> message), source)

  private def unfold(step: String) = s"fn f() -> Stream of ((), u64) = Stream.unfold(0, $step)\n"

  test("a step gives each observation, and `build` stands in its result"):
    List(
      unfold("(n, build) -> Step.Emit(n, build(n))"),
      unfold("(n, build) -> if n > 3: Step.Done else: Step.Emit(n, n |> build)"),
      "fn f(s: Stream of (E, u64)) -> Stream of (E, u64) =\n    Stream.unfold(s, (t, build) ->\n" +
        "        match t.step:\n            Step.Done => Step.Done\n            Step.Emit(a, r) => Step.Emit(a, build(r)))\n",
      "fn f() -> Signal of u64 = Signal.unfold(0, (n, build) -> Signal.Signal(n, build(n)))\n",
      "fn f() -> u64 = Lazy.unfold(3, (n, _) -> n).force\n",
      "fn f() -> Stream of (E, u64) =\n    let s = Stream.unfold(0, (n, build) -> Step.Emit(n, build(n)))\n    s\n",
      "fn codata(codata: u64) -> u64 = codata\n"
    ).foreach(s => accepted(stream + s))

  test("a use of `build` before the result, which may never come, is refused"):
    val early = "`build` is used before the observation has a result, which may then never come"
    List(
      unfold("(n, build) -> build(n).step"),
      unfold("(n, build) -> Step.Emit(n, g(build(n)))") + "fn g(s: Stream of ((), u64)) -> Stream of ((), u64) = s\n",
      unfold("(n, build) -> Step.Emit(h(build), build(n))") +
        "fn h(b: u64 -> Stream of ((), u64)) -> u64 = 1\n",
      "fn f() -> Signal of u64 = Signal.unfold(0, (n, build) -> Signal.Signal(build(n).now, build(n)))\n"
    ).foreach(refused(_, "T036", early))

  test("a value of codata is made by `unfold` alone, and is only observed"):
    val one = "s: Stream of ((), u64)"
    refused("fn f() -> Stream of ((), u64) = Stream.Stream(Step.Done)\n", "T001", "not found: Stream.Stream")
    refused(
      s"fn f($one) -> u64 =\n    match s:\n        Stream.Stream(_) => 1\n",
      "T001",
      "not found: variant Stream.Stream"
    )
    refused(
      s"fn f($one) -> u64 = s.fold(0, (a, _) -> a)\n",
      "T001",
      "not found: member fold of Stream of ((), u64)"
    )
    refused(s"fn f($one) -> bool = s == s\n", "T010", "Stream of ((), u64) does not satisfy Eq")
    refused(
      unfold("g") + "fn g(n: u64, build: u64 -> Stream of ((), u64)) -> Step of ((), u64) = Step.Done\n",
      "T006",
      "`Stream.unfold` takes a seed and a step written at the call"
    )
    refused(
      "fn f() -> Stream of ((), u64) = Stream.unfoldN(3, 0, Step.Done, (n, build) -> Step.Emit(n, build(n)))\n",
      "T006",
      "`Stream` is codata, whose values have no depth to limit"
    )
    refused(
      "fn f() -> Signal of u64 = Signal.unfold(0, (n, build) -> build(n))\n",
      "T006",
      "a branch of the step does not give the 2 observation(s) of `Signal`"
    )

  test("a counter ends the walk over a stream, and the rest of the stream does not"):
    def walk(n: String) =
      "rec fn count(s: Stream of ((), u64), n: u8) -> u8 with Overflow =\n    match s.step:\n" +
        s"        Step.Done => n\n        Step.Emit(_, r) => count(r, $n)\n"
    accepted(stream + walk("n + 1"))
    refused(walk("n"), "T027", "`count` calls itself")

  test("an observation performs its row, is no part of its value, and shows a function given itself"):
    refused(
      "fn f(s: Stream of (Diverge, u64)) -> bool =\n    match s.step:\n        Step.Done => true\n        Step.Emit(_, _) => false\n",
      "E080",
      "effect Diverge is not declared by f"
    )
    refused(
      "rec fn f(s: Stream of ((), u64)) -> u64 =\n    match s.step:\n        Step.Done => 0\n        Step.Emit(_, r) => f(r)\n",
      "T027",
      "`f` calls itself"
    )
    refused(
      "fn f(x: Knot of u64) -> u64 =\n    let g = x.run\n    g(x)\n",
      "E080",
      "effect Diverge is not declared by f"
    )
