package fixed.typer

import fixed.compileCode
import fixed.diagnostics.DiagCode
import fixed.diagnostics.DiagCode.*

/** The rows of function types where they meet (`spec/effects.md` Rules E5.5.a and E8.5 to E8.7). */
class FunctionRowSuite extends munit.FunSuite:

  private val ask = "effect Ask:\n    fn ask() -> u64\n\n"

  private def errors(code: String): List[(DiagCode, String)] =
    compileCode(ask + code).diagnostics.filter(_.isError).map(d => (d.code, d.message))

  private def accepted(codes: String*): Unit = codes.foreach(c => assertEquals(errors(c), Nil, c))

  private def refused(cases: (String, DiagCode)*): Unit =
    cases.foreach((c, code) => assertEquals(errors(c).map(_._1).distinct, List(code), c))

  private val twice = "fn twice(g: (u64) -> u64) -> u64 = g(g(3))\n"
  private val asks = "(n) -> n.wrappingAdd(Ask.ask())"

  test("Rule E8.5: a parameter's function type without `with` takes any row, which its function then has"):
    accepted(
      twice + "fn f() -> u64 = twice((n) -> n)",
      twice + s"fn f() -> u64 with Ask = twice($asks)",
      twice + "fn f(g: (u64) -> u64) -> u64 = twice(g)",
      "fn all(gs: List of ((u64) -> u64)) -> u64 = gs.fold(0, (a, g) -> g(a))\n" +
        s"fn f() -> u64 with Ask = all([(n) -> n, $asks])"
    )
    refused(
      twice + s"fn f() -> u64 = twice($asks)" -> E080,
      twice + s"fn f() -> u64 with Overflow = twice($asks)" -> E080
    )

  test("Rule E5.5.a: a function type without `with` in a field, a result or an operation has no effects"):
    val box = "data Box:\n    Box(f: (u64) -> u64)\n"
    accepted(
      box + "fn f() -> Box = Box.Box((n) -> n)",
      s"fn make() -> (u64) -> u64 with Ask = $asks",
      "fn compose(f: (A) -> B with E, g: (B) -> C with E) -> (A) -> C with E = (x) -> g(f(x))",
      "fn keep(f: (u64) -> u64 with Ask) -> List of ((u64) -> u64 with Ask) = [f]"
    )
    refused(
      box + s"fn f() -> Box with Ask = Box.Box($asks)" -> E080,
      box + "fn f(g: (u64) -> u64) -> Box = Box.Box(g)" -> E080,
      "fn make() -> ((u64) -> u64) with Ask =\n    let n = Ask.ask()\n    (m) -> m.wrappingAdd(Ask.ask())" -> E080,
      "fn later(f: () -> ()) -> List of (() -> ()) = List.Cons(f, List.Nil)" -> T002,
      "effect Async:\n    fn spawn(f: () -> ()) -> ()\n\nfn run(f: () -> ()) -> () with Async = Async.spawn(f)" -> E080
    )

  test("Rule E8.6: rows are compared inside other types, and fewer effects fit where more are allowed"):
    val needs = "fn needs(gs: List of ((u64) -> u64 with Ask)) -> u64 with Ask = gs.fold(0, (a, g) -> g(a))\n"
    val step = "fn step(s: ((u64) -> u64 with Ask) -> u64 with Ask) -> u64 with Ask = s((n) -> Ask.ask())\n"
    accepted(
      needs + "fn f() -> u64 with Ask = needs([(n) -> n])",
      needs + "fn f(gs: List of ((u64) -> u64 with Ask)) -> u64 with Ask = needs(gs)",
      twice + step + "fn f() -> u64 with Ask = step(twice)",
      step + "fn ap(g: (u64) -> u64 with E) -> u64 with E = g(3)\nfn f() -> u64 with Ask = step(ap)",
      step + "fn pure(g: (u64) -> u64 with Ask) -> u64 = 1\nfn f() -> u64 with Ask = step(pure)"
    )
    val slot = "cap Slot of A:\n    fn put(a: A) -> Self\ndata S of A:\n    S(f: A)\nS satisfies Slot of A:\n" +
      "    fn put(a: A) -> S of A = S.S(a)\nfn plain() -> S of (() -> u64) = S.S(() -> 1)\n" +
      "fn get(s: S of (() -> u64)) -> u64 =\n    match s:\n        S.S(f) => f()\n" +
      "fn feed(s: T is Slot of (() -> u64 with Ask)) -> T = s.put(() -> Ask.ask())\n"
    accepted(slot + "fn f() -> u64 with Ask = get(feed(plain()))")
    val boxed = "data Box of A:\n    Box(take: (A) -> u64)\n"
    refused(
      needs + "fn f(gs: List of ((u64) -> u64)) -> u64 with Ask = needs(gs)" -> T002,
      slot + "fn f() -> u64 = get(feed(plain()))" -> E080,
      slot + "fn h(s: T is Slot of (() -> u64)) -> T = feed(s)" -> T002,
      boxed + "fn f(b: Box of ((u64) -> u64 with Overflow)) -> Box of ((u64) -> u64 with Ask) = b" -> T002,
      "fn f(gs: List of ((u64) -> u64 with Fail of String)) -> u64 = gs.fold(0, (a, g) -> g(a))" -> E080
    )
    val found = compileCode(ask + needs + "fn f(gs: List of ((u64) -> u64)) -> u64 with Ask = needs(gs)").diagnostics
    assert(found.exists(_.suggestion.exists(_.contains("without `with`"))), found)

  test("Rule E8.7: a handler does not serve an effect of a row variable by accident, inside another type `T002`"):
    val all = "fn all(gs: List of (() -> u64), g: () -> u64) -> u64 = gs.fold(g(), (a, f) -> a.wrappingAdd(f()))\n"
    val handled = (gs: String, param: String) =>
      s"${all}fn f($param) -> u64 =\n    handle all($gs, () -> Ask.ask()):\n        Ask.ask() => resume(1)"
    accepted(handled("[g]", "g: () -> u64"))
    List("gs", "gs.map((g) -> () -> g())").foreach(gs => refused(handled(gs, "gs: List of (() -> u64)") -> T002))

  test("Rule E7.8: a function keeps its effect when the handler around it ends, so its type says it"):
    val make = "fn make() -> (() -> u64 with Ask) = () -> Ask.ask()\n"
    accepted(make + "fn f() -> u64 =\n    let g = make()\n    handle g():\n        Ask.ask() => resume(1)")
    val out = "    let g = handle (() -> Ask.ask().wrappingAdd(Ask.ask())):\n        Ask.ask() => resume(1)\n    g()"
    refused(make + "fn f() -> u64 =\n    let g = make()\n    g()" -> E080)
    assert(errors("fn f() -> u64 =\n" + out).exists(_._1 == E080))

  test("Rule E6.4.a: `resume` performs in a function of a clause what its `handle` performs"):
    val gen = "multishot effect Gen:\n    fn gen(n: u64) -> u64\n\ndata Box:\n    Box(f: (u64) -> u64)\n\n" +
      "fn some() -> u64 with Gen = Gen.gen(1)\n\nfn more() -> u64 with Gen + Ask = Gen.gen(Ask.ask())\n\n"
    val clause = "    handle SUBJECT:\n        Gen.gen(n) =>\n            let b = Box.Box((x) -> resume(x))\n"
    def in(subject: String, last: String): String = gen + "fn f() -> u64 with Ask =\n" +
      clause.replace("SUBJECT", subject) + s"            $last"
    accepted(
      in("some()", "(b.f)(n)"),
      gen +
        "fn f() -> u64 with Ask =\n    handle more():\n        Gen.gen(n) =>\n            let k = (x) -> resume(x)\n" +
        "            k(n)",
      gen + "fn f() -> u64 with Ask =\n    handle more():\n        Gen.gen(n) => handle resume(n):\n" +
        "            Ask.ask() => resume(2)"
    )
    refused(
      in("more()", "(b.f)(n)") -> E080,
      in("some()", "(b.f)(Ask.ask())") -> E080,
      in("some()", "(b.f)(n)") + "\n        return(v) => v.wrappingAdd(Ask.ask())" -> E080
    )
