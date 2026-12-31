package fixed.typer

import fixed.diagnostics.DiagCode

/** Patterns in a `let` (`spec/pattern_matching.md` Rules M4.2, M4.3), a handler clause and a do-bind (Rule M10.1): a
  * refutable one is `E090`, before the backend; an irrefutable one binds without a test. `modes/let_patterns` and
  * `modes/clause_patterns` run the irrefutable forms.
  */
class LetPatternSuite extends munit.FunSuite:

  private val decls = "data Mb:\n    No\n    Yes(v: u64)\n\ndata P(m: Mb, n: u64)\n\n"

  private def refused(body: String): List[(DiagCode, Int, String)] =
    val src = decls + body + "fn main() -> () = ()\n"
    fixed.compileCode(src).diagnostics.map(d => (d.code, d.span.start - src.indexOf("let ") - 4, d.message))

  private def e090(missing: String, literal: String = "") =
    val why = if literal.isEmpty then "" else s", as its literal $literal matches one value only"
    List((DiagCode.E090, 0, s"refutable pattern in let binding: it does not match $missing$why; use `match`"))

  test("Rule M4.3: a variant of several, a literal, and either nested in a tuple or a struct pattern are E090"):
    assertEquals(refused("fn f(p: (Mb, u64)) -> u64 =\n    let (Mb.Yes(v), _) = p\n    v\n"), e090("(Mb.No, _)"))
    assertEquals(refused("fn f(m: Mb) -> u64 =\n    let Mb.Yes(v) = m\n    v\n"), e090("Mb.No"))
    assertEquals(refused("fn f(p: (u64, u64)) -> u64 =\n    let (x, 0) = p\n    x\n"), e090("(_, _)", "0"))
    assertEquals(refused("fn f(p: P) -> u64 =\n    let P { m: Mb.No, n } = p\n    n\n"), e090("P.P(Mb.Yes(_), _)"))
    assertEquals(refused("fn f(b: bool) -> u64 =\n    let true = b\n    1\n"), e090("false", "true"))

  test("Rule M4.3: a variant pattern on a value typed by bounds is E090 where the type it names has two variants"):
    assertEquals(refused("fn f(s: String) -> i8 =\n    let Parsed.Ok(v) = i8.parse(s)\n    v\n"), e090("Parsed.Err(_)"))

  test("Rule M4.2: a binder, `_`, a tuple of them, a struct pattern and a one-variant type's variant are irrefutable"):
    val body = "data W:\n    W(a: u64, b: (u64, bool))\n\nfn f(p: (W, P)) -> u64 =\n" +
      "    let (W.W(a, (_, _)), P { m, n }) = p\n    let _ = m\n    a + n\n"
    assertEquals(refused(body).map(_._1).filter(_ == DiagCode.E090), Nil)

  test("Rule M4.3: a pattern the typer refuses is not also E090; `let () = ()` is irrefutable"):
    assertEquals(refused("fn f(p: P) -> u64 =\n    let P { q: Mb.No, .. } = p\n    1\n").map(_._1), List(DiagCode.T001))
    assertEquals(refused("fn f() -> u64 =\n    let () = ()\n    1\n"), Nil)

  test("Rule M10.1: a refutable pattern in an operation clause, a return clause or a do-bind is E090 there"):
    val src = decls + "fn thrower(m: Mb) -> u64 with Fail of Mb = Fail.fail(m)\n\n" +
      "fn op(m: Mb) -> u64 =\n    handle thrower(m):\n        Fail.fail(Mb.Yes(a)) => a\n        return(v) => v\n\n" +
      "fn ret(m: Mb) -> u64 =\n    handle thrower(m):\n        Fail.fail(_) => 0\n        return(7) => 1\n\n" +
      "fn bind(m: Mb) -> is Optional of u64 =\n    do:\n        Mb.Yes(a) <- Optional.some(m)\n        Optional.some(a)\n\n" +
      "fn main() -> () = ()\n"
    val at = (p: String) => src.indexOf(p)
    val e090 = (p: String, where: String, missing: String) =>
      (DiagCode.E090, at(p), s"refutable pattern in $where: it does not match $missing; use `match`")
    assertEquals(
      fixed.compileCode(src).diagnostics.map(d => (d.code, d.span.start, d.message)),
      List(
        e090("Mb.Yes(a)) =>", "a handler clause", "Mb.No"),
        e090("7) => 1", "a `return` clause", "_, as its literal 7 matches one value only"),
        e090("Mb.Yes(a) <-", "a bind", "Mb.No")
      )
    )
    val unknown =
      src.replace("Fail.fail(Mb.Yes(a))", "Fail.fail(Mb.Nope(a))").replace("<- Optional.some(m)", "<- nowhere")
    val codes = fixed.compileCode(unknown).diagnostics.map(_.code)
    assertEquals(
      codes.filter(_ == DiagCode.E090),
      List(DiagCode.E090),
      "only the return clause's: no E090 after a T001"
    )

  test("Rule M3.6.c: a struct pattern that names a field twice is E099, once, in match, let, clause and bind alike"):
    val one = "use std.io.Console\n\ndata One:\n    One(a: u64, t: u64)\n\n"
    val main = (body: String) => one + "fn main() -> () with Console =\n    let o = One.One(3, 4)\n" + body
    val shown = (pat: String, more: String) =>
      main(s"    Console.printLine(match o:\n        $pat => $more)\n")
    val probes = List(
      shown("One { a: _, a: x, t: _ }", "x.show()"),
      shown("One { a: 3, a: x, t: _ }", "x.show()\n        _ => \"no\""),
      shown("One { a: x, a: _, t: _ }", "x.show()"),
      main("    let One { a: _, a: x, t: _ } = o\n    Console.printLine(x.show())\n"),
      shown("One { a: 1, a: 3, t: _ }", "\"both\"\n        _ => \"no\""),
      shown("One { a: x, a: y, t: _ }", "x.show()"),
      shown("One { a: 3, a: 1, t: _ }", "\"both\"\n        _ => \"no\""),
      one + "fn thrower(o: One) -> u64 with Fail of One = Fail.fail(o)\n\n" +
        "fn op(o: One) -> u64 =\n    handle thrower(o):\n        Fail.fail(One { a: x, a: _, t: _ }) => x\n" +
        "        return(v) => v\n\nfn main() -> () = ()\n",
      one + "fn bind(o: One) -> is Optional of u64 =\n    do:\n        One { a: x, a: _, t: _ } <- Optional.some(o)\n" +
        "        Optional.some(x)\n\nfn main() -> () = ()\n"
    )
    probes.foreach { src =>
      val at = src.indexOf(", a: ") + 2
      assertEquals(
        fixed.compileCode(src).diagnostics.map(d => (d.code, d.span.start, d.message)),
        List((DiagCode.E099, at + 3, "field a is named twice in a pattern of One")),
        src
      )
    }
    val thrice = shown("One { a: x, a: _, a: _, t: _ }", "x.show()")
    assertEquals(fixed.compileCode(thrice).diagnostics.map(_.code), List(DiagCode.E099), "one per name")
    val unknown = shown("One { z: _, z: _, .. }", "\"z\"")
    assertEquals(fixed.compileCode(unknown).diagnostics.map(_.code), List(DiagCode.T001, DiagCode.T001))
    val once = shown("One { a: x, t: _ }", "x.show()")
    assertEquals(fixed.compileCode(once).diagnostics, Nil)
