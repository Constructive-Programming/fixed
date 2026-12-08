package fixed.typer

import fixed.util.DiagCode

/** Patterns in a `let` (`spec/pattern_matching.md` Rules M4.2, M4.3): a refutable one is `E090`, before the
  * backend; an irrefutable one binds without a test. `modes/let_patterns` runs the irrefutable forms.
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
