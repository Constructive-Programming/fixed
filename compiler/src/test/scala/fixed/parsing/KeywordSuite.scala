package fixed.parsing

import java.nio.file.{Files, Path}

import fixed.util.DiagCode
import munit.FunSuite

/** One keyword list (the owner's decision of 2026-12-16, "point 4: A"): the scanner reserves exactly the words of the
  * `KEYWORDS` comment of `spec/syntax_grammar.ebnf`, and `using`, reserved before satisfaction choice is built, is
  * refused as a name and answered with `P099` where the grammar gives it a place.
  */
class KeywordSuite extends FunSuite with ParserTestSupport:

  private def codes(src: String): List[DiagCode] = parseResult(src).diagnostics.map(_.code).toList

  test("the scanner's keywords are the grammar's KEYWORDS list"):
    val grammar = Files.readString(Path.of("spec", "syntax_grammar.ebnf"))
    val start = grammar.indexOf("(* KEYWORDS:") + "(* KEYWORDS:".length
    val listed = grammar.substring(start, grammar.indexOf("*)", start)).split("\\s+").filter(_.nonEmpty).toSet
    assertEquals(Tokens.keywords.keySet, listed)

  test("using, par, Part and self are refused as names"):
    List("using", "par", "Part", "self").foreach { w =>
      assertEquals(codes(s"fn main() -> () =\n    let $w = 1\n    ()\n").take(1), List(DiagCode.P010), w)
      assertEquals(codes(s"fn f($w: u64) -> u64 = 0\n").take(1), List(DiagCode.P001), w)
    }

  test("`par` before a call is P099, not built, and the call is read as without it"):
    List("f(g(1), h(2))", "(g(1), h(2))", "[g(1), h(2)]", "g(1).f(h(2))", "((a, b) -> a)(g(1), h(2))").foreach { e =>
      val ds = parseResult(s"fn main() -> u64 = par $e\n").diagnostics.toList
      assertEquals(ds.map(_.code), List(DiagCode.P099), e)
    }

  test("each place the grammar gives `using` is P099, satisfaction choice not built, and nothing else"):
    val places = List(
      "using ByAmount, Other\n",
      "fn f(xs: u64) -> u64 = g(xs) using ByAmount\n",
      "fn f(xs: u64) -> u64 = g(xs) using (A, B)\n",
      "fn f(xs: List of u64 using ByAmount) -> u64 = 0\n"
    )
    places.foreach { src =>
      val ds = parseResult(src).diagnostics.toList
      assertEquals(ds.map(_.code), List(DiagCode.P099), src)
      assert(ds.head.message.startsWith("`using` (choosing a satisfaction"), ds)
    }
