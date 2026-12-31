package fixed.parsing

import fixed.ast.Tree
import fixed.ast.Trees.*
import fixed.diagnostics.{DiagCode, Reporter}
import fixed.source.SourceFile

/** Interpolated string literals: what each stands for (`spec/stdlib.md` Rule S4.10.b) and where one ends. */
class InterpolationSuite extends munit.FunSuite:

  private def parsed(code: String): (Tree, List[DiagCode]) =
    val source = SourceFile.fromString("<test>", code)
    val reporter = Reporter(source)
    (Parser.parseExpr(source, reporter), reporter.diagnostics.map(_.code).toList)

  /** The texts and the sources of the holes of `trace` before the literal `code`. */
  private def pieces(code: String): (List[String], List[String]) =
    val whole = s"trace$code"
    parsed(whole) match
      case (Apply(_, List(m: Interpolated), _), Nil) =>
        (m.texts, m.args.map(a => whole.substring(a.span.start, a.span.end)))
      case other => fail(s"$code: $other")

  test("texts and holes"):
    List(
      """"plain"""" -> (List("plain"), Nil),
      """"$a"""" -> (List("", ""), List("a")),
      """"$a$b_1 c"""" -> (List("", "", " c"), List("a", "b_1")),
      """"$a.b $self"""" -> (List("", ".b ", ""), List("a", "self")),
      """"${a.b(1)} {x} $$"""" -> (List("", " {x} $"), List("a.b(1)")),
      """"\t${ if a: "}" else: f('}') }\""""" -> (List("\t", "\""), List("""if a: "}" else: f('}')""")),
      """"$${a}"""" -> (List("${a}"), Nil),
      """"<${s"[${s"$b"}]"}>"""" -> (List("<", ">"), List("""s"[${s"$b"}]"""")),
      """"${"a\"b"}"""" -> (List("", ""), List(""""a\"b""""))
    ).foreach { case (code, expected) =>
      assertEquals(pieces(code), expected, code)
    }

  test("a raw text keeps its escapes"):
    List(
      """raw"C:\new\$$"""" -> """C:\new\$""",
      """raw"\"\\"""" -> """\"\\"""
    ).foreach { (code, text) =>
      parsed(code) match
        case (StringLit(t, _), Nil) => assertEquals(t, text)
        case other                  => fail(s"$code: $other")
    }

  test("a program's own prefix gets each piece in order"):
    def calls(t: Tree): List[(String, Int)] =
      t match
        case MethodCall(of, name, args, _) => calls(of) :+ (name -> args.toList.flatten.size)
        case Apply(Ident(name, _), Nil, _) => List(name -> 0)
        case other                         => fail(s"$other")
    val (tree, codes) = parsed("""sql"a $x${y} b"""")
    assertEquals(codes, Nil)
    assertEquals(calls(tree), List("sql" -> 0, "text" -> 1, "value" -> 1, "value" -> 1, "text" -> 1, "done" -> 0))

  test("what is no interpolation"):
    List(
      """s"a $ b"""" -> DiagCode.E006,
      """s"$A"""" -> DiagCode.E006,
      """s"\q"""" -> DiagCode.E006,
      """s"abc""" -> DiagCode.E007,
      """s"${a"""" -> DiagCode.E007,
      "s\"${a\n}\"" -> DiagCode.E007,
      """s"${a b}"""" -> DiagCode.P006,
      """f"50% $n"""" -> DiagCode.E006,
      """f"$n%"""" -> DiagCode.E006,
      """f"$n%y"""" -> DiagCode.E006,
      """f"$n%0d"""" -> DiagCode.E006,
      """f"$n%.2d"""" -> DiagCode.E006,
      """f"$n%05s"""" -> DiagCode.E006
    ).foreach((code, expected) => assertEquals(parsed(code)._2.take(1), List(expected), code))
    assert(parsed("""s"${}"""")._2.nonEmpty)
    assert(parsed("Sql\"a\"")._1 != parsed("sql\"a\"")._1)
