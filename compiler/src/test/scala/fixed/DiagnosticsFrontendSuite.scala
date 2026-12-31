package fixed

import fixed.ast.Trees
import fixed.diagnostics.DiagCode
import fixed.parsing.Parser
import fixed.prover.PropStatus
import fixed.source.SourceFile

/** Parsing, typing and prover treatment of `unreachable`'s message and the two diagnostic sinks
  * (`spec/diagnostics.md` Rules DG3.1, DG3.2; `spec/type_system.md` §5.6).
  */
class DiagnosticsFrontendSuite extends munit.FunSuite:

  private def parse(code: String) =
    Parser.parse(SourceFile.fromString("<test>", code))

  private def errors(code: String) = compileCode(code).diagnostics.filter(_.isError)

  test("unreachable accepts a bare form or one string literal, and rejects empty or other arguments"):
    List("fn f() -> ! = unreachable()\n", "fn f() -> ! = unreachable(123, false)\n").foreach { code =>
      val result = parse(code)
      assert(result.hasErrors, code)
      assert(result.diagnostics.exists(_.code == DiagCode.P006), result.diagnostics)
    }
    val good = parse(
      "fn f() -> ! = unreachable\nfn g() -> ! = unreachable(\"custom marker\")\nfn h() -> ! = unreachable\"x = $x\"\n"
    )
    assert(!good.hasErrors, good.diagnostics)
    val messages = (good.tree match
      case Trees.CompilationUnit(items, _) => items
      case _                               => Nil
    ).collect { case Trees.FnDecl(_, _, _, _, _, Some(u: Trees.Unreachable), _) =>
      u.message.map(m => (m.texts, m.args.size))
    }
    assertEquals(messages, List(None, Some((List("custom marker"), 0)), Some((List("x = ", ""), 1))))

  test("inspect is unbounded and returns its argument's type; it and trace are not effects"):
    val code =
      """data P(x: i64, y: i64)
        |
        |fn id(t: T) -> T = inspect(t)
        |
        |fn main() -> () =
        |    let p = P.P(1, 2)
        |    let q = id(p)
        |    trace"p = $q, y = ${q.y}"
        |    ()
        |""".stripMargin
    assertEquals(errors(code), Nil)

  test("trace takes only a string literal and its interpolation resolves names and field paths"):
    val nonLiteral = "fn main() -> () =\n    let s = \"x\"\n    trace(s)\n"
    assert(errors(nonLiteral).exists(_.code == DiagCode.T002), errors(nonLiteral))
    val piped = "fn main() -> () =\n    let s = \"x\"\n    s |> trace\n"
    assert(errors(piped).exists(_.code == DiagCode.T002), errors(piped))
    val unknownName = "fn main() -> () =\n    trace\"$missing\"\n"
    assert(errors(unknownName).exists(_.code == DiagCode.T001), errors(unknownName))
    val unknownField = "data P(x: i64)\nfn main() -> () =\n    let p = P.P(1)\n    trace\"${p.nope}\"\n"
    assert(errors(unknownField).exists(_.code == DiagCode.T001), errors(unknownField))
    val unreachableUnknown = "fn main() -> () =\n    unreachable\"$missing\"\n"
    assert(errors(unreachableUnknown).exists(_.code == DiagCode.T001), errors(unreachableUnknown))

  test("a program's own inspect and trace hide the prelude's with W060, and get no sink typing or lowering"):
    val code =
      """fn inspect(x: i64) -> i64 = x
        |fn trace(s: String) -> i64 = 7
        |fn main() -> () =
        |    let y = inspect(4)
        |    let z = trace("literal {not a path}")
        |    ()
        |""".stripMargin
    val unit = compileCode(code)
    val warnings = unit.diagnostics.filter(_.code == DiagCode.W060).map(_.message)
    assertEquals(warnings.size, 2)
    assert(warnings.exists(_.contains("`inspect`")), warnings)
    assert(warnings.exists(_.contains("`trace`")), warnings)
    assertEquals(unit.diagnostics.filter(_.isError), Nil)
    val literal = "fn trace(s: String) -> i64 = 7\nfn main() -> () =\n    let y = trace\"a $y\"\n    ()\n"
    assert(
      errors(literal.replace("$y", "${1 + 1}")).exists(_.message.contains("a `trace` of its own")),
      errors(literal)
    )

  test("the static prover reads inspect(e) as e and a trace statement as absent (OQ-DG3)"):
    val code =
      """data D:
        |    D(x: i64)
        |
        |    prop p: forall (d: Self) ->
        |        trace("checking")
        |        inspect(d.x) == d.x
        |
        |fn main() -> () = ()
        |""".stripMargin
    val unit = compileCode(code)
    assertEquals(unit.diagnostics.filter(_.isError), Nil)
    val prop = unit.props.find(_.name == "D.p").getOrElse(fail(s"no D.p in ${unit.props.map(_.name)}"))
    assertEquals(prop.status, PropStatus.Proved)
