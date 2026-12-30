package fixed.parsing
import fixed.ast.{Tree, Trees}
import fixed.diagnostics.DiagCode
import fixed.source.SourceFile
import munit.FunSuite

/** Shared parse helpers for the parser suites. */
trait ParserTestSupport:
  this: FunSuite =>

  /** `input` parsed without a caller Reporter. */
  protected def parseResult(input: String): ParseResult = Parser.parse(SourceFile.fromString("<test>", input))

  /** `input` parsed, after asserting it has no diagnostics at all. */
  protected def parseClean(input: String): ParseResult =
    val pr = parseResult(input)
    assertEquals(pr.diagnostics, Nil)
    pr

  /** Each error of `pr` as its code and start offset. */
  protected def errorsAt(pr: ParseResult): List[(DiagCode, Int)] =
    pr.diagnostics.filter(_.isError).map(d => (d.code, d.span.start))

  /** The top-level items of `pr`. */
  protected def topItems(pr: ParseResult): List[Tree] = pr.tree match
    case Trees.CompilationUnit(items, _) => items
    case other                           => fail(s"expected CompilationUnit, got $other")

  /** The only top-level item of `pr`. */
  protected def single(pr: ParseResult): Tree = topItems(pr) match
    case List(item) => item
    case other      => fail(s"expected one item, got $other")

  /** The body of the only item of `pr`, a function. */
  protected def onlyFnBody(pr: ParseResult): Tree = single(pr) match
    case Trees.FnDecl(_, _, _, _, _, Some(body), _) => body
    case other                                      => fail(s"expected one FnDecl with a body, got $other")

  /** Matches an integer literal by its value: `case IntValue(0) =>`. */
  protected object IntValue:
    def unapply(t: Tree): Option[Int] = t match
      case Trees.IntLit(v, _) if v.isValidInt => Some(v.toInt)
      case _                                  => None
