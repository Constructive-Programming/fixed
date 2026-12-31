package fixed.parsing

import scala.util.matching.Regex

import fixed.diagnostics.Reporter
import fixed.source.SourceFile
import munit.FunSuite

/** Phase 2.1 M4 — trivia retention.
  *
  * Validates that line comments and blank lines are captured in the
  * `TriviaTable` and keyed on the start offset of the next real token.
  */
class TriviaSuite extends FunSuite with ParserTestSupport:

  test("leading line comment is recorded against the first real token"):
    val src = """// header
                |use Foo
                |""".stripMargin
    val pr = parseResult(src)
    val firstTokenStart = src.indexOf("use")
    val leading = pr.trivia.leadingFor(firstTokenStart)
    assertEquals(leading.size, 1)
    leading.head match
      case Trivia.LineComment(_, text) => assertEquals(text, "// header")
      case other                       => fail(s"expected LineComment, got $other")

  test("blank line between two decls is recorded against the second decl"):
    val src = """fn a() -> u64 = 1
                |
                |fn b() -> u64 = 2
                |""".stripMargin
    val pr = parseResult(src)
    val fnBStart = src.indexOf("fn b")
    val leading = pr.trivia.leadingFor(fnBStart)
    val blanks = leading.collect { case b: Trivia.BlankLines => b }
    assertEquals(blanks.size, 1, s"expected one BlankLines event, got $leading")
    assertEquals(blanks.head.count, 1, "one blank line between the two fns")

  test("comment + blank line + comment all attach to the next real token"):
    val src = """// first
                |// second
                |
                |// third
                |fn a() -> u64 = 1
                |""".stripMargin
    val pr = parseResult(src)
    val fnStart = src.indexOf("fn a")
    val leading = pr.trivia.leadingFor(fnStart)
    val comments = leading.collect { case c: Trivia.LineComment => c.text }
    val blanks = leading.collect { case b: Trivia.BlankLines => b }
    assertEquals(comments, List("// first", "// second", "// third"))
    assertEquals(blanks.size, 1, s"expected one blank-lines event, got $leading")

  test("a comment before a `.method` continuation line attaches to the `.`"):
    val src = """fn f(s: String) -> String =
                |    s
                |        // a chained call
                |        .concat("x")
                |""".stripMargin
    val pr = parseResult(src)
    val comments = pr.trivia.leadingFor(src.indexOf(".concat")).collect { case c: Trivia.LineComment => c.text }
    assertEquals(comments, List("// a chained call"))

  test("source with no comments and no blank lines yields an empty table"):
    val pr = parseResult("fn id(x: u64) -> u64 = x\n")
    assert(pr.trivia.isEmpty)

  test("trivia table captures every // comment in every example file"):
    val files = examplePaths()
    assume(files.nonEmpty, "examples/ not found — run from repo root")
    val LineCommentRe: Regex = """//[^\n]*""".r
    val counts = files.map { path =>
      val src = SourceFile.fromPath(path)
      val sourceComments = LineCommentRe.findAllIn(src.content).toList
      val capturedComments =
        Parser.parse(src).trivia.all.flatMap(_._2).collect { case c: Trivia.LineComment => c.text }.toList

      /** Counts per file; text equality is asserted on the hand-made inputs above. */
      assertEquals(
        capturedComments.size,
        sourceComments.size,
        s"$path: comment count mismatch (source $sourceComments vs captured $capturedComments)"
      )
      sourceComments.size
    }

    /** The corpus has comments to capture, so the per-file check is not vacuous. */
    assert(counts.sum > 0)

  test("trivia table captures every blank-line run in every example file"):
    val files = examplePaths()
    assume(files.nonEmpty, "examples/ not found — run from repo root")
    val BlankRunRe: Regex = """\n{2,}""".r
    for path <- files do
      val src = SourceFile.fromPath(path)
      val pr = Parser.parse(src)
      val sourceRuns = BlankRunRe.findAllMatchIn(src.content).toList
      val capturedRuns =
        pr.trivia.all.flatMap(_._2).collect { case b: Trivia.BlankLines => b }.toList
      assertEquals(
        capturedRuns.size,
        sourceRuns.size,
        s"$path: blank-run count mismatch (source ${sourceRuns.size} vs captured ${capturedRuns.size})"
      )

  test("the tokens and the captured comments cover every non-blank character of every example"):
    val files = examplePaths()
    assume(files.nonEmpty, "examples/ not found — run from repo root")
    for path <- files do
      val src = SourceFile.fromPath(path)
      val scanner = new Scanner(src, new Reporter(src))
      val comments = scanner.triviaTable.all.flatMap(_._2).collect { case c: Trivia.LineComment => c.span }
      val uncovered = new StringBuilder(src.content)
      (scanner.tokenize().map(_.span) ++ comments).foreach(sp =>
        (sp.start until sp.end).foreach(uncovered.setCharAt(_, ' '))
      )
      assert(
        uncovered.forall(_.isWhitespace),
        s"$path: text in no token and no comment: ${uncovered.toString.trim.take(80)}"
      )

  private def examplePaths(): List[String] =
    val dir = new java.io.File("examples")
    if !dir.isDirectory then Nil
    else
      dir.listFiles().toList
        .filter(f => f.isFile && f.getName.endsWith(".fixed"))
        .map(_.getPath)
        .sorted

end TriviaSuite
