package fixed.parsing

import fixed.ast.Tree
import fixed.util.{Reporter, SourceFile}

/** Shared parse helpers for the parser suites. */
trait ParserTestSupport:

  protected def parse(input: String): (Tree, Reporter) =
    val src = SourceFile.fromString("<test>", input)
    val rep = new Reporter(src)
    val tree = Parser.parse(src, rep)
    (tree, rep)

  protected def parseFile(path: String): (Tree, Reporter) =
    val src = SourceFile.fromPath(path)
    val rep = new Reporter(src)
    val tree = Parser.parse(src, rep)
    (tree, rep)
