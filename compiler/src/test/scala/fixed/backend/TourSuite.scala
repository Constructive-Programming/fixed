package fixed.backend

import java.nio.file.{Files, Path}

import fixed.driver.{CompilationUnit, Compiler}
import fixed.source.SourceFile

/** The programs of the site's tour (`site/docs/tour.md`). Each `fixed` block is followed by a `text` block: what the
  * program prints, or the error that refuses it.
  */
class TourSuite extends munit.FunSuite, EmitHarness:

  private val block = "(?s)```fixed\n(.*?)```\n(.*?)(?=```fixed|\\z)".r
  private val shown = "(?s)```text\n(.*?)```".r.unanchored

  block.findAllMatchIn(Files.readString(Path.of("site", "docs", "tour.md"))).zipWithIndex.foreach { (m, i) =>
    val source = m.group(1)
    test(s"tour program ${i + 1}: ${source.linesIterator.filter(_.nonEmpty).drop(1).next()}"):
      val expected = m.group(2) match
        case shown(text) => text
        case _           => fail("no `text` block follows the program")
      if !expected.startsWith("error[") then
        val _ = check(s"tour${i + 1}", source, expected)
      else
        val unit = Compiler.compile(CompilationUnit(SourceFile.fromString(s"tour${i + 1}.fixed", source)))
        val errors = unit.diagnostics.filter(_.isError).map(d => s"error[${d.code}]: ${d.message}\n")
        assertEquals(errors.mkString, expected)
  }
