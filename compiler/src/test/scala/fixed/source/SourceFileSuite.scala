package fixed.source

import fixed.diagnostics.{DiagCode, Diagnostic, Reporter, Severity}
import munit.FunSuite

class SourceFileSuite extends FunSuite:

  test("lineColumn maps offsets across lines, including line starts and EOF"):
    val sf = SourceFile("t", "ab\ncd\n\nx")
    assertEquals(sf.lineOffsets, IndexedSeq(0, 3, 6, 7, 9))
    assertEquals(sf.lineColumn(0), (1, 1))

    /** the '\n' itself */
    assertEquals(sf.lineColumn(2), (1, 3))
    assertEquals(sf.lineColumn(3), (2, 1))

    /** empty line */
    assertEquals(sf.lineColumn(6), (3, 1))

    /** EOF */
    assertEquals(sf.lineColumn(8), (4, 2))
    assertEquals(SourceFile("e", "").lineColumn(0), (1, 1))

  test("a diagnostic whose span is in a library file is formatted at that file's line and column"):
    val library = SourceFile("lib", "x\nyz\n", library = true)
    val unit = Reporter(SourceFile("t", "abcdefgh"))
    assertEquals(
      unit.format(Diagnostic(Severity.Error, DiagCode.B005, Span(3, 4, Some(library)), "m")),
      "lib:2:2: error[B005]: m"
    )
    assertEquals(unit.format(Diagnostic(Severity.Error, DiagCode.B005, Span(3, 4), "m")), "t:1:4: error[B005]: m")
    assertEquals(unit.format(Diagnostic(Severity.Error, DiagCode.B005, Span(40, 41), "m")), "t: error[B005]: m")

  test("a file is read as UTF-8; bytes that are not UTF-8 are one E004 each, where they stand"):
    val dir = java.nio.file.Files.createDirectories(java.nio.file.Path.of("target", "source-tests"))
    val path = dir.resolve("bytes.fixed")
    val bytes = "fn f() -> String = \"é\u0000\"\nfn \u0000() -> u64 = 0\n".getBytes("UTF-8").map(b =>
      if b == 0 then 0xff.toByte else b
    )
    val _ = java.nio.file.Files.write(path, bytes)
    val sf = SourceFile.fromPath(path.toString)
    assertEquals(sf.content, "fn f() -> String = \"é�\"\nfn �() -> u64 = 0\n")
    val diags = fixed.parsing.Parser.parse(sf).diagnostics.filter(_.code.toString.startsWith("E"))
    assertEquals(
      diags.map(d => (d.code, sf.lineColumn(d.span.start))),
      List((DiagCode.E004, (1, 22)), (DiagCode.E004, (2, 4)))
    )
