package fixed.parsing

import fixed.diagnostics.Reporter
import fixed.source.SourceFile
import munit.FunSuite

class TokenSuite extends FunSuite:

  test("each keyword spelling scans to the kind named after it (`self` is KwSelfLower)"):
    Tokens.keywords.keys.foreach { word =>
      val src = SourceFile.fromString("<test>", word)
      val expected = if word == "self" then "KwSelfLower" else "Kw" + word.capitalize
      assertEquals(new Scanner(src, new Reporter(src)).tokenize().head.kind.toString, expected, word)
    }
    assertEquals(Tokens.keywords.size, TokenKind.values.count(_.toString.startsWith("Kw")))
