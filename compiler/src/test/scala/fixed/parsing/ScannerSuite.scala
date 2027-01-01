package fixed.parsing

import fixed.diagnostics.{DiagCode, Reporter}
import fixed.source.{SourceFile, Span}
import munit.FunSuite

class ScannerSuite extends FunSuite:

  private def scan(input: String): (Seq[Token], Reporter) =
    val src = SourceFile.fromString("<test>", input)
    val rep = new Reporter(src)
    val toks = new Scanner(src, rep).tokenize()
    (toks, rep)

  private def kinds(input: String): Seq[TokenKind] =
    scan(input)._1.map(_.kind)

  /** The diagnostics of scanning `input`: code, span and message. */
  private def diagnostics(input: String): Seq[(DiagCode, Span, String)] =
    scan(input)._2.diagnostics.map(d => (d.code, d.span, d.message))

  test("empty input yields just EOF"):
    assertEquals(kinds(""), Seq(TokenKind.Eof))

  test("single keyword"):
    assertEquals(kinds("fn"), Seq(TokenKind.KwFn, TokenKind.Eof))

  test("ident vs keyword distinction"):
    val ks = kinds("fn foo bar")
    assertEquals(ks, Seq(TokenKind.KwFn, TokenKind.LowerIdent, TokenKind.LowerIdent, TokenKind.Eof))

  test("Self vs self"):
    val ks = kinds("Self self")
    assertEquals(ks, Seq(TokenKind.KwSelf, TokenKind.KwSelfLower, TokenKind.Eof))

  test("Part as a keyword"):
    val ks = kinds("Part Other")
    assertEquals(ks, Seq(TokenKind.KwPart, TokenKind.UpperIdent, TokenKind.Eof))

  test("simple punctuation"):
    val ks = kinds("( ) [ ] { } @ , : ;")
    assertEquals(
      ks,
      Seq(
        TokenKind.LParen,
        TokenKind.RParen,
        TokenKind.LBracket,
        TokenKind.RBracket,
        TokenKind.LBrace,
        TokenKind.RBrace,
        TokenKind.At,
        TokenKind.Comma,
        TokenKind.Colon,
        TokenKind.Semicolon,
        TokenKind.Eof
      )
    )

  test("multi-char operators"):
    val ks = kinds("-> => == != <= >= |> && || <-")
    assertEquals(
      ks,
      Seq(
        TokenKind.Arrow,
        TokenKind.FatArrow,
        TokenKind.EqEq,
        TokenKind.Neq,
        TokenKind.Le,
        TokenKind.Ge,
        TokenKind.PipeForward,
        TokenKind.AndAnd,
        TokenKind.OrOr,
        TokenKind.BackArrow,
        TokenKind.Eof
      )
    )

  test("a two-char operator spans both characters"):
    val (toks, _) = scan("a->b")
    assertEquals(
      toks.map(t => (t.kind, t.span)).take(3),
      Seq(
        (TokenKind.LowerIdent, Span(0, 1)),
        (TokenKind.Arrow, Span(1, 3)),
        (TokenKind.LowerIdent, Span(3, 4))
      )
    )

  test("single-char operators"):
    val ks = kinds("+ - * / % < > = . | !")
    assertEquals(
      ks,
      Seq(
        TokenKind.Plus,
        TokenKind.Minus,
        TokenKind.Star,
        TokenKind.Slash,
        TokenKind.Percent,
        TokenKind.Lt,
        TokenKind.Gt,
        TokenKind.Eq,
        TokenKind.Dot,
        TokenKind.Pipe,
        TokenKind.Bang,
        TokenKind.Eof
      )
    )

  test("lower vs upper ident"):
    val (toks, _) = scan("foo Bar baz_42 _under")
    assertEquals(
      toks.map(_.kind),
      Seq(
        TokenKind.LowerIdent,
        TokenKind.UpperIdent,
        TokenKind.LowerIdent,
        TokenKind.LowerIdent,
        TokenKind.Eof
      )
    )
    assertEquals(toks.take(4).map(_.lexeme), Seq("foo", "Bar", "baz_42", "_under"))

  test("`_` not followed by a letter or `_` is Underscore"):
    assertEquals(
      kinds("_ _1 __x _"),
      Seq(
        TokenKind.Underscore,
        TokenKind.Underscore,
        TokenKind.IntLit,
        TokenKind.LowerIdent,
        TokenKind.Underscore,
        TokenKind.Eof
      )
    )

  test("integer literal"):
    val (toks, _) = scan("42 0 1024")
    assertEquals(toks.take(3).map(_.kind), Seq(TokenKind.IntLit, TokenKind.IntLit, TokenKind.IntLit))
    assertEquals(toks.take(3).map(_.lexeme), Seq("42", "0", "1024"))

  test("float literal"):
    val (toks, _) = scan("3.14 0.0")
    assertEquals(toks.take(2).map(_.kind), Seq(TokenKind.FloatLit, TokenKind.FloatLit))
    assertEquals(toks.take(2).map(_.lexeme), Seq("3.14", "0.0"))

  test("an exponent makes a float literal, with or without a fraction, where a digit follows it"):
    val (toks, _) = scan("1e21 2.5E-3 6.02e+23 0e0")
    assertEquals(
      toks.take(4).map(t => t.kind -> t.lexeme),
      List("1e21", "2.5E-3", "6.02e+23", "0e0").map(TokenKind.FloatLit -> _)
    )
    List("2e", "2e+", "2e-x", "2else", "2.5e").foreach(source =>
      assertEquals(scan(source)._1.head.lexeme, source.takeWhile(c => c.isDigit || c == '.'), source)
    )

  test("integer-dot-method (no float)"):
    /** `5.foo` should NOT lex as a float; it's `5`, `.`, `foo`. */
    val ks = kinds("5.foo")
    assertEquals(ks, Seq(TokenKind.IntLit, TokenKind.Dot, TokenKind.LowerIdent, TokenKind.Eof))

  test("an integer before a `.` at the end of input stays an integer"):
    assertEquals(kinds("5."), Seq(TokenKind.IntLit, TokenKind.Dot, TokenKind.Eof))

  test("string literal"):
    val (toks, _) = scan(""""hello"""")
    assertEquals(toks.head.kind, TokenKind.StringLit)
    assertEquals(toks.head.lexeme, "hello")

  test("string literal with escapes"):
    val (toks, rep) = scan(""""a\nb\tc\\d\"e\'f\rg"""")
    assertEquals(toks.head.kind, TokenKind.StringLit)
    assertEquals(toks.head.lexeme, "a\nb\tc\\d\"e'f\rg")
    assertEquals(rep.errorCount, 0)

  test("an unknown escape is E006 over the escape, and keeps the escaped character"):
    val (toks, _) = scan(""""a\qb"""")
    assertEquals(toks.head.lexeme, "aqb")
    assertEquals(diagnostics(""""a\qb""""), Seq((DiagCode.E006, Span(2, 4), "unknown escape sequence `\\q`")))

  test("char literal"):
    val (toks, _) = scan("'x'")
    assertEquals(toks.head.kind, TokenKind.CharLit)
    assertEquals(toks.head.lexeme, "x")

  test("bool tokens are keywords"):
    val ks = kinds("true false")
    assertEquals(ks, Seq(TokenKind.KwTrue, TokenKind.KwFalse, TokenKind.Eof))

  test("line comment is skipped"):
    val ks = kinds("foo // this is ignored\nbar")
    assertEquals(ks, Seq(TokenKind.LowerIdent, TokenKind.Newline, TokenKind.LowerIdent, TokenKind.Eof))

  test("comment-only line still produces no extra newlines beyond the structural one"):
    val (toks, _) = scan("foo\n// just a comment\nbar")
    val ks = toks.map(_.kind)

    /** Expectation: foo NEWLINE bar EOF (the comment line produces no token). */
    assertEquals(ks, Seq(TokenKind.LowerIdent, TokenKind.Newline, TokenKind.LowerIdent, TokenKind.Eof))

  test("a `:` before a deeper line opens a block; the end of input closes it"):
    val input =
      """fn f:
        |  x
        |""".stripMargin
    val ks = kinds(input)

    /** fn f : INDENT x DEDENT EOF — note no NEWLINE between INDENT and x. */
    assertEquals(
      ks,
      Seq(
        TokenKind.KwFn,
        TokenKind.LowerIdent,
        TokenKind.Colon,
        TokenKind.Indent,
        TokenKind.LowerIdent,
        TokenKind.Dedent,
        TokenKind.Eof
      )
    )

  test("grammar A.3: a block opened inside a bracket closes before its `)`, not at the next line"):
    val ks = kinds("f(match z:\n  _ => 1)\ng\n")
    val close = ks.indexOf(TokenKind.RParen)
    assertEquals(ks(close - 1), TokenKind.Dedent)
    assertEquals(ks.drop(close).count(_ == TokenKind.Dedent), 0)

  test("nested blocks"):
    val input =
      """fn f:
        |  if x:
        |    a
        |  b
        |""".stripMargin
    val ks = kinds(input)

    /** Expected sequence (stylized):
      *   fn f : INDENT if x : INDENT a DEDENT NEWLINE b DEDENT EOF
      */
    assertEquals(
      ks,
      Seq(
        TokenKind.KwFn,
        TokenKind.LowerIdent,
        TokenKind.Colon,
        TokenKind.Indent,
        TokenKind.KwIf,
        TokenKind.LowerIdent,
        TokenKind.Colon,
        TokenKind.Indent,
        TokenKind.LowerIdent,
        TokenKind.Dedent,
        TokenKind.Newline,
        TokenKind.LowerIdent,
        TokenKind.Dedent,
        TokenKind.Eof
      )
    )

  test("trailing-continuation suppresses newline"):
    /** Line ending in `+` should fold into the next physical line (no NEWLINE). */
    val input =
      """a +
        |b
        |""".stripMargin
    val ks = kinds(input)
    assertEquals(
      ks,
      Seq(TokenKind.LowerIdent, TokenKind.Plus, TokenKind.LowerIdent, TokenKind.Eof)
    )

  test("leading-continuation suppresses newline"):
    /** Next line starting with `with` continues the previous logical line. */
    val input =
      """fn f
        |  with C
        |""".stripMargin
    val ks = kinds(input)

    /** No NEWLINE between `f` and `with`; no INDENT either (leading-continuation
      * takes precedence over the apparent indent).
      */
    assertEquals(
      ks,
      Seq(TokenKind.KwFn, TokenKind.LowerIdent, TokenKind.KwWith, TokenKind.UpperIdent, TokenKind.Eof)
    )

  test("a deeper line that starts with `-` continues; one at the block's indent is a new statement"):
    import TokenKind.*
    assertEquals(kinds("a\n  - b\n  - c\n"), Seq(LowerIdent, Minus, LowerIdent, Minus, LowerIdent, Eof))
    assertEquals(kinds("a\n- b\n"), Seq(LowerIdent, Newline, Minus, LowerIdent, Eof))
    assertEquals(kinds("a =\n  - b\n"), Seq(LowerIdent, Eq, Indent, Minus, LowerIdent, Dedent, Eof))

  test("brackets suppress off-side rule"):
    val input =
      """f(
        |  x,
        |  y,
        |)
        |""".stripMargin
    val ks = kinds(input)

    /** Inside ( ... ) indentation is suppressed entirely — no INDENT/DEDENT/NEWLINE. */
    assertEquals(
      ks,
      Seq(
        TokenKind.LowerIdent,
        TokenKind.LParen,
        TokenKind.LowerIdent,
        TokenKind.Comma,
        TokenKind.LowerIdent,
        TokenKind.Comma,
        TokenKind.RParen,
        TokenKind.Eof
      )
    )

  test("dual-mode `=` opens an indented body"):
    val input =
      """fn f =
        |  x
        |""".stripMargin
    val ks = kinds(input)

    /** fn f = INDENT x DEDENT EOF (no NEWLINE between `=` and INDENT). */
    assertEquals(
      ks,
      Seq(
        TokenKind.KwFn,
        TokenKind.LowerIdent,
        TokenKind.Eq,
        TokenKind.Indent,
        TokenKind.LowerIdent,
        TokenKind.Dedent,
        TokenKind.Eof
      )
    )

  test("an unterminated string is E007: up to the line end, or at the end of input"):
    val (toks, rep) = scan("\"ab\nx")
    assertEquals(
      toks.map(t => (t.kind, t.span)),
      Seq(
        (TokenKind.StringLit, Span(0, 3)),
        (TokenKind.Newline, Span(4, 4)),
        (TokenKind.LowerIdent, Span(4, 5)),
        (TokenKind.Eof, Span(5, 5))
      )
    )
    assertEquals(
      rep.diagnostics.map(d => (d.code, d.span, d.message)),
      Seq((DiagCode.E007, Span(0, 3), "unterminated string literal — closing `\"` missing on this line"))
    )
    assertEquals(
      diagnostics("\"open"),
      Seq((DiagCode.E007, Span(0, 5), "unterminated string literal at end of input"))
    )

  test("an unterminated char literal is E008: up to the line end, or at the end of input"):
    assertEquals(diagnostics("'a\nx"), Seq((DiagCode.E008, Span(0, 2), "unterminated char literal")))
    assertEquals(diagnostics("'a"), Seq((DiagCode.E008, Span(0, 2), "unterminated char literal at end of input")))

  test("a char literal that is not one character is E009"):
    assertEquals(
      diagnostics("'ab' ''"),
      Seq(
        (DiagCode.E009, Span(0, 4), "char literal must contain exactly one character (got 2)"),
        (DiagCode.E009, Span(5, 7), "char literal must contain exactly one character (got 0)")
      )
    )

  test("a tab is E001 at the tab"):
    assertEquals(
      diagnostics("\tfoo"),
      Seq((DiagCode.E001, Span(0, 1), "tab character in source — Fixed v0.4.5 requires spaces for indentation"))
    )

  test("a stray `&` is E003 and one Error token; scanning goes on"):
    val (toks, _) = scan("a & b")
    assertEquals(
      toks.map(_.kind),
      Seq(TokenKind.LowerIdent, TokenKind.Error, TokenKind.LowerIdent, TokenKind.Eof)
    )
    assertEquals(diagnostics("a & b"), Seq((DiagCode.E003, Span(2, 3), "stray `&` (did you mean `&&`?)")))

  test("an unexpected character is E004, a control character shown by its code point"):
    assertEquals(
      diagnostics("a # \u0001"),
      Seq(
        (DiagCode.E004, Span(2, 3), "unexpected character `#`"),
        (DiagCode.E004, Span(4, 5), "unexpected character \\u0001")
      )
    )

  test("a closing bracket that matches no open one is E005 and leaves the open one open"):
    assertEquals(
      diagnostics("a) (] )"),
      Seq(
        (DiagCode.E005, Span(1, 2), "unmatched closing bracket — expected to close `(` but bracket stack is empty"),
        (DiagCode.E005, Span(4, 5), "unmatched closing bracket — expected to close `[` but bracket stack is `(`")
      )
    )

  /** Each example file in examples/<name>.fixed should scan to a token stream
    * with balanced INDENT/DEDENT and no scanner errors.
    */
  private val exampleNames = Seq(
    "01_basics",
    "02_collections",
    "03_option_result",
    "04_json",
    "05_phantom_types",
    "06_functor_monad",
    "07_recursive_data",
    "08_effects_handlers",
    "09_interpreter",
    "10_geometry",
    "11_properties"
  )

  for name <- exampleNames do
    test(s"scan example: $name"):
      val path = s"examples/$name.fixed"
      val src = SourceFile.fromPath(path)
      val rep = new Reporter(src)
      val toks = new Scanner(src, rep).tokenize()

      val errors = rep.diagnostics.filter(_.isError)
      val errorReport =
        if errors.isEmpty then ""
        else "\n" + errors.map(rep.format).mkString("\n")
      assert(errors.isEmpty, s"$name produced ${errors.size} scanner errors:$errorReport")

      /** Indent/dedent balance: total INDENTs must equal total DEDENTs. */
      val indents = toks.count(_.kind == TokenKind.Indent)
      val dedents = toks.count(_.kind == TokenKind.Dedent)
      assertEquals(
        indents,
        dedents,
        s"$name has unbalanced INDENT/DEDENT: $indents vs $dedents"
      )

      /** Last token must be EOF (and only one). */
      assertEquals(toks.last.kind, TokenKind.Eof, s"$name does not end in EOF")
      assertEquals(toks.count(_.kind == TokenKind.Eof), 1, s"$name has multiple EOFs")

end ScannerSuite
