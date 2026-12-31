package fixed.build

import cats.data.NonEmptyList
import laika.api.bundle.SyntaxHighlighter
import laika.parse.builders._
import laika.parse.code.common._
import laika.parse.code.syntax._
import laika.parse.code.{CodeCategory, CodeSpanParser}
import laika.parse.text.CharGroup

/** Laika syntax highlighter for Fixed.
  *
  * Laika 1.3 ships a fixed registry of highlighters and has no highlight.js
  * integration, so the docs site registers this object with
  * `SyntaxHighlighting.withSyntax(FixedSyntax)` in `build.sbt`.
  *
  * This is lexical, not a parser: `is`, `of`, `with`, `as`, `using` are
  * contextual in Fixed, so they are scoped as keywords wherever they appear.
  * The contextual words `assume`, `strict`, `singular`, `codata`, `rec` and `consume` are
  * deliberately not in the keyword set; only `assume prop`, `singular cap`, `codata` before a type,
  * `rec` before `fn` or `Self`, and `consume` before a parameter are recognised.
  */
object FixedSyntax extends SyntaxHighlighter {

  val language: NonEmptyList[String] = NonEmptyList.of("fixed")

  private val comment: CodeSpanParser = Comment.singleLine("//")

  private val escapes: CodeSpanParser =
    StringLiteral.Escape.unicode ++ StringLiteral.Escape.char

  private val stringLiteral: CodeSpanParser =
    StringLiteral.singleLine('"').embed(escapes)

  /** `s"…"`: a name that touches the quote makes the string an interpolated one.
    * Only `\\` and `\"` are escapes after every prefix: in `raw"C:\$file"` the `\` is an ordinary character.
    */
  private val interpolatedLiteral: CodeSpanParser = {
    val start = CharGroup.lowerAlpha.add('_')
    val name = (oneOf(start) ~ anyOf(CharGroup.alphaNum.add('_'))).source
    StringLiteral
      .singleLine((name ~ "\"").source, literal("\""))
      .embed(
        StringLiteral.Escape.literal("$$"),
        StringLiteral.Substitution.between("${", "}"),
        StringLiteral.Substitution((literal("$") ~ name).source),
        StringLiteral.Escape.literal("\\\\"),
        StringLiteral.Escape.literal("\\\"")
      )
  }

  private val charLiteral: CodeSpanParser =
    CharLiteral.standard.embed(escapes)

  private val numberLiteral: CodeSpanParser =
    NumberLiteral.decimalFloat.withUnderscores ++
      NumberLiteral.decimalInt.withUnderscores

  private val keywords: CodeSpanParser =
    Keywords(CodeCategory.BooleanLiteral)("true", "false") ++
      Keywords(CodeCategory.Keyword)(
        "if",
        "else",
        "match",
        "handle",
        "do",
        "let",
        "resume",
        "return",
        "forall",
        "suchThat",
        "implies",
        "is",
        "of",
        "with",
        "as",
        "extends",
        "in",
        "mod",
        "par",
        "impossible",
        "unreachable",
        "fn",
        "cap",
        "data",
        "effect",
        "type",
        "prop",
        "satisfies",
        "use",
        "using",
        "pub",
        "linear",
        "affine",
        "multishot",
        "fip",
        "Self",
        "self",
        "Part"
      ) ++
      Keywords(CodeCategory.TypeName)(
        "u8",
        "u16",
        "u32",
        "u64",
        "i8",
        "i16",
        "i32",
        "i64",
        "f32",
        "f64",
        "bool",
        "char"
      )

  private val identifier: Identifier.IdParser =
    Identifier.alphaNum
      .withIdStartChars('_')
      .withCategoryChooser(Identifier.upperCaseTypeName)

  private val declaration: CodeSpanParser = CodeSpanParser {
    val kw = literal("fn").asCode(CodeCategory.Keyword)
    val name = identifier.withCategory(CodeCategory.DeclarationName)
    (kw ~ ws.asCode() ~ name).map { case a ~ b ~ c => Seq(a, b, c) }
  }

  private val typeDeclaration: CodeSpanParser = CodeSpanParser {
    val kw = (literal("cap") | literal("data") | literal("effect") | literal("type"))
      .asCode(CodeCategory.Keyword)
    val name = identifier.withCategory(CodeCategory.TypeName)
    (kw ~ ws.asCode() ~ name).map { case a ~ b ~ c => Seq(a, b, c) }
  }

  private val propDeclaration: CodeSpanParser = CodeSpanParser {
    val kw = literal("prop").asCode(CodeCategory.Keyword)
    val name = identifier.withCategory(CodeCategory.DeclarationName)
    (kw ~ ws.asCode() ~ name).map { case a ~ b ~ c => Seq(a, b, c) }
  }

  private val assumeProp: CodeSpanParser = CodeSpanParser {
    val assume = literal("assume").asCode(CodeCategory.Keyword)
    val prop = literal("prop").asCode(CodeCategory.Keyword)
    val name = identifier.withCategory(CodeCategory.DeclarationName)
    (assume ~ ws.asCode() ~ prop ~ ws.asCode() ~ name)
      .map { case a ~ b ~ c ~ d ~ e => Seq(a, b, c, d, e) }
  }

  private val singularCap: CodeSpanParser = CodeSpanParser {
    val singular = literal("singular").asCode(CodeCategory.Keyword)
    val cap = literal("cap").asCode(CodeCategory.Keyword)
    val name = identifier.withCategory(CodeCategory.TypeName)
    (singular ~ ws.asCode() ~ cap ~ ws.asCode() ~ name)
      .map { case a ~ b ~ c ~ d ~ e => Seq(a, b, c, d, e) }
  }

  private val codata: CodeSpanParser = CodeSpanParser {
    val name = identifier.withCategory(CodeCategory.TypeName)
    (literal("codata").asCode(CodeCategory.Keyword) ~ ws.asCode() ~ name)
      .map { case a ~ b ~ c => Seq(a, b, c) }
  }

  private val rec: CodeSpanParser = CodeSpanParser {
    val kw = literal("rec").asCode(CodeCategory.Keyword)
    val name = identifier.withCategory(CodeCategory.DeclarationName)
    val named = literal("fn").asCode(CodeCategory.Keyword) ~ ws.asCode() ~ name
    val static = literal("Self").asCode(CodeCategory.Keyword)
    (kw ~ ws.asCode() ~ (named.map { case a ~ b ~ c => Seq(a, b, c) } | static.map(Seq(_))))
      .map { case a ~ b ~ rest => Seq(a, b) ++ rest }
  }

  private val consumeParameter: CodeSpanParser = CodeSpanParser {
    val consume = literal("consume").asCode(CodeCategory.Keyword)
    val name = identifier.withCategory(CodeCategory.Identifier)
    (consume ~ ws.asCode() ~ name ~ literal(":").asCode())
      .map { case a ~ b ~ c ~ d => Seq(a, b, c, d) }
  }

  private val satisfies: CodeSpanParser = CodeSpanParser {
    val subject = identifier.withCategory(CodeCategory.TypeName)
    val kw = literal("satisfies").asCode(CodeCategory.Keyword)
    val cap = identifier.withCategory(CodeCategory.TypeName)
    (subject ~ ws.asCode() ~ kw ~ ws.asCode() ~ cap)
      .map { case a ~ b ~ c ~ d ~ e => Seq(a, b, c, d, e) }
  }

  private val usePath: CodeSpanParser = CodeSpanParser {
    val kw = literal("use").asCode(CodeCategory.Keyword)
    val path = someOf(CharGroup.alphaNum.add('_').add('.'))
      .source
      .asCode(CodeCategory.Identifier)
    (kw ~ ws.asCode() ~ path).map { case a ~ b ~ c => Seq(a, b, c) }
  }

  val spanParsers: Seq[CodeSpanParser] = Seq(
    comment,
    charLiteral,
    interpolatedLiteral,
    stringLiteral,
    assumeProp,
    singularCap,
    codata,
    rec,
    consumeParameter,
    declaration,
    typeDeclaration,
    propDeclaration,
    satisfies,
    usePath,
    keywords,
    numberLiteral,
    identifier
  )
}
