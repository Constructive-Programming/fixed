package fixed.parsing

import scala.collection.immutable.BitSet

import fixed.source.Span

/** Token kinds emitted by the Scanner.
  *
  * Reserved keywords each have a dedicated kind so the parser can dispatch
  * by `case`. Identifiers and literals carry their text in the Token's
  * `lexeme` field.
  *
  * See the `KEYWORDS` comment of `spec/syntax_grammar.ebnf` for the reserved words.
  */
enum TokenKind:
  case KwAffine, KwAs, KwCap, KwData, KwDo, KwEffect, KwElse, KwExtends, KwFalse,
    KwFip, KwFn, KwForall, KwHandle, KwIf, KwImplies, KwImpossible, KwIn, KwIs,
    KwLet, KwLinear, KwMatch, KwMod, KwMultishot, KwOf, KwPar, KwPart, KwProp, KwPub,
    KwResume, KwReturn, KwSatisfies, KwSelf, KwSelfLower, KwSuchThat,
    KwTrue, KwType, KwUnreachable, KwUse, KwUsing, KwWith

  /** [a-z_][a-zA-Z_0-9]* */
  case LowerIdent

  /** [A-Z][a-zA-Z_0-9]* */
  case UpperIdent

  case IntLit
  case FloatLit
  case StringLit

  /** `prefix"…"`, whole ([[Interpolations]]). */
  case InterpolatedLit
  case CharLit

  /** Bool literals are KwTrue / KwFalse — no separate BoolLit kind. */

  case LParen, RParen, LBrace, RBrace, LBracket, RBracket
  case Comma, Colon, Semicolon, Dot

  /** `...`: one token that no production accepts (the body of a pasted suggestion, not yet written). */
  case Ellipsis

  /** = */
  case Eq

  /** -> */
  case Arrow

  /** => */
  case FatArrow

  /** <- (bind in `do:`) */
  case BackArrow

  /** |   (or-pattern separator) */
  case Pipe

  /** |> */
  case PipeForward
  case Plus, Minus, Star, Slash, Percent
  case Lt, Le, Gt, Ge, EqEq, Neq
  case AndAnd, OrOr
  case Bang
  case Underscore

  /** @ — reserved; not yet used */
  case At

  /** logical newline (between same-indent lines) */
  case Newline

  /** entering a more-indented block */
  case Indent

  /** closing one indent level */
  case Dedent
  case Eof

  /** lex error — accompanied by a Reporter entry */
  case Error

  /** sentinel: scanner has not yet emitted a token */
  case NoStart

end TokenKind

/** A single token. Only identifiers and literals (`LowerIdent`, `UpperIdent`, `IntLit`,
  * `FloatLit`, `StringLit`, `InterpolatedLit`, `CharLit`) carry their source text in `lexeme`; every other kind
  * leaves it `""`.
  */
final case class Token(span: Span, kind: TokenKind, lexeme: String = "")

object Tokens:

  /** A set of token kinds, by `TokenKind.ordinal`: membership is a shift and an AND, with no
    * hashing or allocation.
    */
  def kinds(ks: TokenKind*): BitSet = BitSet(ks.map(_.ordinal)*)

  /** Keyword spelling -> its token kind. */
  val keywords: Map[String, TokenKind] = Map(
    "affine" -> TokenKind.KwAffine,
    "as" -> TokenKind.KwAs,
    "cap" -> TokenKind.KwCap,
    "data" -> TokenKind.KwData,
    "do" -> TokenKind.KwDo,
    "effect" -> TokenKind.KwEffect,
    "else" -> TokenKind.KwElse,
    "extends" -> TokenKind.KwExtends,
    "false" -> TokenKind.KwFalse,
    "fip" -> TokenKind.KwFip,
    "fn" -> TokenKind.KwFn,
    "forall" -> TokenKind.KwForall,
    "handle" -> TokenKind.KwHandle,
    "if" -> TokenKind.KwIf,
    "implies" -> TokenKind.KwImplies,
    "impossible" -> TokenKind.KwImpossible,
    "in" -> TokenKind.KwIn,
    "is" -> TokenKind.KwIs,
    "let" -> TokenKind.KwLet,
    "linear" -> TokenKind.KwLinear,
    "match" -> TokenKind.KwMatch,
    "mod" -> TokenKind.KwMod,
    "multishot" -> TokenKind.KwMultishot,
    "of" -> TokenKind.KwOf,
    "par" -> TokenKind.KwPar,
    "Part" -> TokenKind.KwPart,
    "prop" -> TokenKind.KwProp,
    "pub" -> TokenKind.KwPub,
    "resume" -> TokenKind.KwResume,
    "return" -> TokenKind.KwReturn,
    "satisfies" -> TokenKind.KwSatisfies,
    "Self" -> TokenKind.KwSelf,
    "self" -> TokenKind.KwSelfLower,
    "suchThat" -> TokenKind.KwSuchThat,
    "true" -> TokenKind.KwTrue,
    "type" -> TokenKind.KwType,
    "unreachable" -> TokenKind.KwUnreachable,
    "use" -> TokenKind.KwUse,
    "using" -> TokenKind.KwUsing,
    "with" -> TokenKind.KwWith
  )

  /** Keywords bucketed by first (ASCII) character, so a lookup compares a
    * handful of candidates in place instead of slicing and hashing a String.
    */
  private val keywordsByFirstChar: Array[List[(String, TokenKind)]] =
    val grouped = keywords.toList.groupBy(_._1.charAt(0))
    Array.tabulate(128)(c => grouped.getOrElse(c.toChar, Nil))

  /** The kind of the keyword spelled by `content[start, end)`, if any — without allocating the substring. */
  def keywordAt(content: String, start: Int, end: Int): Option[TokenKind] =
    val first = content.charAt(start)
    val len = end - start
    if first >= 128 then None
    else
      keywordsByFirstChar(first).collectFirst {
        case (word, kind) if word.length == len && content.regionMatches(start, word, 0, len) => kind
      }

  /** Token kinds that, when appearing at the end of a logical line, suppress
    * the next physical newline ("Trailing continuation" in
    * `spec/syntax_grammar.ebnf`).
    */
  val trailingContinuationKinds: BitSet = kinds(
    TokenKind.Plus,
    TokenKind.Minus,
    TokenKind.Star,
    TokenKind.Slash,
    TokenKind.Percent,
    TokenKind.AndAnd,
    TokenKind.OrOr,
    TokenKind.EqEq,
    TokenKind.Neq,
    TokenKind.Lt,
    TokenKind.Gt,
    TokenKind.Le,
    TokenKind.Ge,
    TokenKind.PipeForward,
    TokenKind.Arrow,
    TokenKind.FatArrow,
    TokenKind.Eq,
    TokenKind.BackArrow,
    TokenKind.Dot,
    TokenKind.KwIs,
    TokenKind.KwExtends,
    TokenKind.KwImplies
  )

  /** Token kinds that, when appearing at the *start* of a physical line,
    * cause that line to be treated as a continuation of the previous
    * logical line.
    *
    * `Dot`, `PipeForward`, and `Plus` are also in
    * `trailingContinuationKinds` so chained calls / pipelines /
    * arithmetic sums can be split with the operator at either end-of-
    * line or (more idiomatically) start-of-line. (Cap composition
    * `Functor + Folding` only appears in `is`-bound and `extends`
    * positions, so leading `+` in expression context is unambiguous.)
    */
  val leadingContinuationKinds: BitSet = kinds(
    TokenKind.KwWith,
    TokenKind.KwExtends,
    TokenKind.Arrow,
    TokenKind.Dot,
    TokenKind.PipeForward,
    TokenKind.Plus
  )

end Tokens
