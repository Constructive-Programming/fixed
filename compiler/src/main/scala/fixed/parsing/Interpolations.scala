package fixed.parsing

import scala.annotation.tailrec

import Parser.*

/** Interpolated string literals (`spec/stdlib.md` Rule S4.10.b): `prefix"text $name text ${expression}"`. The scanner
  * gives one token for the whole literal; here it becomes the calls that it stands for.
  */
private[parsing] object Interpolations:

  /** Where what is `open` at `from` ends, after its last character, or the line end that it does not cross, negated:
    * innermost first, `$` an interpolated literal, `"` a plain one, and `{` a hole or a brace in one.
    */
  @tailrec def end(text: String, from: Int, open: List[Char]): Int =
    if open.isEmpty then from
    else if from >= text.length || text.charAt(from) == '\n' then -from.min(text.length)
    else
      (text.charAt(from), open.head) match
        case ('"', '"' | '$') | ('}', '{')                     => end(text, from + 1, open.tail)
        case (c @ ('\\' | '$'), of) if pair(text, from, c, of) => end(text, from + 2, open)
        case ('$', '$') if text.startsWith("${", from)         => end(text, from + 2, '{' :: open)
        case ('{', '{')                                        => end(text, from + 1, '{' :: open)
        case ('\'', '{') if text.startsWith("\\", from + 1)    => end(text, from + 4, open)
        case ('\'', '{')                                       => end(text, from + 3, open)
        case ('"', '{') if Scanner.isIdentPart(text(from - 1)) => end(text, from + 1, '$' :: open)
        case ('"', '{')                                        => end(text, from + 1, '"' :: open)
        case _                                                 => end(text, from + 1, open)

  /** Whether `c`, at `i` in a text of kind `of`, takes the next character with it: a `\` in a plain literal; in an
    * interpolated one, as in Scala, a `$` before a `$` and a `\` before a `\` or a `"`.
    */
  private def pair(text: String, i: Int, c: Char, of: Char): Boolean =
    if of == '$' then text.startsWith(c.toString, i + 1) || c == '\\' && text.startsWith("\"", i + 1)
    else of == '"' && c == '\\'

  /** What the literal `tok` stands for. */
  def apply(tok: Token)(using reporter: Reporter): Tree =
    val quote = tok.lexeme.indexOf('"')
    val prefix = tok.lexeme.substring(0, quote)
    val from = tok.span.start + quote + 1
    val decoded = prefix != "raw" && builtIn(prefix)
    val message = read(from, tok.span.end - 1, decoded, tok.span)
    val name = Trees.Ident(prefix, tok.span.copy(end = from - 1))
    prefix match
      case "s" | "raw"   => joined(message)
      case "trace"       => Trees.Apply(name, List(message), tok.span)
      case "unreachable" => Trees.Unreachable(Some(message), tok.span)
      case _             => built(name, message)

  private val builtIn = Set("s", "raw", "trace", "unreachable")

  private def text(piece: String, message: Trees.Interpolated) = Trees.StringLit(piece, message.span)

  /** `s"a $x b"`: each piece after the text so far, which is the first value's where no text is before it. */
  private def joined(m: Trees.Interpolated): Tree =
    def call(name: String, args: Tree*) = Trees.Apply(Trees.Ident(name, args.last.span), args.toList, m.span)
    val empty = text("", m)
    val pieces = text(m.texts.head, m) :: m.args.zip(m.texts.tail).flatMap((arg, after) => List(arg, text(after, m)))
    pieces.filter(_ != empty) match
      case Nil                            => empty
      case (first: Trees.StringLit) :: xs => xs.foldLeft[Tree](first)(call("$piece", _, _))
      case first :: xs                    => xs.foldLeft[Tree](call("$shown", first))(call("$piece", _, _))

  /** `name"a $x b"` of a program: `name().text("a ").value(x).text(" b").done()`. */
  private def built(name: Trees.Ident, m: Trees.Interpolated): Tree =
    def member(of: Tree, method: String, args: List[Tree]) =
      Trees.MethodCall(of, Trees.Selection(method, Some(args)), m.span)
    def add(of: Tree, piece: String) = if piece.isEmpty then of else member(of, "text", List(text(piece, m)))
    val start = add(Trees.Apply(name, Nil, m.span), m.texts.head)
    val pieces = m.args.zip(m.texts.tail).foldLeft(start) { case (of, (arg, after)) =>
      add(member(of, "value", List(arg)), after)
    }
    member(pieces, "done", Nil)

  /** The texts and holes of the source from `from` until `until`; `$$` is a `$`, and escapes are read if `decoded`. */
  private def read(from: Int, until: Int, decoded: Boolean, span: Span)(using
      reporter: Reporter
  ): Trees.Interpolated =
    val content = reporter.source.content
    @tailrec def loop(i: Int, piece: StringBuilder, texts: List[String], args: List[Tree]): Trees.Interpolated =
      def hole(start: Int, end: Int) = args :+ expression(start, end)
      if i >= until then Trees.Interpolated(texts :+ piece.toString, args, span)
      else
        content.charAt(i) match
          case '\\' if decoded => loop(i + 2, piece += Scanner.escape(content.charAt(i + 1), i, reporter), texts, args)
          case '\\' if pair(content, i, '\\', '$') => loop(i + 2, piece ++= content.substring(i, i + 2), texts, args)
          case '$'                                 =>
            val next = content.charAt(i + 1)
            if next == '$' then loop(i + 2, piece += '$', texts, args)
            else if next == '{' then
              val end = this.end(content, i + 2, List('{'))
              loop(end, new StringBuilder, texts :+ piece.toString, hole(i + 2, end - 1))
            else if next == '_' || next.isLower then
              val end = content.indexWhere(!Scanner.isIdentPart(_), i + 1)
              loop(end, new StringBuilder, texts :+ piece.toString, hole(i + 1, end))
            else
              val hint = Some("write `$$` for a `$` in the text")
              reporter.error(DiagCode.E006, Span(i, i + 1), "a `$` is followed by a name or by `{`", hint)
              loop(i + 1, piece += '$', texts, args)
          case c => loop(i + 1, piece += c, texts, args)
    loop(from, new StringBuilder, Nil, Nil)

  /** The source from `from` until `until` as one expression. */
  private def expression(from: Int, until: Int)(using reporter: Reporter): Tree =
    val (end, tree) = ExprParsers.parseExpr(initialState(Scanner.region(reporter.source, from, until, reporter)))
    if end.current.kind != TokenKind.Eof then
      reportExpected(end, DiagCode.P006, "`}` after the expression in a string", None)
    tree
