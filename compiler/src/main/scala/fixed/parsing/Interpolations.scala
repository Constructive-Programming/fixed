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
      case "f"           => joined(formatted(message))
      case "trace"       => Trees.Apply(name, List(message), tok.span)
      case "unreachable" => Trees.Unreachable(Some(message), tok.span)
      case _             => built(name, message)

  private val builtIn = Set("s", "raw", "f", "trace", "unreachable")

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

  /** The layout that may follow a hole of `f"…"`: a flag, a width, a precision and a conversion; and the rest. */
  private val layout = """(?s)%([-0]?)([1-9][0-9]{0,8})?(?:\.([0-9]{1,9}))?([a-zA-Z])(.*)""".r

  /** `f"a ${x}%5.2f b"` as an `s"…"`: each value in the text that its layout asks for (`spec/stdlib.md` Rule S4.10.c). */
  private def formatted(m: Trees.Interpolated)(using reporter: Reporter): Trees.Interpolated =
    def wrong(span: Span, what: String) =
      reporter.error(
        DiagCode.E006,
        span,
        what,
        Some("after a value: `%d`, `%5d`, `%05d`, `%-5d`, `%x`, `%.3f`, `%e` or `%s`; else `%%`")
      )
    def plain(text: String): String =
      if text.replace("%%", "").contains('%') then wrong(m.span, "a `%` in `f\"…\"` follows a value and is a layout")
      text.replace("%%", "%")
    def laid(arg: Tree, after: String): (Tree, String) =
      def of(name: String, args: Tree*) = Trees.Apply(Trees.Ident(name, arg.span), args.toList, arg.span)
      def member(name: String, args: Tree*) =
        Trees.MethodCall(arg, Trees.Selection(name, Option.when(args.nonEmpty)(args.toList)), arg.span)
      def number(digits: String) = Trees.IntLit(BigInt(digits), arg.span)
      after match
        case _ if !after.startsWith("%") || after.startsWith("%%") => (arg, after)
        case layout(flag, width, precision, conversion, rest)
            if (flag.isEmpty || Option(width).nonEmpty) && (Option(precision).isEmpty || "fe".contains(conversion)) &&
              "dxfes".contains(conversion) && s"$flag$conversion" != "0s" =>
          val places = number(Option(precision).getOrElse("6"))
          val text = conversion match
            case "d" => of("$whole", arg)
            case "x" => member("hex")
            case "f" => member("fixed", places)
            case "e" => member("scientific", places)
            case _   => of("$shown", arg)
          val wide = Option(width).fold(text) { w =>
            if flag == "0" then of("$zeroed", text, number(w))
            else of("$padded", text, number(w), Trees.CharLit(' ', arg.span), Trees.BoolLit(flag == "-", arg.span))
          }
          (wide, rest)
        case _ =>
          wrong(arg.span, s"no layout of a value: `${after.takeWhile(!_.isWhitespace)}`")
          (arg, "")
    val (args, texts) = m.args.zip(m.texts.tail).map(laid).unzip
    m.copy(texts = (m.texts.head :: texts).map(plain), args = args)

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
