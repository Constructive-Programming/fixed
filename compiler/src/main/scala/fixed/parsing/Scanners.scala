package fixed.parsing

import scala.annotation.tailrec
import scala.collection.immutable.Queue

import dev.constructive.eo.edit.*
import fixed.diagnostics.{DiagCode, Reporter}
import fixed.source.{SourceFile, Span}

/** Single-pass lexer. The `Scanner` object holds the pure-functional
  * state and `step`; the `class Scanner` wrapper below materialises the
  * token array the parser indexes. The only impurity is error emission
  * via the supplied `Reporter`. Indentation, line-continuation, and
  * bracket-suppression rules are normative in `spec/syntax_grammar.ebnf`.
  */

object Scanner:

  /** An open bracket and the indent-stack depth at which it opened. A case
    * class rather than a `(Char, Int)` tuple so neither field is boxed.
    */
  final case class OpenBracket(char: Char, depth: Int)

  /** `skipTrivia`'s result; a case class rather than `(ScannerState, Boolean)`
    * so the flag is not boxed.
    */
  final case class Skipped(state: ScannerState, crossedNewline: Boolean)

  final case class ScannerState(
      pos: Int,
      indentStack: List[Int],
      bracketStack: List[OpenBracket],
      /** TokenKind.NoStart before first emit */
      lastKind: TokenKind,
      eofEmitted: Boolean,
      pending: Queue[Token]
  ):
    /** True iff we're inside a bracket whose recorded indent depth still
      * equals `indentStack.length` — no body has been engaged since the
      * bracket opened, so off-side rule is suppressed.
      */
    def isInsideSuppressedBrackets: Boolean = bracketStack match
      case OpenBracket(_, depth) :: _ => indentStack.length == depth
      case Nil                        => false

    def currentIndent: Int = indentStack.head

    def enqueue(t: Token): ScannerState = copy(pending = pending.enqueue(t))

  end ScannerState

  def initialState: ScannerState =
    ScannerState(
      pos = 0,
      indentStack = 0 :: Nil,
      bracketStack = Nil,
      lastKind = TokenKind.NoStart,
      eofEmitted = false,
      pending = Queue.empty
    )

  /** Advance by one token. Idempotent at EOF.
    *
    * Allocation invariant: code paths that end with a real token return
    * a state whose `lastKind` already matches the token's kind —
    * `scanToken` folds it into its own one `state.copy`, so `step`
    * returns that state directly without a wrapping copy. The
    * synthetic-pending paths still copy because the emitted token
    * (a synthetic INDENT/DEDENT/NEWLINE) differs from the one just
    * scanned.
    */
  def step(
      state: ScannerState,
      source: SourceFile,
      reporter: Reporter
  ): (ScannerState, Token) =
    state.pending.dequeueOption match
      case Some((tok, rest)) =>
        (state.copy(pending = rest, lastKind = tok.kind), tok)
      case None =>
        /** Field reads, not `val Skipped(a, b) = …`: that pattern desugars through
          * a Tuple2 and would box the Boolean again.
          */
        val skipped = skipTrivia(state, source, reporter)
        val st1 = skipped.state
        val crossedNewline = skipped.crossedNewline
        if st1.pos >= source.length then
          if !st1.eofEmitted then step(closeIndentsAndQueueEof(st1), source, reporter)
          else (st1.copy(lastKind = TokenKind.Eof), Token(Span(st1.pos, st1.pos), TokenKind.Eof))
        else
          val st2 = if crossedNewline then handleNewline(st1, source, reporter) else st1
          val (st3, tok) = scanToken(st2, source, reporter)
          if st3.pending.nonEmpty then
            /** A synthetic INDENT/DEDENT/NEWLINE was queued during indent
              * handling; emit it now and re-queue the real token at the tail.
              */
            val synth = st3.pending.head
            val rest = st3.pending.tail
            (st3.copy(pending = rest.enqueue(tok), lastKind = synth.kind), synth)
          else
            (st3, tok)

  private def closeIndentsAndQueueEof(state: ScannerState): ScannerState =
    val pos = state.pos
    val dedentCount = state.indentStack.length - 1
    val poppedStack = state.indentStack.drop(dedentCount)
    val dedents = Vector.fill(dedentCount)(Token(Span(pos, pos), TokenKind.Dedent))
    val withDedents = dedents.foldLeft(state.pending)(_ enqueue _)
    val withEof = withDedents.enqueue(Token(Span(pos, pos), TokenKind.Eof))
    state.copy(indentStack = poppedStack, pending = withEof, eofEmitted = true)

  /** Trivia consumption only mutates `pos`; `advanceTrivia` recurses
    * over a primitive Int and packs `(pos, crossedNewline)` into a Long
    * so the loop allocates nothing. One `state.copy` happens at the
    * boundary if pos changed.
    */
  private def skipTrivia(
      state: ScannerState,
      source: SourceFile,
      reporter: Reporter
  ): Skipped =
    val packed = advanceTrivia(state.pos, source, reporter, crossed = 0)
    val newPos = (packed & 0xffffffffL).toInt
    val crossed = (packed >>> 32) != 0
    if newPos == state.pos then Skipped(state, crossed)
    else Skipped(state.copy(pos = newPos), crossed)

  @tailrec
  private def advanceTrivia(
      pos: Int,
      source: SourceFile,
      reporter: Reporter,
      crossed: Int
  ): Long =
    if pos >= source.length then (crossed.toLong << 32) | (pos.toLong & 0xffffffffL)
    else
      val c = source.content.charAt(pos)
      if c == ' ' then advanceTrivia(pos + 1, source, reporter, crossed)
      else if c == '\t' then
        /** Tabs are forbidden as whitespace per the grammar. */
        reporter.error(
          DiagCode.E001,
          Span(pos, pos + 1),
          "tab character in source — Fixed v0.4.5 requires spaces for indentation",
          Some("replace this tab with spaces")
        )
        advanceTrivia(pos + 1, source, reporter, crossed)
      else if c == '\n' then advanceTrivia(pos + 1, source, reporter, 1)
      else if c == '\r' then advanceTrivia(pos + 1, source, reporter, crossed)
      else if c == '/' && peekChar(source, pos + 1) == '/' then
        advanceTrivia(skipWhile(source.content, pos, source.length)(_ != '\n'), source, reporter, crossed)
      else (crossed.toLong << 32) | (pos.toLong & 0xffffffffL)

  /** Called after crossing one or more '\n's. Decision order (top to bottom
    * — first match wins):
    *   1. dual-mode (= / -> / =>) + deeper indent  → push, INDENT (also
    *      re-engages off-side inside parens)
    *   2. inside un-engaged brackets               → suppressed, no token
    *   3. next line starts with leading-cont, or is
    *      deeper and starts with `-`               → continuation, no token
    *   4. previous line ended with trailing-cont   → continuation, no token
    *   5. off-side: deeper + previous `:`          → push, INDENT
    *                shallower                      → pop levels, DEDENT(s)
    *                                                 (or collapse into
    *                                                 bracket-suppressed)
    *                same                           → NEWLINE
    */
  private def handleNewline(
      state: ScannerState,
      source: SourceFile,
      reporter: Reporter
  ): ScannerState =
    val pos = state.pos
    val lineStart = source.content.lastIndexOf('\n', pos - 1) + 1
    val newIndent = pos - lineStart
    val lastKind = state.lastKind

    val isDualMode =
      lastKind == TokenKind.Eq || lastKind == TokenKind.Arrow
        || lastKind == TokenKind.FatArrow || lastKind == TokenKind.Colon

    /** Opens every INDENT, including the `:` block case. */
    if isDualMode && newIndent > state.currentIndent then
      state
        .copy(indentStack = newIndent :: state.indentStack)
        .enqueue(Token(Span(pos, pos), TokenKind.Indent))
    else if state.isInsideSuppressedBrackets then
      state
    else if lastKind != TokenKind.NoStart && lastKind != TokenKind.Newline
      && (peekKindIsLeadingContinuation(source, pos)
        || newIndent > state.currentIndent && source.content.charAt(pos) == '-')
    then
      state
    else if Tokens.trailingContinuationKinds.contains(lastKind.ordinal) then
      state
    else
      val curIndent = state.currentIndent

      /** A deeper line after `:` (or `=`/`->`/`=>`) already opened an INDENT
        * above, so here a deeper line is a plain continuation NEWLINE.
        */
      if newIndent > curIndent then state.enqueue(Token(Span(pos, pos), TokenKind.Newline))
      else if newIndent < curIndent then
        val st1 = popIndents(state, newIndent)
        if st1.isInsideSuppressedBrackets then st1
        else
          if st1.currentIndent != newIndent then
            reporter.error(
              DiagCode.E002,
              Span(pos, pos + 1),
              s"inconsistent indentation; closing dedent does not match any opening indent (got $newIndent, stack=${st1.indentStack.reverse.mkString(",")})",
              Some("align this line to one of the enclosing block's indent levels")
            )
          st1.enqueue(Token(Span(pos, pos), TokenKind.Newline))
      else if lastKind != TokenKind.Newline then
        state.enqueue(Token(Span(pos, pos), TokenKind.Newline))
      else state

  @tailrec
  private def popIndents(state: ScannerState, newIndent: Int): ScannerState =
    state.indentStack match
      case top :: rest if rest.nonEmpty && top > newIndent =>
        val pos = state.pos
        val st1 = state
          .copy(indentStack = rest)
          .enqueue(Token(Span(pos, pos), TokenKind.Dedent))
        popIndents(st1, newIndent)
      case _ => state

  /** Stateless lookahead from `pos`. Skip horizontal whitespace, then check
    * whether the next significant character starts a leading-continuation
    * token: `->`, `.`, `|>`, `+`, or a keyword in
    * `leadingContinuationKinds`.
    */
  private def peekKindIsLeadingContinuation(source: SourceFile, pos: Int): Boolean =
    val content = source.content
    val len = source.length
    val i = skipWhile(content, pos, len)(c => c == ' ' || c == '\t')
    if i >= len then false
    else
      val c = content.charAt(i)
      if c == '-' && peekChar(source, i + 1) == '>' then true
      else if c == '.' then true
      else if c == '|' && peekChar(source, i + 1) == '>' then true
      else if c == '+' then true
      else if c.isLetter || c == '_' then
        val j = skipWhile(content, i, len)(isIdentPart)
        Tokens.keywordAt(content, i, j).exists(k => Tokens.leadingContinuationKinds.contains(k.ordinal))
      else false

  /** First index at or after `i0` (capped at `len`) whose char fails `p`. */
  private inline def skipWhile(content: String, i0: Int, len: Int)(inline p: Char => Boolean): Int =
    @tailrec def loop(i: Int): Int = if i < len && p(content.charAt(i)) then loop(i + 1) else i
    loop(i0)

  private[parsing] def isIdentPart(c: Char): Boolean = c.isLetterOrDigit || c == '_'

  private def scanToken(
      state: ScannerState,
      source: SourceFile,
      reporter: Reporter
  ): (ScannerState, Token) =
    val start = state.pos
    source.content.charAt(start) match
      case '('                                               => openBracket(state, '(', TokenKind.LParen)
      case ')'                                               => closeBracket(state, TokenKind.RParen, '(', reporter)
      case '['                                               => openBracket(state, '[', TokenKind.LBracket)
      case ']'                                               => closeBracket(state, TokenKind.RBracket, '[', reporter)
      case '{'                                               => openBracket(state, '{', TokenKind.LBrace)
      case '}'                                               => closeBracket(state, TokenKind.RBrace, '{', reporter)
      case '_' if !isIdentStart(peekChar(source, start + 1)) => single(state, TokenKind.Underscore)
      case ch if isIdentStart(ch)                            =>
        val name = scanIdent(state, source)
        val prefix = name._2.kind == TokenKind.LowerIdent || name._2.kind == TokenKind.KwUnreachable
        if prefix && peekChar(source, name._1.pos) == '"' then interpolated(source, state, name._1.pos, reporter)
        else name
      case '$' if source.library => scanIdent(state, source)
      case ch if ch.isDigit      => scanNumber(state, source)
      case '"'                   => scanQuoted(state, source, Quote.Str, reporter)
      case '\''                  => scanQuoted(state, source, Quote.Chr, reporter)
      case _                     => scanOperator(state, source, reporter)

  /** Punctuation and operators. Split out of `scanToken` to keep that method
    * small enough for the JIT to compile and inline it well.
    */
  private def scanOperator(
      state: ScannerState,
      source: SourceFile,
      reporter: Reporter
  ): (ScannerState, Token) =
    val next = peekChar(source, state.pos + 1)
    source.content.charAt(state.pos) match
      case ',' => single(closeAtComma(state, source), TokenKind.Comma)
      case ';' => single(state, TokenKind.Semicolon)
      case '@' => single(state, TokenKind.At)
      case ':' => single(state, TokenKind.Colon)
      case '.' if next == '.' && peekChar(source, state.pos + 2) == '.' => emit(state, 3, TokenKind.Ellipsis)
      case '.'                                                          => single(state, TokenKind.Dot)
      case '='                                                          =>
        next match
          case '>' => double(state, TokenKind.FatArrow)
          case '=' => double(state, TokenKind.EqEq)
          case _   => single(state, TokenKind.Eq)
      case '-' if next == '>' => double(state, TokenKind.Arrow)
      case '-'                => single(state, TokenKind.Minus)
      case '<'                =>
        next match
          case '-' => double(state, TokenKind.BackArrow)
          case '=' => double(state, TokenKind.Le)
          case _   => single(state, TokenKind.Lt)
      case '>' if next == '=' => double(state, TokenKind.Ge)
      case '>'                => single(state, TokenKind.Gt)
      case '!' if next == '=' => double(state, TokenKind.Neq)
      case '!'                => single(state, TokenKind.Bang)
      case '|'                =>
        next match
          case '>' => double(state, TokenKind.PipeForward)
          case '|' => double(state, TokenKind.OrOr)
          case _   => single(state, TokenKind.Pipe)
      case '&' if next == '&' => double(state, TokenKind.AndAnd)
      case '&'                => errorChar(state, DiagCode.E003, "stray `&` (did you mean `&&`?)", reporter)
      case '+'                => single(state, TokenKind.Plus)
      case '*'                => single(state, TokenKind.Star)
      case '/'                => single(state, TokenKind.Slash)
      case '%'                => single(state, TokenKind.Percent)
      case _ if source.invalid.contains(state.pos) => single(state, TokenKind.Error)
      case other                                   =>
        val shown = if other < ' ' then f"\\u${other.toInt}%04x" else s"`$other`"
        errorChar(state, DiagCode.E004, s"unexpected character $shown", reporter)

  /** Open-bracket production: push the bracket with the current indent depth. */
  private def openBracket(state: ScannerState, ch: Char, kind: TokenKind): (ScannerState, Token) =
    val start = state.pos
    val tok = Token(Span(start, start + 1), kind)
    val bracket = OpenBracket(ch, state.indentStack.length)
    (state.copy(pos = start + 1, bracketStack = bracket :: state.bracketStack, lastKind = tok.kind), tok)

  /** Fixed-width token of `len` chars at the current position. */
  private def emit(state: ScannerState, len: Int, kind: TokenKind): (ScannerState, Token) =
    (state.copy(pos = state.pos + len, lastKind = kind), Token(Span(state.pos, state.pos + len), kind))

  private def single(state: ScannerState, kind: TokenKind) = emit(state, 1, kind)

  private def double(state: ScannerState, kind: TokenKind) = emit(state, 2, kind)

  /** Report `code` at the current char and emit it as a one-char Error token. */
  private def errorChar(state: ScannerState, code: DiagCode, msg: String, reporter: Reporter): (ScannerState, Token) =
    reporter.error(code, Span(state.pos, state.pos + 1), msg)
    single(state, TokenKind.Error)

  /** Close-bracket production. Folds pos / lastKind / bracketStack into
    * one `state.copy` per token.
    */
  private def closeBracket(
      state: ScannerState,
      kind: TokenKind,
      expected: Char,
      reporter: Reporter
  ): (ScannerState, Token) =
    val start = state.pos
    val nextStack = state.bracketStack match
      case OpenBracket(top, _) :: rest if top == expected => rest
      case _                                              =>
        val tag = state.bracketStack match
          case OpenBracket(top, _) :: _ => s"`$top`"
          case Nil                      => "empty"
        reporter.error(
          DiagCode.E005,
          Span(start, start + 1),
          s"unmatched closing bracket — expected to close `$expected` but bracket stack is $tag"
        )
        state.bracketStack

    val inner = state.bracketStack match
      case OpenBracket(top, _) :: _ if top == expected => closeInnerLevels(state)
      case _                                           => state
    (
      inner.copy(pos = start + 1, lastKind = kind, bracketStack = nextStack),
      Token(Span(start, start + 1), kind)
    )

  /** Grammar A.3 at a `,`: as [[closeInnerLevels]], except between the names of a `TypeParamsHint` (`fn id<A, B>`),
    * the one `,` a body may hold outside a bracket of its own; it closes nothing.
    */
  private def closeAtComma(state: ScannerState, source: SourceFile): ScannerState =
    if state.isInsideSuppressedBrackets || state.bracketStack.isEmpty || inTypeParamsHint(state, source)
    then state
    else closeInnerLevels(state)

  /** Whether only names, `,` and spaces (line ends too) lie between the `,` at the cursor and a `<` after `fn name`. */
  private def inTypeParamsHint(state: ScannerState, source: SourceFile): Boolean =
    val content = source.content
    @tailrec def back(i: Int): Int =
      if i > 0 &&
        (isIdentPart(content.charAt(i - 1)) || content.charAt(i - 1) == ',' || content.charAt(i - 1).isWhitespace)
      then back(i - 1)
      else i
    val lt = back(state.pos) - 1
    lt >= 0 && content.charAt(lt) == '<' &&
    fnNameBefore.matcher(content).region(content.lastIndexOf('\n', lt) + 1, lt).find()

  /** `fn name` at the end of the region (the line before a `TypeParamsHint`'s `<`). */
  private val fnNameBefore = java.util.regex.Pattern.compile("""(?:^|\W)fn\s+[a-z_]\w*\s*$""")

  /** Grammar A.3: a body opened inside the innermost bracket ends at the `,` or closing token the bracket waits for.
    * Its indent levels close there, a DEDENT each before the token, so none is left for what follows.
    */
  private def closeInnerLevels(state: ScannerState): ScannerState =
    val inner = state.bracketStack match
      case OpenBracket(_, depth) :: _ => (state.indentStack.length - depth).max(0)
      case Nil                        => 0
    if inner == 0 then state
    else
      val closed = (1 to inner).foldLeft(state)((st, _) =>
        st.enqueue(Token(Span(state.pos, state.pos), TokenKind.Dedent))
      )
      closed.copy(indentStack = state.indentStack.drop(inner))

  /** An identifier; in the standard library also one that starts with `$`, which no program can write. */
  private def scanIdent(state: ScannerState, source: SourceFile): (ScannerState, Token) =
    val start = state.pos
    val end = skipWhile(source.content, start + 1, source.length)(isIdentPart)
    val sp = Span(start, end)
    val tok = Tokens.keywordAt(source.content, start, end) match
      case Some(kind) => Token(sp, kind)
      case None       =>
        val text = source.slice(start, end)
        Token(sp, if text.charAt(0).isUpper then TokenKind.UpperIdent else TokenKind.LowerIdent, text)
    (state.copy(pos = end, lastKind = tok.kind), tok)

  /** `prefix"…"`, whose quote is at `quote`: one token, its text the source's. */
  private def interpolated(source: SourceFile, state: ScannerState, quote: Int, errors: Reporter) =
    val end = Interpolations.end(source.content, quote + 1, List('$'))
    val span = Span(state.pos, end.abs)
    val tok =
      if end >= 0 then Token(span, TokenKind.InterpolatedLit, source.slice(state.pos, end))
      else
        errors.error(Quote.Str.code, span, Quote.Str.lineMessage, Quote.Str.lineSuggestion)
        Token(span, TokenKind.StringLit)
    (state.copy(pos = end.abs, lastKind = tok.kind), tok)

  /** The tokens from `from` until `until`, a part of one line, and an EOF. */
  private[parsing] def region(source: SourceFile, from: Int, until: Int, reporter: Reporter): Array[Token] =
    val part = SourceFile(source.path, source.slice(0, until), source.library, source.invalid, source.tagged)
    inFile(source, tokens(initialState.copy(pos = from), part, reporter).toArray)

  private def tokens(from: ScannerState, source: SourceFile, reporter: Reporter): Iterator[Token] =
    Iterator.unfold(from) { st =>
      if st.lastKind == TokenKind.Eof then None
      else
        val (next, tok) = step(st, source, reporter)
        Some((tok, next))
    }

  /** The tokens of a library's or a tagged multi-file package's source carry it in their spans. */
  private def inFile(source: SourceFile, tokens: Array[Token]): Array[Token] =
    if source.library || source.tagged then
      val file = Some(source)
      tokens.mapInPlace(t => t.edit(_.span.file := file))
    else tokens

  private def scanNumber(state: ScannerState, source: SourceFile): (ScannerState, Token) =
    def digits(from: Int) = skipWhile(source.content, from, source.length)(_.isDigit)
    val start = state.pos
    val intEnd = digits(start)

    /** Float? '.' followed by another digit. Don't eat `5.foo` — that's
      * an integer 5 followed by `.foo`, not a float "5." followed by `foo`.
      */
    val fracEnd =
      if peekChar(source, intEnd) == '.' && peekChar(source, intEnd + 1).isDigit then digits(intEnd + 1) else intEnd

    /** An exponent: `e` or `E`, a sign or none, and a digit. `2e` is 2 followed by the name `e`. */
    val power = fracEnd + 1 + (if "+-".contains(peekChar(source, fracEnd + 1)) then 1 else 0)
    val end =
      if "eE".contains(peekChar(source, fracEnd)) && peekChar(source, power).isDigit then digits(power) else fracEnd
    val kind = if end == intEnd then TokenKind.IntLit else TokenKind.FloatLit
    (state.copy(pos = end, lastKind = kind), Token(Span(start, end), kind, source.slice(start, end)))

  /** Result of scanning a quoted (string or char) body. `closed = true` for
    * both the normal terminator-found case AND the bail-out cases (newline
    * mid-literal). EOF mid-literal returns `closed = false` so callers can
    * emit the "at end of input" variant of the error.
    */
  final private case class QuotedBody(pos: Int, lexeme: String, closed: Boolean)

  /** Scan the body of the `q` literal that opens at `start`, up to its
    * terminator, translating escapes; an unknown escape is E006, a line
    * end before the terminator is `q.code`. The lexeme accumulates in a
    * StringBuilder local to `loop`: a `List` of chars allocated a cell
    * per character, which dominated the literal-heavy benchmark.
    */
  private def scanQuotedBody(source: SourceFile, start: Int, q: Quote, reporter: Reporter): QuotedBody =
    @tailrec
    def loop(i: Int, buf: StringBuilder): QuotedBody =
      if i >= source.length then QuotedBody(i, buf.toString, closed = false)
      else
        val c = source.content.charAt(i)
        if c == q.terminator then
          QuotedBody(i + 1, buf.toString, closed = true)
        else if c == '\\' && i + 1 < source.length then
          val esc = source.content.charAt(i + 1)
          buf += escape(esc, i, reporter)
          loop(i + 2, buf)
        else if c == '\n' then
          reporter.error(q.code, Span(start, i), q.lineMessage, q.lineSuggestion)
          QuotedBody(i, buf.toString, closed = true)
        else
          buf += c
          loop(i + 1, buf)
    loop(start + 1, new StringBuilder)

  /** The character that `\c`, at `at`, stands for. */
  private[parsing] def escape(c: Char, at: Int, reporter: Reporter): Char =
    if !stdEscapes.contains(c) then reporter.error(DiagCode.E006, Span(at, at + 2), s"unknown escape sequence `\\$c`")
    stdEscapes.getOrElse(c, c)

  /** The character each standard escape `\c` stands for. */
  private val stdEscapes: Map[Char, Char] =
    Map('n' -> '\n', 't' -> '\t', 'r' -> '\r', '\\' -> '\\', '"' -> '"', '\'' -> '\'', '0' -> ' ')

  /** Per-literal settings for quoted tokens. */
  private enum Quote(
      val terminator: Char,
      val kind: TokenKind,
      val code: DiagCode,
      val noun: String,
      val lineMessage: String,
      val lineSuggestion: Option[String]
  ):
    case Str
        extends Quote(
          '"',
          TokenKind.StringLit,
          DiagCode.E007,
          "string",
          "unterminated string literal — closing `\"` missing on this line",
          Some("string literals must close on the same line in v0.4.5")
        )
    case Chr extends Quote('\'', TokenKind.CharLit, DiagCode.E008, "char", "unterminated char literal", None)

  private def scanQuoted(state: ScannerState, source: SourceFile, q: Quote, reporter: Reporter): (ScannerState, Token) =
    val start = state.pos
    val body = scanQuotedBody(source, start, q, reporter)
    val span = Span(start, body.pos)
    if !body.closed then reporter.error(q.code, span, s"unterminated ${q.noun} literal at end of input")
    if q == Quote.Chr && body.lexeme.length != 1 then
      reporter.error(
        DiagCode.E009,
        span,
        s"char literal must contain exactly one character (got ${body.lexeme.length})"
      )
    (state.copy(pos = body.pos, lastKind = q.kind), Token(span, q.kind, body.lexeme))

  private def peekChar(source: SourceFile, i: Int): Char =
    if i < source.length then source.content.charAt(i) else ' '

  private def isIdentStart(c: Char): Boolean = c.isLetter || c == '_'

end Scanner

/** The token stream of one source, produced once at construction by
  * `Iterator.unfold` over `ScannerState`. Eager materialisation keeps
  * reporter side effects firing exactly once and gives `tokenize` and
  * `triviaTable` a shared source of truth.
  */
final class Scanner(val source: SourceFile, val reporter: Reporter):
  import Scanner.initialState

  /** Bytes that are not UTF-8 (`SourceFile.fromPath`), each one `E004` where it stands; `step` skips them. */
  source.invalid.foreach(at => reporter.error(DiagCode.E004, Span(at, at + 1), "bytes that are not UTF-8"))

  /** Termination: once a step has emitted EOF, the resulting state
    * carries `lastKind = TokenKind.Eof`, so the next iteration short-
    * circuits. Encoding "done" in the state itself avoids the per-step
    * `Option[ScannerState]` boxing the unfold would otherwise incur.
    * Materialised straight into an Array: the parser indexes it directly,
    * so a Vector would only be built to be copied. Never mutated after
    * construction; `tokenize()` exposes it through a read-only ArraySeq view.
    */
  private val tokens: Array[Token] =
    /** Presized (the examples corpus averages ~6.4 chars per token) so the
      * builder does not regrow while scanning.
      */
    val buf = Array.newBuilder[Token]
    buf.sizeHint(source.length / 5 + 16)
    Scanner.tokens(initialState, source, reporter).foreach(buf.addOne)
    Scanner.inFile(source, buf.result())

  def tokenize(): Seq[Token] = scala.collection.immutable.ArraySeq.unsafeWrapArray(tokens)

  /** The token array itself, for the parser's O(1) indexing. Read-only by contract. */
  private[parsing] def tokenArray: Array[Token] = tokens

  /** Trivia table keyed on real-token start offsets, built on each call. */
  def triviaTable: TriviaTable =
    val content = source.content
    val (_, table) = tokens.foldLeft((0, Map.empty[Int, List[Trivia]])) {
      case ((prevEnd, acc), tok) =>
        val s = tok.span.start
        val e = tok.span.end

        /** Zero-width (synthetic) tokens carry no trivia. */
        if s >= e then (prevEnd, acc)
        else if s - prevEnd >= 2 then
          val events = collectTrivia(content, prevEnd, s, Nil)
          val acc1 = if events.nonEmpty then acc.updated(s, events) else acc
          (e, acc1)
        else (e, acc)
    }
    TriviaTable.from(table)

  /** Walk `[i, end)` of `content` collecting `//`-comments and runs of
    * two or more `\n`s. Inline whitespace is ignored (recoverable from
    * token spans). Single newlines are already represented by
    * NEWLINE / DEDENT tokens. The accumulator is reversed at the
    * terminating branch so events come out in source order.
    */
  @tailrec
  private def collectTrivia(
      content: String,
      i: Int,
      end: Int,
      acc: List[Trivia]
  ): List[Trivia] =
    if i >= end then acc.reverse
    else
      val c = content.charAt(i)
      if c == '/' && i + 1 < end && content.charAt(i + 1) == '/' then
        val cmtEnd = Scanner.skipWhile(content, i, end)(_ != '\n')
        val ev = Trivia.LineComment(Span(i, cmtEnd), content.substring(i, cmtEnd))
        collectTrivia(content, cmtEnd, end, ev :: acc)
      else if c == '\n' then
        val nlEnd = Scanner.skipWhile(content, i, end)(_ == '\n')
        val nlCount = nlEnd - i

        /** Blank lines = newlines minus the one already represented by
          * the NEWLINE / DEDENT token. >= 1 blank line is worth recording.
          */
        val acc1 =
          if nlCount >= 2 then Trivia.BlankLines(Span(i, nlEnd), nlCount - 1) :: acc
          else acc
        collectTrivia(content, nlEnd, end, acc1)
      else
        collectTrivia(content, i + 1, end, acc)

end Scanner
