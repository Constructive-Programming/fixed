package fixed.parsing

import scala.annotation.tailrec
import scala.collection.immutable.BitSet

import cats.Monoid
import cats.data.NonEmptyList
import fixed.ast.Tree
import fixed.diagnostics.{DiagCode, Reporter}
import fixed.source.{SourceFile, Span}

/** Hand-written recursive-descent parser. The core is pure: every production is a
  * `ParserState => Parsed[A]` rule, with `Reporter` as a context parameter (the only impurity), and
  * `ParserState` carries the token cursor, the recovery-anchor stack and the owed-DEDENT count.
  * Productions live in `DeclParsers`, `TypeParsers` and `ExprParsers`; this file holds the state,
  * combinators, recovery and entry points. A production that owns a synchronisation context pushes
  * anchors with `withAnchors` and calls `syncToAnchors` on failure (`spec/syntax_grammar.ebnf`
  * Appendix A.1). Unfinished productions (`mod`, `pub`, …) report "not yet implemented" and leave a
  * `Trees.Error` gap.
  */
object Parser:
  import DeclParsers.parseTopItem

  /** The vocabulary every parser file needs, re-exported so `DeclParsers`, `TypeParsers` and `ExprParsers` import only `Parser.*`. */
  export fixed.ast.{Tree, Trees}
  export fixed.diagnostics.{DiagCode, Reporter}
  export fixed.source.Span

  /** Parser state. All mutation is replaced by `copy` of this case
    * class. `tokens` is the full materialised token stream; `idx` is
    * the cursor; `anchors` is the recovery frame stack (innermost
    * first); `owedDedents` counts off-side DEDENTs that were exited
    * bracket-aware but not yet drained (see comment on `addOwed`
    * below); `conditionEnd` is the index of the `->` that ends the
    * `suchThat` condition being read, which is no lambda's. */
  final case class ParserState(
      tokens: Array[Token],
      idx: Int,
      anchors: List[BitSet],
      owedDedents: Int,
      conditionEnd: Int = -1
  ):
    /** The current (next un-consumed) token. Always available — the
      * scanner has appended a final EOF to `tokens`. */
    inline def current: Token =
      if idx < tokens.length then tokens(idx)
      else tokens(tokens.length - 1)

    /** Peek the token `n` ahead of `current` (n=0 means current). */
    inline def peek(n: Int): Token =
      val j = idx + n
      if j < tokens.length then tokens(j)
      else tokens(tokens.length - 1)

    inline def advance: ParserState = copy(idx = idx + 1)

    /** Push a new anchor frame for a production. */
    def pushAnchors(a: BitSet): ParserState =
      copy(anchors = a :: anchors)

    /** Pop the innermost anchor frame on production exit. */
    def popAnchors: ParserState = anchors match
      case _ :: rest => copy(anchors = rest)
      case Nil       => this

    /** Increment the implicit-dedent counter — see the field comment
      * for the bookkeeping invariant. */
    def addOwed: ParserState = copy(owedDedents = owedDedents + 1)

    /** Decrement the implicit-dedent counter when a draining DEDENT
      * is consumed. */
    def consumeOwed: ParserState = copy(owedDedents = owedDedents - 1)

    /** True iff `k` is `,` / `)` / `]` / `}` AND an *outer* anchor
      * frame (any frame except the innermost) is waiting for it. Used
      * by indented-block productions (parseBlock, parseMatchCases,
      * parseDoStmts, parseHandlerClauses) to terminate an
      * implicitly-opened off-side body when the enclosing bracketed
      * production would otherwise see noise after an item. See
      * `spec/syntax_grammar.ebnf` "Re-enabling the off-side rule
      * inside brackets".
      *
      * `.drop(1)` skips the innermost frame — the one belonging to
      * *this* production — so the function answers "does some
      * enclosing production need this token?" rather than "does
      * anyone, including me?". */
    def isOuterBracketWaiter(k: TokenKind): Boolean =
      (k == TokenKind.Comma || k == TokenKind.RParen
        || k == TokenKind.RBracket || k == TokenKind.RBrace)
        && anchors.drop(1).exists(_.contains(k.ordinal))

  end ParserState

  /** Result of a single production: the new state plus the produced value. */
  type Parsed[A] = (ParserState, A)

  /** A production: parse from a state, reporting into `Reporter`. */
  type Rule[A] = ParserState => Parsed[A]

  def initialState(tokens: Array[Token]): ParserState =
    ParserState(tokens = tokens, idx = 0, anchors = Nil, owedDedents = 0)

  private[parsing] inline def consume(s: ParserState): Parsed[Token] =
    (s.advance, s.current)

  private[parsing] inline def accept(s: ParserState, kind: TokenKind): (ParserState, Option[Token]) =
    if s.current.kind == kind then
      val (s1, t) = consume(s)
      (s1, Some(t))
    else (s, None)

  /** `kind rest`: expect the leading keyword, then hand the state after it
    * and the keyword token (for spans) to `rest`.
    */
  extension (s: ParserState)
    private[parsing] inline def afterKeyword[A](
        kind: TokenKind,
        what: String
    )(inline rest: (ParserState, Token) => Parsed[A])(
        using Reporter
    ): Parsed[A] =
      val (s1, tok) = expect(s, kind, what)
      rest(s1, tok)

  /** Optional pieces that default to the monoid's empty value (e.g. `Nil`). */
  extension [A: Monoid](s: ParserState)
    /** `kind p`?, consuming `kind`; empty when `kind` is absent. */
    private[parsing] inline def optionalOrEmpty(kind: TokenKind)(inline p: Rule[A]): Parsed[A] =
      val (s1, a) = s.optionally(kind)(p)
      (s1, a.getOrElse(Monoid[A].empty))

    /** `p` if `current` is `kind` (not consumed; `p` starts there), else empty. */
    private[parsing] inline def whenAtOrEmpty(kind: TokenKind)(inline p: Rule[A]): Parsed[A] =
      if s.current.kind == kind then p(s) else (s, Monoid[A].empty)

  /** item (sep item)* — one or more, so the result is non-empty by type. */
  private[parsing] inline def parseSepBy1[A](
      s0: ParserState,
      sep: TokenKind
  )(inline item: Rule[A]): Parsed[NonEmptyList[A]] =
    parseSepBy1Until(s0, sep)(item)(identity, _ => false)

  /** `parseSepBy1` with hooks run after each separator: `afterSep` adjusts the
    * state (e.g. drains trivia), and `stop` ends the list there (e.g. a
    * trailing `,` before the closing bracket).
    */
  private[parsing] inline def parseSepBy1Until[A](s0: ParserState, sep: TokenKind)(inline item: Rule[A])(
      inline afterSep: ParserState => ParserState,
      inline stop: ParserState => Boolean
  ): Parsed[NonEmptyList[A]] =
    val (s1, head) = item(s0)
    @tailrec
    def loop(st: ParserState, acc: List[A]): Parsed[List[A]] =
      accept(st, sep) match
        case (st1, Some(_)) =>
          val st2 = afterSep(st1)
          if stop(st2) then (st2, acc.reverse)
          else
            val (st3, a) = item(st2)
            loop(st3, a :: acc)
        case (st1, None) => (st1, acc.reverse)
    val (s2, tail) = loop(s1, Nil)
    (s2, NonEmptyList(head, tail))

  /** `kind p`?  If `current` is `kind`, consume it and run `p`; else no-op. */
  extension (s: ParserState)
    private[parsing] inline def optionally[A](kind: TokenKind)(
        inline p: Rule[A]
    ): Parsed[Option[A]] =
      accept(s, kind) match
        case (s1, Some(_)) =>
          val (s2, a) = p(s1); (s2, Some(a))
        case (s1, None) => (s1, None)

  /** Consume `current` if it matches `kind`; otherwise emit an error
    * and return a synthetic token with span at the current position so
    * the caller can continue building a tree.
    */
  private[parsing] def expect(
      s: ParserState,
      kind: TokenKind,
      what: String
  )(using Reporter): Parsed[Token] =
    if s.current.kind == kind then consume(s)
    else
      reportExpected(s, DiagCode.P001, s"$what (token $kind)", None)
      (s, Token(s.current.span.copy(end = s.current.span.start), kind))

  /** Report "expected `what`, got …" at `current`. */
  private[parsing] def reportExpected(
      s: ParserState,
      code: DiagCode,
      what: String,
      hint: Option[String]
  )(using reporter: Reporter): Unit =
    reporter.error(code, s.current.span, s"expected $what, got ${s.current.kind}${describeLexeme(s.current)}", hint)

  /** `reportExpected`, then skip that one token and return its span for the caller's placeholder node. */
  extension (s: ParserState)
    private[parsing] def errorSkip(code: DiagCode, what: String)(using Reporter): Parsed[Span] =
      reportExpected(s, code, what, None)
      (s.advance, s.current.span)

  /** `reportExpected`, then sync to the next anchor and return an `Error` node spanning the skipped region. */
  extension (s: ParserState)
    private[parsing] def errorSync(code: DiagCode, what: String, hint: Option[String] = None)(using
        Reporter
    ): Parsed[Tree] =
      reportExpected(s, code, what, hint)
      val s1 = syncToAnchors(s)
      (s1, Trees.Error(Nil, span(s.current.span, s1.current.span)))

  private[parsing] def describeLexeme(t: Token): String =
    if t.lexeme.isEmpty then "" else s" `${t.lexeme}`"

  /** Combine two spans. */
  private[parsing] def span(start: Span, end: Span): Span =
    start.copy(end = end.end)

  /** Skip zero or more NEWLINEs at the current position. */
  @tailrec
  private[parsing] def skipNewlines(s: ParserState): ParserState =
    if s.current.kind == TokenKind.Newline then skipNewlines(s.advance)
    else s

  /** Run `body` with `anchors` pushed; pop the frame on the way out. */
  private[parsing] inline def withAnchors[A](
      s: ParserState,
      anchors: BitSet
  )(body: ParserState => Parsed[A]): Parsed[A] =
    val (s1, a) = body(s.pushAnchors(anchors))
    (s1.popAnchors, a)

  /** Skip until `current.kind` is in the innermost active anchor frame
    * or EOF. Does NOT consume the anchor — the caller resumes from it. */
  @tailrec
  private[parsing] def syncToAnchors(s: ParserState): ParserState =
    s.anchors.headOption match
      case None        => s
      case Some(inner) =>
        if s.current.kind == TokenKind.Eof || inner.contains(s.current.kind.ordinal) then s
        else syncToAnchors(s.advance)

  /** The column (1-based) of the first token on the line of `offset`. */
  private[parsing] def lineIndent(offset: Int)(using reporter: Reporter): Int =
    val src = reporter.source
    val start = src.lineOffsets(src.lineOf(offset) - 1)
    src.content.indexWhere(_ != ' ', start) - start + 1

  /** Skip what stands on indented lines, and their DEDENTs: a declaration starts in column 1. */
  @tailrec
  private def skipIndented(s: ParserState)(using Reporter): ParserState =
    val kind = s.current.kind
    if kind == TokenKind.Eof || (kind != TokenKind.Dedent && lineIndent(s.current.span.start) == 1) then s
    else skipIndented(s.advance)

  /** True where a construct that ends with its line, on a line indented at `indent`, has ended:
    * at EOF, a DEDENT, a [[waited]] token, or a token at column `indent` or less, which starts a
    * line indented no deeper: a NEWLINE (its span is the next line's first token), or a token on
    * such a line that an open bracket kept the NEWLINE from.
    */
  private def atLineEnd(s: ParserState, indent: Int)(using reporter: Reporter): Boolean =
    s.current.kind match
      case TokenKind.Eof | TokenKind.Dedent => true
      case _ => reporter.source.lineColumn(s.current.span.start)._2 <= indent || waited(s)

  /** A `,` or closing bracket that an enclosing production waits for. */
  private def waited(s: ParserState): Boolean = s.current.kind match
    case k @ (TokenKind.Comma | TokenKind.RParen | TokenKind.RBracket | TokenKind.RBrace) =>
      s.anchors.exists(_.contains(k.ordinal))
    case _ => false

  /** End a construct at [[atLineEnd]]; otherwise report what follows it, on its line or on
    * lines indented deeper, as one `code` and skip it, taking INDENT/DEDENT pairs whole. A
    * [[waited]] token inside such a pair stops the skip too, and the DEDENTs still open are
    * owed (as in [[parseIndentedBody]]).
    */
  private[parsing] def expectLineEnd(s: ParserState, indent: Int, code: DiagCode, what: String, hint: String)(using
      Reporter
  ): ParserState =
    @tailrec def skip(st: ParserState, depth: Int): ParserState = st.current.kind match
      case TokenKind.Eof                            => st
      case TokenKind.Indent                         => skip(st.advance, depth + 1)
      case TokenKind.Dedent if depth > 0            => skip(st.advance, depth - 1)
      case _ if depth == 0 && atLineEnd(st, indent) => st
      case _ if waited(st)                          => (1 to depth).foldLeft(st)((owing, _) => owing.addOwed)
      case _                                        => skip(st.advance, depth)
    if atLineEnd(s, indent) then s
    else
      reportExpected(skipNewlines(s), code, what, Some(hint))
      skip(s, 0)

  /** Count of DEDENT tokens that an inner block-style parser exited
    * bracket-aware (without consuming a matching DEDENT). The scanner
    * will eventually emit those DEDENTs when the indent stack collapses
    * — typically several blocks later, when a less-indented physical
    * line fires the line-end transition. Block-style parsers drain
    * these owed DEDENTs *before* expecting their own, otherwise the
    * owed DEDENTs masquerade as the wrong block's terminator and a
    * real DEDENT leaks out into a paren-expecting context.
    */
  @tailrec
  private[parsing] def absorbOwedDedents(s: ParserState): ParserState =
    if s.owedDedents > 0 && s.current.kind == TokenKind.Dedent then
      absorbOwedDedents(s.advance.consumeOwed)
    else s

  /** Drive an `INDENT item* DEDENT` body: `parseStep` folds each item into the accumulator
    * (returning `acc` unchanged records a recovered, dropped item). Ends on DEDENT, EOF or an
    * outer-bracket waiter (an implicit off-side body inside an argument list); NEWLINEs between items
    * are skipped and owed DEDENTs drained. Item dispatch and per-item diagnostics (P011, P018) live in
    * the callers' `parseStep`.
    */
  private[parsing] def parseIndentedBody[A](
      s0: ParserState,
      acc0: A
  )(parseStep: (ParserState, A) => Parsed[A])(using Reporter): Parsed[A] =
    val (s1, _) = expect(s0, TokenKind.Indent, "INDENT")
    val s2 = skipNewlines(s1)
    val (s3, acc) = withAnchors(s2, Anchors.blockBody) { st =>
      @tailrec
      def loop(state: ParserState, acc: A): Parsed[A] =
        if state.current.kind == TokenKind.Dedent
          || state.current.kind == TokenKind.Eof
          || state.isOuterBracketWaiter(state.current.kind)
        then (state, acc)
        else
          val (state1, acc1) = parseStep(state, acc)
          val state2 = skipNewlines(state1)
          loop(state2, acc1)
      loop(st, acc0)
    }
    val s4 = absorbOwedDedents(s3)
    val (s5, dedOpt) = accept(s4, TokenKind.Dedent)
    val s6 = if dedOpt.isDefined then s5 else s5.addOwed
    (s6, acc)

  private[parsing] object Anchors:
    /** Top-level item starts: keywords that begin a top-level production
      * plus UpperIdent (head of a `T satisfies …` decl) and EOF. NEWLINE
      * is a separator, not a starter, so it is not an anchor here. */
    val topLevel: BitSet = Tokens.kinds(
      TokenKind.KwUse,
      TokenKind.KwFn,
      TokenKind.KwFip,
      TokenKind.KwLet,
      TokenKind.KwCap,
      TokenKind.KwData,
      TokenKind.KwEffect,
      TokenKind.KwLinear,
      TokenKind.KwAffine,
      TokenKind.KwMultishot,
      TokenKind.KwType,
      TokenKind.KwMod,
      TokenKind.KwPub,
      TokenKind.KwProp,
      TokenKind.UpperIdent,
      TokenKind.Eof
    )

    val blockBody: BitSet = Tokens.kinds(TokenKind.Newline, TokenKind.Dedent)

    /** Anything that can plausibly follow a type. Arrow is included so a
      * partial atom can sync forward and let `parseArrowType` resume. */
    val typeExpr: BitSet = Tokens.kinds(
      TokenKind.Comma,
      TokenKind.RParen,
      TokenKind.RBracket,
      TokenKind.Newline,
      TokenKind.Dedent,
      TokenKind.Eq,
      TokenKind.Arrow,
      TokenKind.KwWith
    )
  end Anchors

  def parseCompilationUnit(s0: ParserState)(using reporter: Reporter): Parsed[Tree] =
    val s1 = skipNewlines(s0)
    val (s2, items) = withAnchors(s1, Anchors.topLevel) { st =>
      /** Items at top level are separated by NEWLINE; allow blank lines. An item that parsed
        * without error must end with its line; after one with an error, its own recovery decides, and what
        * is left on indented lines belongs to it.
        */
      @tailrec
      def loop(state: ParserState, acc: List[Tree]): Parsed[List[Tree]] =
        if state.current.kind == TokenKind.Eof then (state, acc.reverse)
        else
          val errors = reporter.errorCount
          val (state1, item) = parseTopItem(state)
          val state2 = skipNewlines(
            if reporter.errorCount > errors then skipIndented(state1)
            else
              expectLineEnd(
                state1,
                1,
                DiagCode.P001,
                "the end of the line after a declaration",
                "a declaration ends with its line, and the next one starts in column 1; " +
                  "an indented line belongs to a body after `:` or `=`"
              )
          )
          loop(state2, item :: acc)
      loop(st, Nil)
    }
    val endSpan = s2.current.span
    (s2, Trees.CompilationUnit(items, span(s0.current.span, endSpan)))

  /** Drain trivia tokens between comma-list items inside brackets.
    * NEWLINEs are noise inside parens — always drain. DEDENTs are ours
    * to consume only when the matching block exited bracket-aware
    * (`owedDedents > 0`); a real outer DEDENT would otherwise be
    * silently swallowed on a recovery path. */
  @tailrec
  private[parsing] def drainListSeparators(s: ParserState): ParserState =
    s.current.kind match
      case TokenKind.Newline                     => drainListSeparators(s.advance)
      case TokenKind.Dedent if s.owedDedents > 0 =>
        drainListSeparators(s.advance.consumeOwed)
      case _ => s

  /** Bracket pairs that delimit comma lists. `what` strings are the
    * `expect` descriptions, built once per case.
    */
  private[parsing] enum Bracket(
      val open: TokenKind,
      val openLexeme: String,
      val close: TokenKind,
      val closeLexeme: String
  ):
    case Paren extends Bracket(TokenKind.LParen, "(", TokenKind.RParen, ")")
    case Square extends Bracket(TokenKind.LBracket, "[", TokenKind.RBracket, "]")
    case Brace extends Bracket(TokenKind.LBrace, "{", TokenKind.RBrace, "}")
    case Angle extends Bracket(TokenKind.Lt, "<", TokenKind.Gt, ">")
    val openWhat: String = s"`$openLexeme`"
    val closeWhat: String = s"`$closeLexeme`"

  /** `recover` for `Tree` lists: wrap the partial item in `Trees.Error`. */
  private[parsing] val asError: (Tree, Span) => Tree = (t, sp) => Trees.Error(List(t), sp)

  /** open item ("," item)* ","? close. Returns the items and the span from
    * open to close; `recover` is as in [[parseDelimited]].
    */
  private[parsing] inline def bracketed[A](s0: ParserState, b: Bracket, recover: (A, Span) => A = (a: A, _: Span) => a)(
      inline item: Rule[A]
  )(using Reporter): Parsed[(List[A], Span)] =
    val (s1, openTok) = expect(s0, b.open, b.openWhat)
    val (s2, xs) = parseDelimited(s1, b.close, b.closeLexeme, recover)(item)
    val (s3, closeTok) = expect(s2, b.close, b.closeWhat)
    (s3, (xs, span(openTok.span, closeTok.span)))

  /** Parse a comma-separated list of items up to (but not including) `closeKind`; trailing comma
    * admitted. Recovery: if `parseItem` leaves the parser on a token that is neither `,` nor
    * `closeKind`, emit P012, sync to the next such token, and keep `recover(item, itemSpan)`
    * (`asError` for `Tree` lists; [[bracketed]] keeps the partial item by default, since most
    * non-`Tree` items hold their own `Trees.Error` subtrees). `inline` gives each call site a monomorphic loop; a
    * shared version's megamorphic Function3 blocked escape analysis and allocated a lambda per call.
    */
  private[parsing] inline def parseDelimited[A](
      s0: ParserState,
      closeKind: TokenKind,
      closeLexeme: String,
      recover: (A, Span) => A
  )(inline parseItem: Rule[A])(using reporter: Reporter): Parsed[List[A]] =
    val anchors = BitSet.empty.incl(TokenKind.Comma.ordinal).incl(closeKind.ordinal)

    def parseOne(st: ParserState): Parsed[A] =
      val itemStart = st.current.span
      val (st1, item) = parseItem(st)
      val st2 = drainListSeparators(st1)
      if anchors.contains(st2.current.kind.ordinal) || st2.current.kind == TokenKind.Eof then
        (st2, item)
      else
        reporter.error(
          DiagCode.P012,
          st2.current.span,
          s"unexpected ${st2.current.kind}${describeLexeme(st2.current)} in list; expected `,` or `$closeLexeme`",
          Some(s"add `,` to continue or `$closeLexeme` to close the list")
        )
        val st3 = syncToAnchors(st2)
        (st3, recover(item, span(itemStart, st1.current.span)))

    withAnchors(s0, anchors) { st =>
      if st.current.kind == closeKind then (st, Nil)
      else
        val (st1, items) = parseSepBy1Until(st, TokenKind.Comma)(parseOne)(
          drainListSeparators,
          /** trailing comma */
          _.current.kind == closeKind
        )
        (st1, items.toList)
    }

  /** Parse a whole file into a [[ParseResult]] (tree, diagnostics, trivia). Uses a private Reporter
    * internally, so callers need none.
    */
  def parse(source: SourceFile): ParseResult =
    val reporter = new Reporter(source)
    val scanner = new Scanner(source, reporter)
    val (_, tree) = parseCompilationUnit(initialState(scanner.tokenArray))(using reporter)
    ParseResult(tree, reporter.diagnostics.toList, scanner.triviaTable)

  /** Parse `source` as a single expression, reporting into `reporter`; used by tests. */
  def parseExpr(source: SourceFile, reporter: Reporter): Tree =
    val (_, tree) = ExprParsers.parseExpr(initialState(new Scanner(source, reporter).tokenArray))(using reporter)
    tree

end Parser
