package fixed.parsing

import scala.annotation.tailrec

import fixed.ast.ResumptionKind

import Parser.*

/** Declarations: top-level items, fn-like signatures and parameters, blocks, and data / cap / effect / satisfies / type-alias bodies. */
private[parsing] object DeclParsers:
  import ExprParsers.*
  import TypeParsers.*

  /** The token that says which declaration stands at `s`: the one after `rec`, a word that marks a function only before
    * `fn` or `Self`, and an identifier elsewhere.
    */
  private def lead(s: ParserState): TokenKind =
    val next = s.peek(1).kind
    if s.current.lexeme == "rec" && (next == TokenKind.KwFn || next == TokenKind.KwSelf) then next else s.current.kind

  private[parsing] def parseTopItem(s: ParserState)(using reporter: Reporter): Parsed[Tree] = lead(s) match
    case TokenKind.LowerIdent if s.current.lexeme == "singular" && s.peek(1).kind == TokenKind.KwCap =>
      val (next, tree) = parseTopItem(consume(s)._1)
      tree match
        case c: Trees.CapDecl => (next, c.copy(isSingular = true, span = span(s.current.span, c.span)))
        case _                => (next, tree)
    case TokenKind.LowerIdent if atCodata(s) => parseCodataDecl(s)
    case TokenKind.KwUse                     => parseUseDecl(s)
    case TokenKind.KwFn                      => parseFnLike(s, FnKind.Free)
    case TokenKind.KwFip                     => parseFipFn(s)
    case TokenKind.KwLet                     => parseConstant(s)
    case TokenKind.KwCap                     => s.afterKeyword(TokenKind.KwCap, "`cap`")(parseCapDeclRest)
    case TokenKind.KwData                    => parseDataDecl(s)
    case TokenKind.KwEffect | TokenKind.KwLinear | TokenKind.KwAffine | TokenKind.KwMultishot =>
      parseEffectDecl(s)
    case TokenKind.KwType     => parseTypeAlias(s)
    case TokenKind.KwMod      => unsupported(s, "`mod` declaration")
    case TokenKind.KwUsing    => (skipUsing(s, list = true), Trees.Error(Nil, s.current.span))
    case TokenKind.KwPub      => parsePubDecl(s)
    case TokenKind.UpperIdent => parseSatisfiesDecl(s)

    case _ if isPropStart(s) => parsePropDecl(s)

    /** A primitive (LowerIdent) followed by `satisfies` is also a
      * satisfaction declaration (e.g. `u64 satisfies Optional of Self`).
      */
    case TokenKind.LowerIdent if s.peek(1).kind == TokenKind.KwSatisfies =>
      parseSatisfiesDecl(s)
    case _ =>
      /** Unknown token at top level. Emit a diagnostic, then synchronise
        * to the next decl introducer (or EOF). This collapses runs of
        * junk into a single Error item rather than one per stray token.
        */
      val startSpan = s.current.span
      reporter.error(
        DiagCode.P002,
        startSpan,
        s"unexpected token at top level: ${s.current.kind}${describeLexeme(s.current)}",
        Some(
          "expected `use`, `fn`, `let`, `cap`, `data`, `effect`, `linear effect`, `affine effect`, `multishot effect`, `type`, `prop`, `mod`, or `<TypeName> satisfies …`"
        )
      )

      /** syncToAnchors stops at the next anchor (top-level keyword or EOF)
        * without consuming it, so the outer loop dispatches that token to
        * its proper handler.
        */
      val s1 = syncToAnchors(s)
      (s1, Trees.Error(Nil, span(startSpan, s1.current.span)))

  private def parsePubDecl(s0: ParserState)(using reporter: Reporter): Parsed[Tree] =
    val (s1, pubTok) = consume(s0)
    def mark(res: Parsed[Tree]): Parsed[Tree] =
      val (st, tree) = res
      val sp = span(pubTok.span, tree.span)
      val marked = tree match
        case d: Trees.FnDecl        => d.copy(span = sp, isPublic = true)
        case d: Trees.CapDecl       => d.copy(span = sp, isPublic = true)
        case d: Trees.DataDecl      => d.copy(span = sp, isPublic = true)
        case d: Trees.EffectDecl    => d.copy(span = sp, isPublic = true)
        case d: Trees.TypeAlias     => d.copy(span = sp, isPublic = true)
        case d: Trees.SatisfiesDecl => d.copy(span = sp, isPublic = true)
        case other                  => other
      (st, marked)
    lead(s1) match
      case TokenKind.LowerIdent if s1.current.lexeme == "singular" && s1.peek(1).kind == TokenKind.KwCap =>
        mark(parseTopItem(s1))
      case TokenKind.LowerIdent if atCodata(s1) => mark(parseCodataDecl(s1))
      case TokenKind.KwFn                       => mark(parseFnLike(s1, FnKind.Free))
      case TokenKind.KwFip                      => mark(parseFipFn(s1))
      case TokenKind.KwLet                      => mark(parseConstant(s1))
      case TokenKind.KwCap                      => mark(s1.afterKeyword(TokenKind.KwCap, "`cap`")(parseCapDeclRest))
      case TokenKind.KwData                     => mark(parseDataDecl(s1))
      case TokenKind.KwEffect | TokenKind.KwLinear | TokenKind.KwAffine | TokenKind.KwMultishot =>
        mark(parseEffectDecl(s1))
      case TokenKind.KwType                                                 => mark(parseTypeAlias(s1))
      case TokenKind.UpperIdent                                             => mark(parseSatisfiesDecl(s1))
      case TokenKind.LowerIdent if s1.peek(1).kind == TokenKind.KwSatisfies => mark(parseSatisfiesDecl(s1))
      case _                                                                =>
        reporter.error(
          DiagCode.P002,
          pubTok.span,
          s"`pub` cannot precede ${s1.current.kind}${describeLexeme(s1.current)}; expected `fn`, `fip fn`, `let`, `data`, `cap`, `effect`, `linear effect`, `affine effect`, `multishot effect`, `type`, or `<Type> satisfies`",
          Some(
            "`pub` may precede `fn`, `rec fn`, `fip fn`, `let`, `data`, `cap`, `effect`, `linear effect`, `affine effect`, `multishot effect`, `type`, or `<Type> satisfies`"
          )
        )
        (s1, Trees.Error(Nil, pubTok.span))

  private[parsing] def unsupported(s: ParserState, what: String)(using reporter: Reporter): Parsed[Tree] =
    reporter.error(
      DiagCode.P099,
      s.current.span,
      s"$what is not yet implemented",
      Some("file an issue or extend Parsers.scala")
    )
    val (s1, tok) = consume(s)
    (s1, Trees.Error(Nil, tok.span))

  /** A `using` declaration or clause (`spec/type_system.md` Rule 8.4), which is not built: `P099` at `using`, and the
    * satisfaction names after it skipped, a comma list (`list`, the top-level declaration) or one name or a
    * parenthesised list (the postfix clause of a call or a type).
    */
  private[parsing] def skipUsing(s: ParserState, list: Boolean)(using reporter: Reporter): ParserState =
    reporter.error(
      DiagCode.P099,
      s.current.span,
      "`using` (choosing a satisfaction, spec/type_system.md Rule 8.4) is not yet implemented",
      Some("leave the `using` out: the program's one satisfaction of each pair is used")
    )
    val names = Tokens.kinds(TokenKind.UpperIdent, TokenKind.Comma)
    val s1 = s.advance
    def past(st: ParserState) = Iterator.iterate(st)(_.advance).dropWhile(x => names(x.current.kind.ordinal)).next()
    if !list && s1.current.kind == TokenKind.LParen then
      val s2 = past(s1.advance)
      if s2.current.kind == TokenKind.RParen then s2.advance else s2
    else if list then past(s1)
    else if s1.current.kind == TokenKind.UpperIdent then s1.advance
    else s1

  /** UseDecl ::= "use" Path ("satisfies" CapBound)?
    * Path     ::= Ident ("." Ident)* ("." "{" Ident ("," Ident)* ","? "}")?
    * The trailing brace-group is sugar for one import per listed name
    * sharing the dotted prefix; the parser stores them in `selectors`.
    */
  private[parsing] def parseUseDecl(s0: ParserState)(using Reporter): Parsed[Tree] =
    s0.afterKeyword(TokenKind.KwUse, "`use`") { (s1, startTok) =>
      val (s2, head) = parseIdentTextEither(s1)

      /** Walk `.Ident` segments, optionally terminated by `.{ name, ... }`. */
      @tailrec
      def loop(st: ParserState, path: List[String]): (ParserState, List[String], List[String]) =
        if st.current.kind != TokenKind.Dot then (st, path.reverse, Nil)
        else
          val st1 = st.advance
          if st1.current.kind == TokenKind.LBrace then
            val (st2, (sels, _)) = bracketed(st1, Bracket.Brace)(parseIdentTextEither)
            (st2, path.reverse, sels)
          else
            val (st2, seg) = parseIdentTextEither(st1)
            loop(st2, seg :: path)
      val (s3, pathOut, selectors) = loop(s2, head :: Nil)
      val (s4, satisfies) = s3.optionally(TokenKind.KwSatisfies)(parseCapRef)
      val endSpan = s4.current.span
      (s4, Trees.UseDecl(pathOut, selectors, satisfies, span(startTok.span, endSpan)))
    }

  private[parsing] def parseIdentTextEither(s: ParserState)(using Reporter): Parsed[String] =
    s.current.kind match
      case TokenKind.LowerIdent | TokenKind.UpperIdent =>
        val (s1, tok) = consume(s)
        (s1, tok.lexeme)
      case _ =>
        reportExpected(s, DiagCode.P003, "an identifier", None)
        (s, "<error>")

  /** Each `fn` may have `rec` before it, `rec Self.fn` for a static member.
    * FnDecl ::= "fn" LOWER_IDENT TypeParamsHint? FnParamList FnSigTail          (Free)
    * InstanceMethod ::= "fn" LOWER_IDENT TypeParamsHint? FnParamList? FnSigTail (Instance)
    * StaticMethod ::= "Self" "." "fn" LOWER_IDENT TypeParamsHint? FnParamList? FnSigTail (Static)
    */
  /** Which function-shaped declaration to parse, with its diagnostic noun and the node to build. */
  private[parsing] enum FnKind(
      val nameWhat: String,
      val build: (Trees.FnSig, Span) => Trees.FnLike
  ):
    case Free extends FnKind("function name", (sig, at) => Trees.FnDecl(sig, at))
    case Instance extends FnKind("method name", (sig, at) => Trees.InstanceMethod(sig, at))
    case Static extends FnKind("static method name", Trees.StaticMethod.apply)

    /** The leading keyword(s): `fn`, or `Self . fn` for statics. Returns the first token, for the span. */
    def head(s0: ParserState)(using Reporter): Parsed[Token] = this match
      case Static =>
        val (s1, selfTok) = expect(s0, TokenKind.KwSelf, "`Self`")
        val (s2, _) = expect(s1, TokenKind.Dot, "`.`")
        val (s3, _) = expect(s2, TokenKind.KwFn, "`fn`")
        (s3, selfTok)
      case Free | Instance => expect(s0, TokenKind.KwFn, "`fn`")

    /** Free fns require a parameter list; methods may omit it. */
    def params(s: ParserState)(using Reporter): Parsed[List[Trees.FnParam]] = this match
      case Free              => parseFnParamList(s)
      case Instance | Static => s.whenAtOrEmpty(TokenKind.LParen)(parseFnParamList)

  private[parsing] def parseFnLike(s0: ParserState, kind: FnKind)(using Reporter): Parsed[Trees.FnLike] =
    val isRec = lead(s0) != s0.current.kind
    val (s1, startTok) = kind.head(if isRec then s0.advance else s0)
    val (s2, nameTok) = expect(s1, TokenKind.LowerIdent, kind.nameWhat)
    val (s3, typeParamsHint) = parseOptionalTypeParamsHint(s2)
    val (s4, params) = kind.params(s3)
    val (s5, (returnType, withClause, body)) = parseFnSigTail(s4)
    if isRec && body.isEmpty then
      reportExpected(s5, DiagCode.P001, "`=`", Some("`rec` marks a function that calls itself, so it has a body"))
    (
      s5,
      kind.build(
        Trees.FnSig(nameTok.lexeme, typeParamsHint, params, returnType, withClause, body, isRec),
        span(if isRec then s0.current.span else startTok.span, s5.current.span)
      )
    )

  /** ConstDecl ::= "let" LOWER_IDENT ":" TypeExpr "=" FnBody. A package's interface leaves the value of one out. */
  private def parseConstant(s0: ParserState)(using reporter: Reporter): Parsed[Tree] =
    val (s1, letTok) = expect(s0, TokenKind.KwLet, "`let`")
    val (s2, nameTok) = expect(s1, TokenKind.LowerIdent, "constant name")
    val (s3, _) = expect(s2, TokenKind.Colon, "`:` and the constant's type")
    val (s4, tpe) = parseTypeExpr(s3)
    val (s5, body) =
      if reporter.source.library then s4.optionally(TokenKind.Eq)(parseInlineOrBlockExpr)
      else
        val (s, _) = expect(s4, TokenKind.Eq, "`=`")
        val (s5, e) = parseInlineOrBlockExpr(s)
        (s5, Some(e))
    val sig = Trees.FnSig(nameTok.lexeme, Nil, Nil, Some(tpe), None, body)
    (s5, Trees.FnDecl(sig, span(letTok.span, s5.current.span), isConstant = true))

  /** `fip fn ...` or `fip(strict) fn ...` (grammar v0.4.9 `FipModifier`); `strict` is contextual. */
  private[parsing] def parseFipFn(s0: ParserState)(using Reporter): Parsed[Trees.FnLike] =
    val (s1, _) = expect(s0, TokenKind.KwFip, "`fip`")
    val (s2, strict) =
      if s1.current.kind == TokenKind.LParen && s1.peek(1).lexeme == "strict" then
        val (s3, _) = expect(s1.advance, TokenKind.LowerIdent, "`strict`")
        val (s4, _) = expect(s3, TokenKind.RParen, "`)`")
        (s4, true)
      else (s1, false)
    val (s5, fn) = parseFnLike(s2, FnKind.Free)
    fn match
      case d: Trees.FnDecl => (s5, d.copy(fip = Some(if strict then Trees.Fip.Strict else Trees.Fip.Plain)))
      case other           => (s5, other)

  private[parsing] def parseFnParamList(s0: ParserState)(using Reporter): Parsed[List[Trees.FnParam]] =
    val (s1, (params, _)) = bracketed(s0, Bracket.Paren)(parseFnParam)
    (s1, params)

  private[parsing] def parseFieldList(s0: ParserState)(using Reporter): Parsed[List[Trees.FieldDecl]] =
    val (s1, (fields, _)) = bracketed(s0, Bracket.Paren)(parseBinder(_, "field name")(Trees.FieldDecl.apply))
    (s1, fields)

  private[parsing] def parseFnParam(s0: ParserState)(using Reporter): Parsed[Trees.FnParam] =
    val owns = s0.current.lexeme == "consume" && s0.peek(1).kind == TokenKind.LowerIdent
    val start = if owns then consume(s0)._1 else s0
    parseBinder(start, "parameter name", parseRequiredType)((b, sp) => Trees.FnParam(b.copy(isConsume = owns), sp))

  /** `TypeExpr (else EffectBound)?` */
  private def parseRequiredType(s0: ParserState)(using Reporter): Parsed[Tree] =
    val (s1, ty) = parseTypeExpr(s0)
    val (s2, effect) = s1.optionally(TokenKind.KwElse)(parseEffectBound)
    (s2, effect.fold(ty)(e => Trees.OrElse(ty, e, span(s1.current.span, e.span))))

  /** `name : Type (= default)?` */
  private[parsing] def parseBinder[B <: Trees.Binder](
      s0: ParserState,
      what: String,
      tpe: ParserState => Reporter ?=> Parsed[Tree] = parseTypeExpr(_)
  )(
      mk: (Trees.Binding, Span) => B
  )(using Reporter): Parsed[B] =
    val (s1, nameTok) = expect(s0, TokenKind.LowerIdent, what)
    val (s4, (ty, default)) = parseTypedBinderTail(s1, tpe)
    (s4, mk(Trees.Binding(nameTok.lexeme, ty, default), span(nameTok.span, s4.current.span)))

  /** Shared tail of fn decls and cap methods: `(-> TypeExpr)? WithClause? (= FnBody)?`. FnBody is an inline-or-block expression. */
  private[parsing] def parseFnSigTail(s0: ParserState)(using
      Reporter
  ): Parsed[(Option[Tree], Option[Tree], Option[Tree])] =
    val (s1, returnType) = s0.optionally(TokenKind.Arrow)(parseTypeExpr)
    val (s2, withClause) = parseOptionalWithClause(s1)
    val (s3, body) = s2.optionally(TokenKind.Eq)(parseInlineOrBlockExpr)
    (s3, (returnType, withClause, body))

  /** Shared tail of fn params, `of (...)` value params and data fields: `: TypeExpr (= Expr)?`. */
  private[parsing] def parseTypedBinderTail(
      s0: ParserState,
      tpe: ParserState => Reporter ?=> Parsed[Tree] = parseTypeExpr(_)
  )(using Reporter): Parsed[(Tree, Option[Tree])] =
    val (s1, _) = expect(s0, TokenKind.Colon, "`:`")
    val (s2, ty) = tpe(s1)
    val (s3, default) = s2.optionally(TokenKind.Eq)(parseExpr)
    (s3, (ty, default))

  private[parsing] def parseOptionalWithClause(s0: ParserState)(using Reporter): Parsed[Option[Tree]] =
    s0.optionally(TokenKind.KwWith): s1 =>
      val (s2, row) = parseEffectRow(s1)
      (s2, Trees.WithClause(row, row.span))

  private[parsing] def parseEffectRow(s0: ParserState)(using Reporter): Parsed[Tree] =
    val (s1, bounds) = parseSepBy1(s0, TokenKind.Plus)(parseEffectBound)
    if bounds.tail.isEmpty then (s1, bounds.head)
    else (s1, Trees.EffectRow(bounds.toList, span(bounds.head.span, bounds.last.span)))

  /** Parse `INDENT stmt (NEWLINE stmt)* DEDENT` as a Block. Two ways
    * the block can end:
    *   (1) DEDENT — the normal case for top-level fn bodies.
    *   (2) An outer-bracket waiter (`,` / `)` / `]` / `}`) at the body
    *       indent — the body was a re-engaged off-side region inside a
    *       paren-suppressed context (e.g. a multi-line lambda body
    *       inside an arg list). The scanner has not yet emitted DEDENT
    *       at that point; the enclosing `parseDelimited` will drain
    *       the DEDENT once the comma/close is consumed.
    *
    * Recovery: a statement that leaves the parser on a non-anchor,
    * non-bracket-waiter token gets a P011 diagnostic, syncs to the next
    * boundary, and is wrapped in `Trees.Error`. */
  private[parsing] def parseBlock(s0: ParserState)(using Reporter): Parsed[Tree] =
    val (s1, stmts) = parseStatementList(s0, DiagCode.P011, "statement")(parseStatement)
    (s1, Trees.Block(stmts, span(s0.current.span, s1.current.span)))

  /** [[parseMemberList]] in source order. `step` parses one entry, or returns
    * `None` after reporting and recovering from one it rejects.
    */
  extension (s: ParserState)
    private[parsing] inline def memberList[A](inline step: Rule[Option[A]])(using Reporter): Parsed[List[A]] =
      val (s1, items) = parseMemberList(s, List.empty[A]) { (state, acc) =>
        val (state1, item) = step(state)
        (state1, item.fold(acc)(_ :: acc))
      }
      (s1, items.reverse)

  /** The body after a `:` that is an indented block or exactly one `member` on the same line:
    * of a `data`, `cap`, `effect` or `satisfies` declaration (Rule 7.1.b), of a `match`
    * (`MatchCaseList`) and of a `handle` (`HandlerClauseList`). The one member ends with its
    * line, or before `else`, a `:` (`if match x: _ => c: …`) or a `,` or bracket an enclosing production waits for
    * ([[expectLineEnd]]); anything else after it, on its line or on lines indented deeper than
    * the `:` line, is one `P001` and is skipped.
    */
  private[parsing] def parseMemberList[A](
      s0: ParserState,
      acc0: A,
      member: String = "member",
      needsOne: Boolean = false
  )(
      step: (ParserState, A) => Parsed[A]
  )(using Reporter): Parsed[A] =
    if s0.current.kind == TokenKind.Indent then parseIndentedBody(s0, acc0)(step)
    else if needsOne && ends(s0) then
      /** A `match` or `handle` with no case or clause: one error, not one per missing token of a case. */
      summon[Reporter].error(
        DiagCode.P001,
        s0.peek(-1).span,
        s"expected a $member after `:`, on its line or indented below"
      )
      (s0, acc0)
    else
      val (s1, acc) = withAnchors(s0, Anchors.blockBody)(step(_, acc0))
      if s1.current.kind == TokenKind.KwElse || s1.current.kind == TokenKind.Colon then (s1, acc)
      else
        val end = expectLineEnd(
          s1,
          lineIndent(s0.peek(-1).span.start),
          DiagCode.P001,
          "the end of a one-line body",
          s"a body on the `:` line holds one $member; end the line at `:` and indent each $member on its own line"
        )
        (end, acc)

  /** Whether `s` is where a body on the `:` line ends, with no member: its line, `else`, `:`, `,` or a closing bracket. */
  private def ends(s: ParserState): Boolean =
    val k = s.current.kind
    Anchors.blockBody.contains(k.ordinal) || k == TokenKind.Eof || k == TokenKind.KwElse || k == TokenKind.Colon ||
    k == TokenKind.Comma || k == TokenKind.RParen || k == TokenKind.RBracket || k == TokenKind.RBrace

  /** INDENT item (NEWLINE item)* DEDENT, in source order. Each item must end
    * its line; trailing junk is reported as `code` ("unexpected … after
    * `what`"), skipped to the next anchor, and the item wrapped in
    * `Trees.Error`.
    */
  private[parsing] inline def parseStatementList(s0: ParserState, code: DiagCode, what: String)(
      inline item: Rule[Tree]
  )(using reporter: Reporter): Parsed[List[Tree]] =
    val (s1, stmts) = parseIndentedBody(s0, List.empty[Tree]) { (state, acc) =>
      val stmtStart = state.current.span
      val (state1, stmt) = item(state)
      if Anchors.blockBody.contains(state1.current.kind.ordinal)
        || state1.current.kind == TokenKind.Eof
        || state1.isOuterBracketWaiter(state1.current.kind)
      then (state1, stmt :: acc)
      else
        reporter.error(
          code,
          state1.current.span,
          s"unexpected ${state1.current.kind}${describeLexeme(state1.current)} after $what; expected end of line",
          Some("split this expression onto its own line")
        )
        val state2 = syncToAnchors(state1)
        (state2, Trees.Error(List(stmt), span(stmtStart, state2.current.span)) :: acc)
    }
    (s1, stmts.reverse)

  /** Fixed has no statements — every block element is an Expr, with two
    * exceptions admissible in any block:
    *   - `fn name(...) = body` — nested local function.
    *   - `prop name: body` — invariant (used in `fn -> cap` bodies).
    */
  private[parsing] def parseStatement(s: ParserState)(using Reporter): Parsed[Tree] = lead(s) match
    case _ if isPropStart(s) => parsePropDecl(s)
    case TokenKind.KwFip     => parseFipFn(s)
    case TokenKind.KwFn      => parseFnLike(s, FnKind.Free)
    case _                   => parseExpr(s)

  /** DataDecl ::= "data" UPPER_IDENT OfClause? (DataBody | CtorSugar)?
    *   OfClause   ::= "of" (TypeExpr | "(" TypeExpr ("," TypeExpr)* ")")
    *   DataBody   ::= ":" (DataBodyItem | INDENT DataBodyItem+ DEDENT)
    *   CtorSugar  ::= "(" FieldList ")"   — single-variant shorthand
    *
    *   DataBodyItem ::= DataVariant | PropDecl
    *   DataVariant ::= UPPER_IDENT ("(" FieldList ")")?
    *   FieldList   ::= FieldDecl ("," FieldDecl)* ","?
    *   FieldDecl   ::= LOWER_IDENT ":" TypeExpr ("=" Expr)?
    * Without a body the type is empty: no variant, no value (Rule 7.1.a).
    */
  private[parsing] def parseDataDecl(s0: ParserState)(using reporter: Reporter): Parsed[Tree] =
    val (s1, startTok) = expect(s0, TokenKind.KwData, "`data`")
    val (s2, nameTok) = expect(s1, TokenKind.UpperIdent, "data type name")
    val (s3, ofParams) = parseOptionalDataOfClause(s2)
    if s3.current.kind == TokenKind.LParen then
      /** Single-ctor sugar — synthesise one variant with the type's name. */
      val (s4, fields) = parseFieldList(s3)
      val variant = Trees.DataVariant(nameTok.lexeme, fields, span(nameTok.span, s4.current.span))
      val variants = List(ofItself(nameTok.lexeme, ofParams)(variant))
      (s4, Trees.DataDecl(nameTok.lexeme, ofParams, variants, Nil, span(startTok.span, s4.current.span)))
    else if s3.current.kind == TokenKind.Eq || s3.current.kind == TokenKind.LBrace then
      val name = nameTok.lexeme
      val s4 = expectLineEnd(
        s3,
        1,
        DiagCode.P013,
        s"`:` or `(` after `data $name`",
        s"variants follow a `:`, one on the line (`data $name: A`) or one per line indented below it; " +
          s"the fields of a single constructor go in parentheses: `data $name(field: T, ...)`"
      )
      (s4, Trees.DataDecl(name, ofParams, Nil, Nil, span(startTok.span, s4.current.span)))
    else
      val (s4, (written, props)) = s3.optionalOrEmpty(TokenKind.Colon)(parseDataBody)
      val variants = written.map(ofItself(nameTok.lexeme, ofParams))
      (s4, Trees.DataDecl(nameTok.lexeme, ofParams, variants, props, span(startTok.span, s4.current.span)))

  /** `v`, a variant of the data type `name of params`, with that type in the place of each `Self` of its fields' types
    * (`spec/type_system.md` §5.4), and `Self of B` with `B` for the last type parameters.
    */
  private def ofItself(name: String, params: List[Tree])(v: Trees.DataVariant): Trees.DataVariant =
    def in(t: Tree): Tree = t match
      case Trees.SelfType(other, at) =>
        val last = other.toList.flatMap { case Trees.TupleArrowLhs(ts, _) => ts; case one => List(one) }.map(in)
        val own = params.collect {
          case Trees.FnParam(p, _, _, _) => Trees.PrimitiveType(p, at)
          case Trees.NamedAlias(p, _, _) => Trees.TypeRef(p, None, at)
          case Trees.TypeRef(p, _, _)    => Trees.TypeRef(p, None, at)
        }
        val (more, args) = own.foldRight((last.reverse, List.empty[Tree])) {
          case (_: Trees.TypeRef, (b :: rest, all)) => (rest, b :: all)
          case (p, (rest, all))                     => (rest, p :: all)
        }
        val of = args ++ more.reverse match
          case Nil       => None
          case List(one) => Some(one)
          case several   => Some(Trees.TupleArrowLhs(several, at))
        Trees.TypeRef(name, of, at)
      case _ => Trees.mapChildren(t)(in)
    v.copy(fields = v.fields.map(f => f.copy(f.binding.copy(typeAnn = in(f.typeAnn)))))

  /** `codata` is a word like any other but before the name of a type. */
  private def atCodata(s: ParserState): Boolean =
    s.current.lexeme == "codata" && s.peek(1).kind == TokenKind.UpperIdent

  /** CodataDecl  ::= "codata" UPPER_IDENT OfClause? ":" (Observation | INDENT Observation+ DEDENT)
    *   Observation ::= LOWER_IDENT ":" TypeExpr ("with" EffectRow)?
    * A data type of one variant no program can name ([[Trees.codataVariant]]), whose fields are functions.
    */
  private def parseCodataDecl(s0: ParserState)(using reporter: Reporter): Parsed[Tree] =
    val (s1, startTok) = consume(s0)
    val (s2, nameTok) = expect(s1, TokenKind.UpperIdent, "codata type name")
    val (s3, params) = parseOptionalDataOfClause(s2)
    val (s4, _) = expect(s3, TokenKind.Colon, "`:` and the observations of the type")
    val (s5, seen) = parseMemberList(s4, List.empty[Trees.FieldDecl], "member", needsOne = true) { (state, acc) =>
      val (st, field) = parseObservation(state)
      (st, field :: acc)
    }
    val whole = span(startTok.span, s5.current.span)
    val variant = Trees.DataVariant(Trees.codataVariant(nameTok.lexeme), seen.reverse, nameTok.span)
    (s5, Trees.DataDecl(nameTok.lexeme, params, List(ofItself(nameTok.lexeme, params)(variant)), Nil, whole))

  private def parseObservation(s0: ParserState)(using Reporter): Parsed[Trees.FieldDecl] =
    val (s1, nameTok) = expect(s0, TokenKind.LowerIdent, "observation name")
    val (s2, _) = expect(s1, TokenKind.Colon, "`:`")
    val (s3, result) = parseTypeExpr(s2)
    val (s4, row) = parseOptionalWithClause(s3)
    val at = span(nameTok.span, s4.current.span)
    val delayed = Trees.ArrowType(Trees.UnitType(result.span), result, row, at)
    (s4, Trees.FieldDecl(Trees.Binding(nameTok.lexeme, delayed, None), at))

  private[parsing] def parseOptionalDataOfClause(s0: ParserState)(using Reporter): Parsed[List[Tree]] =
    accept(s0, TokenKind.KwOf) match
      case (s1, Some(_)) =>
        if s1.current.kind == TokenKind.LParen then
          val (s2, (params, _)) = bracketed(s1, Bracket.Paren, asError)(parseDataOfItem)
          (s2, params)
        else
          /** Single-item form `of T` — just a TypeExpr; no need to
            * disambiguate OfValueParam (which only appears inside the
            * paren list).
            */
          val (s2, ty) = parseTypeExpr(s1)
          (s2, List(ty))
      case (s1, None) => (s1, Nil)

  /** Inside an `of (...)` clause, each item is one of:
    *   - OfValueParam: `name : TypeExpr (= default)?` — lowered to FnParam.
    *   - LiteralExpr: an Int / Float / String / Char / Bool literal
    *     used as a compile-time argument (e.g. `Bounded of (N, 0, 10)`).
    *   - TypeExpr: any of the type forms (incl. NamedAlias `N is C`).
    */
  private[parsing] def parseDataOfItem(s: ParserState)(using Reporter): Parsed[Tree] =
    if TypeParsers.isNamed(s) then parseFnParam(s)
    else
      s.current.kind match
        case LiteralStart()  => parseAtomExpr(s)
        case TokenKind.Minus => parseUnaryExpr(s)
        case _               =>
          parseTypeExpr(s) match
            /** An effect row as one `of` argument (`Resource of (Console + Log)`): `TypeRef + EffectBound...`. */
            case (s1, Trees.TypeRef(name, ofArg, sp)) if s1.current.kind == TokenKind.Plus =>
              val (s2, rest) = parseSepBy1(s1.advance, TokenKind.Plus)(parseEffectBound)
              (s2, Trees.EffectRow(Trees.EffectBound(name, ofArg, sp) :: rest.toList, span(sp, rest.last.span)))
            case other => other

  /** Internal accumulator for data-body parsing: variants and props are
    * partitioned at dispatch time so consumers never need to re-classify.
    */
  final private case class DataBodyAcc(
      variants: List[Trees.DataVariant],
      props: List[Trees.PropDecl]
  )

  /** Data bodies admit `DataVariant`s and `PropDecl`s. The parser
    * partitions them into separate lists at dispatch time so consumers
    * never need to re-classify.
    */
  private[parsing] def parseDataBody(
      s0: ParserState
  )(using Reporter): Parsed[(List[Trees.DataVariant], List[Trees.PropDecl])] =
    val (s1, acc) = parseMemberList(s0, DataBodyAcc(Nil, Nil)) { (state, acc) =>
      state.current.kind match
        case TokenKind.UpperIdent =>
          val (st1, v) = parseDataVariant(state)
          (st1, acc.copy(variants = v :: acc.variants))
        case _ if isPropStart(state) =>
          val (st1, p) = parsePropDecl(state)
          (st1, acc.copy(props = p :: acc.props))
        case _ =>
          reportExpected(
            state,
            DiagCode.P013,
            "a variant name or `prop`",
            Some("data bodies hold `UpperIdent` variants and `prop` declarations")
          )
          (syncToAnchors(state), acc)
    }
    (s1, (acc.variants.reverse, acc.props.reverse))

  private[parsing] def parseDataVariant(s0: ParserState)(using Reporter): Parsed[Trees.DataVariant] =
    val (s1, nameTok) = expect(s0, TokenKind.UpperIdent, "variant name")
    val (s2, fields) = s1.whenAtOrEmpty(TokenKind.LParen)(parseFieldList)
    (s2, Trees.DataVariant(nameTok.lexeme, fields, span(nameTok.span, s2.current.span)))

  /** CapDecl   ::= "cap" UPPER_IDENT ValueParams? OfClause? ExtendsClause?
    *               (":" (CapMember | INDENT CapBody DEDENT))?
    *   ValueParams  ::= "(" FnParam ("," FnParam)* ","? ")"
    *   OfClause     ::= "of" (TypeExpr | "(" OfItem ("," OfItem)* ")")
    *   ExtendsClause::= "extends" CapBound ("+" CapBound)*
    *   CapBody      ::= CapMember+
    *   CapMember    ::= InstanceMethod | StaticMethod | PropDecl
    *
    * ValueParams is the `cap Between(min: N, max: N) of N: ...` sugar
    * form, which desugars to `fn between(min, max) -> cap of N: ...`.
    * Per v0.3: empty bodies omit the `:` entirely (`cap Locked`).
    * `UPPER_IDENT ValueParams?` — the head of `cap` and `type` declarations.
    */
  private[parsing] def parseNameAndValueParams(s1: ParserState, what: String)(using
      Reporter
  ): Parsed[(Token, List[Trees.FnParam])] =
    val (s2, nameTok) = expect(s1, TokenKind.UpperIdent, what)
    val (s3, valueParams) = s2.whenAtOrEmpty(TokenKind.LParen)(parseFnParamList)
    (s3, (nameTok, valueParams))

  /** After `cap` at top level: `Name ValueParams? OfClause? ExtendsClause? (: CapBody)?`. */
  private[parsing] def parseCapDeclRest(s1: ParserState, startTok: Token)(using Reporter): Parsed[Tree] =
    val (s3, (nameTok, valueParams)) = parseNameAndValueParams(s1, "capability name")
    val (s4, ofParams) = parseOptionalDataOfClause(s3)
    val (s5, extendsList) = s4.optionalOrEmpty(TokenKind.KwExtends)(parseCapBoundChain)
    val (s6, body) = s5.optionalOrEmpty(TokenKind.Colon)(parseCapBody)
    (
      s6,
      Trees.CapDecl(nameTok.lexeme, valueParams, ofParams, extendsList, body, span(startTok.span, s6.current.span))
    )

  private[parsing] def parseCapBody(s0: ParserState)(using Reporter): Parsed[List[Tree]] =
    s0.memberList { state =>
      lead(state) match
        case MethodMember(p) =>
          val (st1, m) = p(state); (st1, Some(m))
        case _ if isPropStart(state) =>
          val (st1, m) = parsePropDecl(state); (st1, Some(m))
        case _ =>
          reportExpected(
            state,
            DiagCode.P014,
            "`fn`, `Self.fn`, or `prop`",
            Some("cap members are instance methods (`fn`), static methods (`Self.fn`), or `prop` declarations")
          )
          (syncToAnchors(state), None)
    }

  /** TypeParamsHint ::= "<" UPPER_IDENT ("," UPPER_IDENT)* ","? ">"
    * Per Rule 4.1, Fixed type params are normally introduced at first
    * use; the explicit hint is only required when a method's type
    * parameters can't be inferred from its parameters or return type
    * (e.g. a fold whose result type R appears only in callbacks).
    */
  private[parsing] def parseOptionalTypeParamsHint(s0: ParserState)(using Reporter): Parsed[List[String]] =
    if s0.current.kind != TokenKind.Lt then (s0, Nil)
    else
      val (s1, (params, _)) = bracketed(s0, Bracket.Angle) { st =>
        val (st1, tok) = expect(st, TokenKind.UpperIdent, "type-param name")
        (st1, tok.lexeme)
      }
      (s1, params)

  /** Whether `s` stands at `prop`, or at the contextual `assume` right before it (`spec/syntax_grammar.ebnf` `PropDecl`). */
  private[parsing] def isPropStart(s: ParserState): Boolean =
    s.current.kind == TokenKind.KwProp || assumes(s)

  private def assumes(s: ParserState): Boolean =
    s.current.kind == TokenKind.LowerIdent && s.current.lexeme == "assume" && s.peek(1).kind == TokenKind.KwProp

  /** PropDecl ::= "assume"? "prop" LOWER_IDENT ":" PropExpr | "assume"? "prop" LOWER_IDENT "==" UPPER_IDENT "." LOWER_IDENT
    * | "assume" "prop" (UPPER_IDENT ".")? LOWER_IDENT
    * The second is the short form of an equivalence (`spec/type_system.md` Rule 6.2.h); its name is `m==Other.n`. The
    * third assumes a law of the satisfied capability, named by its capability where two name it alike
    * (`spec/stdlib.md` Rule S4.8.a); its name is `Eq.transitive` so.
    */
  private[parsing] def parsePropDecl(s0: ParserState)(using Reporter): Parsed[Trees.PropDecl] =
    val assumed = assumes(s0)
    (if assumed then s0.advance else s0).afterKeyword(TokenKind.KwProp, "`prop`") { (s1, _) =>
      if assumed && s1.current.kind == TokenKind.UpperIdent then qualifiedLaw(s0, s1)
      else propNamed(s0, s1, assumed)
    }

  /** `assume prop Eq.transitive`: a law named with its capability. */
  private def qualifiedLaw(s0: ParserState, s1: ParserState)(using Reporter): Parsed[Trees.PropDecl] =
    val (s2, (cap, law)) = TypeParsers.parseMemberRef(s1)
    val (at, end) = (span(s0.current.span, s2.peek(-1).span), span(s1.current.span, s2.peek(-1).span))
    (s2, Trees.PropDecl(s"$cap.$law", Trees.LawRef(Some(cap), law, end), at, true))

  /** The rest of a `PropDecl` after `prop`, its name first. */
  private def propNamed(s0: ParserState, s1: ParserState, assumed: Boolean)(using Reporter): Parsed[Trees.PropDecl] =
    val (s2, nameTok) = expect(s1, TokenKind.LowerIdent, "prop name")
    if s2.current.kind == TokenKind.EqEq then
      val (s3, (cap, other)) = TypeParsers.parseMemberRef(s2.advance)
      val at = span(s0.current.span, s3.current.span)
      val body = Trees.Equivalence(nameTok.lexeme, cap, other, span(nameTok.span, s3.current.span))
      (s3, Trees.PropDecl(s"${nameTok.lexeme}==$cap.$other", body, at, assumed))
    else if assumed && s2.current.kind != TokenKind.Colon then
      (
        s2,
        Trees.PropDecl(
          nameTok.lexeme,
          Trees.LawRef(None, nameTok.lexeme, nameTok.span),
          span(s0.current.span, nameTok.span),
          assumed
        )
      )
    else
      val (s3, _) = expect(s2, TokenKind.Colon, "`:` or `==` after prop name")
      val (s4, body) = parsePropExpr(s3)
      (s4, Trees.PropDecl(nameTok.lexeme, body, span(s0.current.span, body.span), assumed))

  /** TypeAlias ::= "type" UPPER_IDENT ValueParams? "=" CapBoundChain
    *   ValueParams ::= "(" FnParam ("," FnParam)* ","? ")"
    * The RHS chain is wrapped in `IsBound(caps)` when there are multiple
    * caps; a single-cap RHS is the cap node itself.
    */
  private[parsing] def parseTypeAlias(s0: ParserState)(using Reporter): Parsed[Tree] =
    s0.afterKeyword(TokenKind.KwType, "`type`") { (s1, startTok) =>
      val (s3, (nameTok, valueParams)) = parseNameAndValueParams(s1, "type alias name")
      val (s4, _) = expect(s3, TokenKind.Eq, "`=`")
      val (s5, caps) = parseCapBoundChain(s4)
      val rhs =
        if caps.size == 1 then caps.head
        else Trees.IsBound(caps, span(caps.head.span, caps.last.span))
      (s5, Trees.TypeAlias(nameTok.lexeme, valueParams, rhs, span(startTok.span, s5.current.span)))
    }

  /** SatisfiesDecl ::= TypeName "satisfies" CapBound (":" (SatisfiesItem | INDENT SatisfiesItem+ DEDENT))?
    *   TypeName    ::= UPPER_IDENT | LOWER_IDENT          (primitives)
    *   SatisfiesItem ::= ConstructorMapping
    *                  | ImpossibleMapping
    *                  | InstanceMethod | StaticMethod | PropDecl
    *   ConstructorMapping ::= (UPPER_IDENT | "Self") "as" LOWER_IDENT   (Self → SelfMapping)
    *   ImpossibleMapping  ::= "impossible" "as" LOWER_IDENT
    */
  private[parsing] def parseSatisfiesDecl(s0: ParserState)(using Reporter): Parsed[Tree] =
    val (s1, nameTok) = consume(s0)
    val (s2, _) = expect(s1, TokenKind.KwSatisfies, "`satisfies`")
    val (s3, cap) = parseCapBound(s2)
    val (s4, items) = s3.optionalOrEmpty(TokenKind.Colon)(parseSatisfiesBody)
    (s4, Trees.SatisfiesDecl(nameTok.lexeme, cap, items, span(s0.current.span, s4.current.span)))

  private[parsing] def parseSatisfiesBody(s0: ParserState)(using Reporter): Parsed[List[Tree]] =
    val (s1, items) = parseMemberList(s0, List.empty[Tree]) { (state, acc) =>
      val (state1, item) = parseSatisfiesItem(state)
      (state1, item :: acc)
    }
    (s1, items.reverse)

  /** Head of a `<head> as ctor` satisfies item, paired with the tree it builds
    * from (capCtor, span). `Self` is a head only when followed by `as`;
    * otherwise it starts a `Self.fn` static method.
    */
  private[parsing] object AsMappingHead:
    def unapply(s: ParserState): Option[(String, Span) => Tree] = s.current.kind match
      case TokenKind.KwImpossible => Some(Trees.ImpossibleMapping(_, _))

      /** `Self as ctor` — identity-shape mapping for primitives that are
        * themselves the cap's value (`u64 satisfies Optional of Self: Self as some`).
        */
      case TokenKind.KwSelf if s.peek(1).kind == TokenKind.KwAs => Some(Trees.SelfMapping(_, _))
      case TokenKind.UpperIdent => Some(Trees.ConstructorMapping(s.current.lexeme, _, _))
      case _                    => None

  private[parsing] def parseSatisfiesItem(s: ParserState)(using Reporter): Parsed[Tree] = s match
    case AsMappingHead(mk) =>
      val (s1, head) = consume(s)
      val (s2, _) = expect(s1, TokenKind.KwAs, "`as`")
      val (s3, ctorTok) = expect(s2, TokenKind.LowerIdent, "cap constructor name")
      (s3, mk(ctorTok.lexeme, span(head.span, ctorTok.span)))
    case _ => parseSatisfiesMember(s)

  /** Members shared by cap bodies and satisfies blocks: `fn`, `Self.fn`, `prop` (`assume prop` is matched beside it). */
  private[parsing] object MethodMember:
    def unapply(k: TokenKind)(using Reporter): Option[Rule[Tree]] = k match
      case TokenKind.KwFn   => Some(parseFnLike(_, FnKind.Instance))
      case TokenKind.KwSelf => Some(parseFnLike(_, FnKind.Static))
      case TokenKind.KwProp => Some(parsePropDecl)
      case _                => None

  private[parsing] def parseSatisfiesMember(s: ParserState)(using Reporter): Parsed[Tree] = lead(s) match
    case MethodMember(p)     => p(s)
    case _ if isPropStart(s) => parsePropDecl(s)
    case _                   =>
      s.errorSync(
        DiagCode.P016,
        "a satisfies item",
        Some("items are `Variant as ctor`, `impossible as ctor`, `fn ...`, `Self.fn ...`, or `prop ...`")
      )

  /** EffectDecl ::= ("linear" | "affine" | "multishot")? "effect" UPPER_IDENT OfClause? (":" (EffectMember | INDENT EffectMember+ DEDENT))?
    *   EffectMember ::= ("linear" | "affine" | "multishot")? "fn" LOWER_IDENT FnParamList? ("->" TypeExpr)? WithClause?
    * (Effect ops never have bodies; their semantics are supplied by handlers.)
    */
  private[parsing] def parseEffectDecl(s0: ParserState)(using Reporter): Parsed[Tree] =
    val (s1, modifier) = parseResumptionModifiers(s0, "effect")
    val (s2, _) = expect(s1, TokenKind.KwEffect, "`effect`")
    val (s3, nameTok) = expect(s2, TokenKind.UpperIdent, "effect name")
    val (s4, ofParams) = parseOptionalDataOfClause(s3)
    val (s5, members) = s4.optionalOrEmpty(TokenKind.Colon)(parseEffectMembers)
    (s5, Trees.EffectDecl(modifier, nameTok.lexeme, ofParams, members, span(s0.current.span, s5.current.span)))

  private def modifierOf(k: TokenKind): Option[ResumptionKind] = k match
    case TokenKind.KwLinear    => Some(ResumptionKind.Linear)
    case TokenKind.KwAffine    => Some(ResumptionKind.Affine)
    case TokenKind.KwMultishot => Some(ResumptionKind.Multishot)
    case _                     => None

  /** Consume zero or more resumption modifiers before `what`; stacked conflicting modifiers are `P002`. */
  private def parseResumptionModifiers(
      s0: ParserState,
      what: String
  )(using reporter: Reporter): (ParserState, Option[ResumptionKind]) =
    modifierOf(s0.current.kind) match
      case None        => (s0, None)
      case Some(first) =>
        val (s1, firstTok) = consume(s0)
        @tailrec
        def loop(
            st: ParserState,
            kinds: List[ResumptionKind],
            last: Token
        ): (ParserState, List[ResumptionKind], Token) =
          modifierOf(st.current.kind) match
            case None    => (st, kinds, last)
            case Some(k) =>
              val (next, tok) = consume(st)
              loop(next, kinds :+ k, tok)
        val (sEnd, kinds, lastTok) = loop(s1, List(first), firstTok)
        if kinds.size > 1 then
          reporter.error(
            DiagCode.P002,
            span(firstTok.span, lastTok.span),
            s"an $what cannot be both `${kinds.head.word}` and `${kinds(1).word}`",
            Some("write at most one of `linear`, `affine`, or `multishot`")
          )
          (sEnd, None)
        else (sEnd, Some(first))

  private[parsing] def parseEffectMembers(s0: ParserState)(using Reporter): Parsed[List[Tree]] =
    s0.memberList { state =>
      val (s1, resumption) = parseResumptionModifiers(state, "operation")
      if s1.current.kind == TokenKind.KwFn then
        val (st1, m) = parseFnLike(s1, FnKind.Instance)
        val member = m match
          case im: Trees.InstanceMethod => im.copy(resumption = resumption)
          case other                    => other
        (st1, Some(member))
      else
        reportExpected(
          s1,
          DiagCode.P017,
          "an effect op (`linear`, `affine`, or `multishot` `fn name(...) -> T`)",
          Some("each effect op is declared like an instance method, without a body")
        )
        (syncToAnchors(s1), None)
    }

end DeclParsers
