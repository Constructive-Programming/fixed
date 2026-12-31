package fixed.parsing

import Parser.*

/** Type expressions: arrow types, type atoms, capability bounds and `of` arguments. */
private[parsing] object TypeParsers:
  import DeclParsers.*
  import ExprParsers.*

  /** TypeExpr ::= ArrowType ::= ArrowLhs ("->" ArrowType WithClause?)?, where an item of ArrowLhs may have a name.
    * The anchor frame lets a failed `parseTypeAtom` sync to whatever
    * plausibly follows a type.
    */
  def parseTypeExpr(s: ParserState)(using Reporter): Parsed[Tree] =
    withAnchors(s, Anchors.typeExpr) { st => parseArrowType(st) }

  private[parsing] def parseArrowType(s0: ParserState)(using Reporter): Parsed[Tree] =
    val (s1, lhs) = parseArrowLhs(s0)
    val (names, types) = unnamed(lhs)
    accept(s1, TokenKind.Arrow) match
      case (s2, Some(_)) =>
        val (s3, rhs) = parseArrowType(s2)
        val (s4, withClause) = parseOptionalWithClause(s3)
        (s4, Trees.ArrowType(types, rhs, withClause, span(lhs.span, s4.current.span), names))
      case (s2, None) =>
        (if names.isEmpty then s2 else expect(s2, TokenKind.Arrow, "`->` after named parameters")._1, types)

  /** The names of the parameters `lhs` lists, if any has one, and their types alone. */
  private def unnamed(lhs: Tree): (List[Option[String]], Tree) = lhs match
    case Trees.TupleArrowLhs(items, sp) if items.exists(name(_).isDefined) =>
      val types = items.map {
        case p: Trees.FnParam => p.typeAnn
        case t                => t
      }
      (items.map(name), Trees.TupleArrowLhs(types, sp))
    case _ => (Nil, lhs)

  private def name(item: Tree): Option[String] = item match
    case p: Trees.FnParam => Some(p.name)
    case _                => None

  /** Whether an item starts with a name, `n: T`. */
  private[parsing] def isNamed(s: ParserState): Boolean =
    s.current.kind == TokenKind.LowerIdent && s.peek(1).kind == TokenKind.Colon

  /** ArrowLhsItem ::= (LOWER_IDENT ":")? TypeExpr */
  private def parseArrowItem(s: ParserState)(using Reporter): Parsed[Tree] =
    if isNamed(s) then
      val (s1, tok) = consume(s)
      val (s2, t) = parseTypeExpr(s1.advance)
      (s2, Trees.FnParam(Trees.Binding(tok.lexeme, t, None), span(tok.span, t.span)))
    else parseTypeExpr(s)

  /** Shape of a parenthesised group whose `(` is already consumed. */
  private[parsing] enum Paren:
    case Empty(span: Span)
    case One(t: Tree)
    case Many(ts: List[Tree], span: Span)

  /** `)` | item `)` | item `,` items `)`. Always consumes the closing paren
    * (or reports it missing); `start` is the span of the opening `(`.
    */
  private[parsing] inline def parseParenBody(s1: ParserState, start: Span)(
      inline item: Rule[Tree]
  )(using Reporter): Parsed[Paren] =
    accept(s1, TokenKind.RParen) match
      case (s2, Some(_)) => (s2, Paren.Empty(span(start, s2.current.span)))
      case (s2, None)    =>
        val (s3, first) = item(s2)
        accept(s3, TokenKind.Comma) match
          case (s4, Some(_)) =>
            /** `first` is already past the first comma; the tail uses
              * parseDelimited for recovery and is prepended.
              */
            val (s5, tail) = parseDelimited(s4, TokenKind.RParen, ")", asError)(item)
            val (s6, _) = expect(s5, TokenKind.RParen, "`)`")
            (s6, Paren.Many(first :: tail, span(start, s6.current.span)))
          case (s4, None) =>
            val (s5, _) = expect(s4, TokenKind.RParen, "`)`")
            (s5, Paren.One(first))

  private[parsing] def parseArrowLhs(s0: ParserState)(using Reporter): Parsed[Tree] =
    if s0.current.kind == TokenKind.LParen then
      /** Either: `(T1, T2, ...)` → TupleArrowLhs/UnitType
        *         `(T)` → just T (parenthesised)
        *         `(T) of OfArg` → ParenTypeApp
        *         `((T1, T2)) -> R`, `(()) -> R` → one parameter ([[listOfOne]])
        */
      val startSpan = s0.current.span
      val s1 = s0.advance
      val (s2, p) = parseParenBody(s1, startSpan)(parseArrowItem)
      p match
        case Paren.Empty(sp)    => (s2, Trees.UnitType(sp))
        case Paren.Many(ts, sp) => (s2, Trees.TupleArrowLhs(ts, sp))
        case Paren.One(first)   =>
          accept(s2, TokenKind.KwOf) match
            case (s3, Some(_)) =>
              val (s4, arg) = parseOfArg(s3)
              (s4, Trees.ParenTypeApp(first, arg, span(startSpan, s4.current.span)))
            case (s3, None) =>
              (
                s3,
                if s3.current.kind == TokenKind.Arrow || name(first).isDefined then listOfOne(first, startSpan, s3)
                else first
              )
    else parseTypeAtom(s0)

  private[parsing] def parseTypeAtom(s: ParserState)(using Reporter): Parsed[Tree] = s.current.kind match
    case TokenKind.Bang =>
      val (s1, tok) = consume(s)
      (s1, Trees.NeverType(tok.span))
    case TokenKind.KwSelf =>
      val (s1, tok) = consume(s)
      val (s2, ofArg) = s1.optionally(TokenKind.KwOf)(parseOfArg)
      val self = Trees.SelfType(ofArg, ofArg.fold(tok.span)(a => span(tok.span, a.span)))
      if ofArg.nonEmpty || s2.current.kind != TokenKind.KwIs then (s2, self)
      else
        /** `Self is sides(w, h)`: `Self` with refinements, as a primitive type has them. */
        val (s3, refinements) = parseCapBoundChain(s2.advance)
        (s3, Trees.IsBound(self :: refinements, span(tok.span, s3.current.span)))
    case TokenKind.KwIs =>
      parseIsBound(s)
    case TokenKind.KwCap =>
      s.afterKeyword(TokenKind.KwCap, "`cap`")(parseCapTypeRest)
    case TokenKind.KwPart | TokenKind.UpperIdent =>
      /** NamedAlias (`N is C`) or TypeRef (`T`, `T of A`). `Part` is the cap's
        * element-type pseudo-parameter (Rule 5.3): it behaves like a TypeRef,
        * and `Part is C` lifts it into a NamedAlias so callers can constrain
        * Part by a capability chain (`cap Sorted of (Part is Ord)`).
        */
      val (s1, tok) = consume(s)
      val name = if tok.kind == TokenKind.KwPart then "Part" else tok.lexeme
      if s1.current.kind == TokenKind.KwIs then
        val (s2, caps) = parseCapBoundChain(s1.advance)
        (s2, Trees.NamedAlias(name, caps, span(tok.span, s2.current.span)))
      else
        val (s2, ofArg) = s1.optionally(TokenKind.KwOf)(parseOfArg)
        val s3 = if s2.current.kind == TokenKind.KwUsing then DeclParsers.skipUsing(s2, list = false) else s2
        (s3, Trees.TypeRef(name, ofArg, span(tok.span, s2.current.span)))
    case TokenKind.LowerIdent =>
      val (s1, tok) = consume(s)
      val prim = Trees.PrimitiveType(tok.lexeme, tok.span)
      if s1.current.kind != TokenKind.KwIs then (s1, prim)
      else
        /** RefinedType: `u64 is between(0, 9)`, the same tree as `is u64 + between(0, 9)`. */
        val (s2, refinements) = parseCapBoundChain(s1.advance)
        (s2, Trees.IsBound(prim :: refinements, span(tok.span, s2.current.span)))
    case _ => s.errorSync(DiagCode.P004, "a type expression")

  private[parsing] def parseIsBound(s0: ParserState)(using Reporter): Parsed[Tree] =
    s0.afterKeyword(TokenKind.KwIs, "`is`") { (s1, startTok) =>
      val (s2, caps) = parseCapBoundChain(s1)
      (s2, Trees.IsBound(caps, span(startTok.span, s2.current.span)))
    }

  private[parsing] def parseCapBoundChain(s0: ParserState)(using Reporter): Parsed[List[Tree]] =
    val (s1, caps) = parseSepBy1(s0, TokenKind.Plus)(parseCapBound)
    (s1, caps.toList)

  /** `name(args)` with `name` already consumed and `current` at `(`. */
  private[parsing] def parseRefinementCall(s1: ParserState, nameTok: Token)(using Reporter): Parsed[Tree] =
    val (s2, args) = parseArgList(s1)
    (s2, Trees.RefinementCall(nameTok.lexeme, args, span(nameTok.span, s2.current.span)))

  private[parsing] def parseCapBound(s: ParserState)(using Reporter): Parsed[Tree] = s.current.kind match
    case TokenKind.LBrace     => parseAdaptedCap(s)
    case TokenKind.UpperIdent =>
      /** `Name(args)` — invocation of a parameterised type alias or
        * cap-generating function whose name happens to be uppercase.
        * Same shape as `lower(args)` below; the typer disambiguates by
        * resolving the binding.
        */
      if s.peek(1).kind == TokenKind.LParen then
        val (s1, nameTok) = consume(s)
        parseRefinementCall(s1, nameTok)
      else parseCapRef(s)
    case TokenKind.LowerIdent =>
      val (s1, nameTok) = consume(s)
      if s1.current.kind == TokenKind.LParen then parseRefinementCall(s1, nameTok)
      else (s1, Trees.PrimitiveType(nameTok.lexeme, nameTok.span))
    case _ =>
      val (s1, sp) = s.errorSkip(DiagCode.P005, "a capability bound")
      (s1, Trees.Error(Nil, sp))

  /** AdaptedCap ::= "{" CapRef ( AdaptItem ( "," AdaptItem )* ","? )? "}" (spec/syntax_grammar.ebnf). */
  private def parseAdaptedCap(s0: ParserState)(using Reporter): Parsed[Tree] =
    val start = s0.current.span
    val (s1, cap) = parseCapRef(s0.advance)
    val (s2, items) = parseDelimited(s1, TokenKind.RBrace, "}", asError)(parseAdaptItem)
    val (s3, _) = expect(s2, TokenKind.RBrace, "`}` after the block")
    (s3, Trees.AdaptedCap(cap, items, span(start, s3.current.span)))

  /** AdaptItem ::= LOWER_IDENT "->" LOWER_IDENT | "-" LOWER_IDENT | "->" LOWER_IDENT
    *            | LOWER_IDENT "==" UPPER_IDENT "." LOWER_IDENT
    */
  private def parseAdaptItem(s0: ParserState)(using Reporter): Parsed[Tree] =
    val start = s0.current.span
    def item(s: ParserState, member: Option[String], rename: Option[String]) =
      (s, Trees.AdaptItem(member, rename, span(start, s.current.span)))
    s0.current.kind match
      case TokenKind.Minus =>
        val (s1, name) = expect(s0.advance, TokenKind.LowerIdent, "the member to exclude")
        item(s1, Some(name.lexeme), None)
      case TokenKind.Arrow =>
        val (s1, name) = expect(s0.advance, TokenKind.LowerIdent, "the member's new name")
        item(s1, None, Some(name.lexeme))
      case TokenKind.LowerIdent if s0.peek(1).kind == TokenKind.EqEq =>
        val (s1, (cap, other)) = parseMemberRef(s0.advance.advance)
        (s1, Trees.AdaptItem(Some(s0.current.lexeme), None, span(start, s1.current.span), Some(cap -> other)))
      case TokenKind.LowerIdent =>
        val (s1, _) = expect(s0.advance, TokenKind.Arrow, "`->` or `==` after the member")
        val (s2, name) = expect(s1, TokenKind.LowerIdent, "the member's new name")
        item(s2, Some(s0.current.lexeme), Some(name.lexeme))
      case _ =>
        val (s1, sp) = s0.errorSkip(DiagCode.P005, "a block item (`m -> n`, `-m`, `-> n` or `m == Other.n`)")
        (s1, Trees.Error(Nil, sp))

  /** `Other.n`, the other member of a merge item or of the short form of an equivalence: UPPER_IDENT "." LOWER_IDENT. */
  private[parsing] def parseMemberRef(s0: ParserState)(using Reporter): Parsed[(String, String)] =
    val parts = List(
      TokenKind.UpperIdent -> "the capability of the other member (`Other.n`)",
      TokenKind.Dot -> "`.` after the capability",
      TokenKind.LowerIdent -> "the other member's name"
    )

    /** The tokens of `rest` in order; one `P001` at the first that is not there, and none taken. */
    @annotation.tailrec
    def go(s: ParserState, rest: List[(TokenKind, String)], got: List[Token]): Parsed[List[Token]] = rest match
      case Nil                                         => (s, got.reverse)
      case (kind, _) :: more if s.current.kind == kind => go(s.advance, more, s.current :: got)
      case (kind, what) :: _                           => (expect(s, kind, what)._1, Nil)
    go(s0, parts, Nil) match
      case (s, List(cap, _, member)) => (s, (cap.lexeme, member.lexeme))
      case (s, _)                    => (s, ("", ""))

  private[parsing] def parseCapRef(s0: ParserState)(using Reporter): Parsed[Tree] =
    parseNamedRef(s0, "capability name")(Trees.CapRef.apply)

  private[parsing] def parseEffectBound(s0: ParserState)(using Reporter): Parsed[Tree] =
    /** A stray closer before an effect can otherwise turn the rest of the body into top-level items. Leave delimiters belonging to enclosing productions for those productions to consume. */
    val k = s0.current.kind
    val closer = k == TokenKind.RBrace || k == TokenKind.RParen || k == TokenKind.RBracket
    val start =
      if closer && s0.peek(1).kind == TokenKind.UpperIdent && !s0.anchors.exists(_.contains(k.ordinal)) then
        reportExpected(s0, DiagCode.P001, "effect name", None)
        s0.advance
      else s0
    parseNamedRef(start, "effect name")(Trees.EffectBound.apply)

  /** `Name (of OfArg)?`; `what` names the expected identifier in diagnostics. */
  private[parsing] def parseNamedRef(
      s0: ParserState,
      what: String
  )(mk: (String, Option[Tree], Span) => Trees.NamedRef)(using
      Reporter
  ): Parsed[Tree] =
    val (s1, nameTok) = expect(s0, TokenKind.UpperIdent, what)
    val (s2, ofArg) = s1.optionally(TokenKind.KwOf)(parseOfArg)
    (s2, mk(nameTok.lexeme, ofArg, span(nameTok.span, s2.current.span)))

  /** OfArg ::= OfValueParam (decl-site) | LiteralExpr | TypeExpr. The
    * parser admits any TypeExpr or a parenthesised comma-list (for the
    * tuple-of-TypeExpr form `BiFunctor of (A, B)`); decl-site value
    * params and literal-expression OfArgs are disambiguated by the
    * typer.
    */
  private[parsing] def parseOfArg(s: ParserState)(using Reporter): Parsed[Tree] =
    if s.current.kind == TokenKind.LParen then
      val startSpan = s.current.span
      val s1 = s.advance

      /** `()` is the unit type as `of` argument (e.g. `M is Monad of ()`).
        * Items use parseDataOfItem so literal arguments like `Bounded of (N,
        * 0, 10)` and OfValueParam-shaped forms work in any of-arg
        * position, not just on data declarations.
        */
      val (s2, p) = parseParenBody(s1, startSpan)(parseDataOfItem)
      p match
        case Paren.Empty(sp)    => (s2, Trees.UnitType(sp))
        case Paren.One(first)   => (s2, listOfOne(first, startSpan, s2))
        case Paren.Many(ts, sp) => (s2, Trees.TupleArrowLhs(ts, sp))
    else parseTypeExpr(s)

  /** The one item of a parenthesised list (`of` arguments, an arrow's parameters). An item that
    * is a tuple or `()` in its own parentheses (`Box of ((A, B, C))`, `((A, B)) -> R`,
    * `(()) -> R`) stays an item inside a list of one, so the typer sees the tuple (Rule 5.12);
    * any other item stands for the list (a list of one is its item).
    */
  private def listOfOne(item: Tree, start: Span, end: ParserState): Tree = item match
    case _: (Trees.TupleArrowLhs | Trees.UnitType | Trees.FnParam) =>
      Trees.TupleArrowLhs(List(item), span(start, end.current.span))
    case _ => item

  /** CapType ::= "cap" CapReturnSpec?
    * CapReturnSpec ::= "of" OfArg
    *                 | "extends" CapBound ("+" CapBound)*
    * The grammar makes the two alternatives exclusive (spec/syntax_grammar.ebnf
    * §CapReturnSpec): a `cap` is followed by either `of …` or
    * `extends …`, never both — so `Option[CapReturnSpec]` fits.
    * After `cap` in type position: `of OfArg`, `extends CapBound (+ CapBound)*`, or bare.
    */
  private[parsing] def parseCapTypeRest(s1: ParserState, startTok: Token)(using Reporter): Parsed[Tree] =
    val (s2, spec) = accept(s1, TokenKind.KwOf) match
      case (st, Some(_)) =>
        val (st1, a) = parseOfArg(st)
        (st1, Some(Trees.CapReturnSpec.OfArg(a)))
      case (st, None) =>
        accept(st, TokenKind.KwExtends) match
          case (st1, Some(_)) =>
            val (st2, caps) = parseCapBoundChain(st1)
            (st2, Some(Trees.CapReturnSpec.Extends(caps)))
          case (st1, None) => (st1, None)
    (s2, Trees.CapType(spec, span(startTok.span, s2.current.span)))

end TypeParsers
