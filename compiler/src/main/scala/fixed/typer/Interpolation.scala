package fixed.typer

import scala.annotation.tailrec
import scala.collection.mutable.ListBuffer

import fixed.ast.Trees
import fixed.core.{Context, FieldStep, MessagePart, MessageText, MessageValue, SymKind, Type, render}
import fixed.util.{DiagCode, Span}

/** Reads a diagnostic sink's string literal (spec/diagnostics.md Rule DG3.2, grammar note at
  * `STRING_LITERAL`): `{{` and `}}` are literal braces, and `{ LOWER_IDENT ( "." LOWER_IDENT )* }`
  * interpolates a name or field path; the resolved plan is recorded for lowering and quantities.
  */
object Interpolation:

  private enum Raw:
    case Text(text: String)
    case Path(names: List[String])

  /** Whether `text` contains at least one interpolated path. */
  def hasPath(text: String): Boolean = raw(text).exists {
    case _: Raw.Path => true
    case _           => false
  }

  /** The literal text of `text` with `{{`/`}}` unescaped, paths left out. */
  def plain(text: String): String =
    raw(text).collect { case Raw.Text(t) => t }.mkString

  /** The parts of `text`, after typing and resolving it in `ctx`; the plan is recorded for `lit`.
    * An unknown name or field is `T001` (and `T008` for a name that is not a value). The text
    * still records the parts that resolved, so lowering can proceed after errors.
    */
  def check(s0: TyperState, lit: Trees.StringLit)(using ctx: Context): TyperState =
    if !lit.value.contains('{') && !lit.value.contains('}') then
      s0.copy(types = s0.types.withMessage(lit, List(MessageText(lit.value))))
    else
      val (s1, parts) = raw(lit.value).foldLeft((s0, List.empty[MessagePart])) {
        case ((s, acc), Raw.Text(t))     => (s, acc :+ MessageText(t))
        case ((s, acc), Raw.Path(names)) =>
          resolve(s, names, lit.span) match
            case (s1, Some(v)) => (s1, acc :+ v)
            case (s1, None)    => (s1, acc)
      }
      s1.copy(types = s1.types.withMessage(lit, parts))

  private def resolve(s0: TyperState, names: List[String], span: Span)(using
      ctx: Context
  ): (TyperState, Option[MessageValue]) =
    val head = names.head
    ctx.lookup(head) match
      case None =>
        (s0.error(DiagCode.T001, span, s"not found: $head"), None)
      case Some(id) =>
        val d = s0.symbols(id)
        d.kind match
          case SymKind.ValueParam | SymKind.Local | SymKind.Fn =>
            val base = s0.unifier.zonk(d.info)
            val (s1, steps) = resolveSteps(s0, base, names.tail, List.empty, span)
            val finalType = steps.lastOption.map(_.fieldType).getOrElse(base)
            (s1, Some(MessageValue(head, base, steps, finalType, span)))
          case _ =>
            (s0.error(DiagCode.T008, span, s"$head is not a value"), None)

  @tailrec
  private def resolveSteps(
      s: TyperState,
      current: Type,
      fields: List[String],
      acc: List[FieldStep],
      span: Span
  ): (TyperState, List[FieldStep]) =
    fields match
      case Nil           => (s, acc)
      case field :: rest =>
        step(s, current, field, span) match
          case (s1, Some(st)) => resolveSteps(s1, st.fieldType, rest, acc :+ st, span)
          case (s1, None)     => (s1, acc)

  /** One field read on `t`: resolved the way a zero-argument member `name` is. */
  private def step(s: TyperState, t: Type, field: String, span: Span): (TyperState, Option[FieldStep]) =
    val resolved = s.unifier.zonk(t)
    val candidates = Members.candidates(s, resolved, field).filter { c =>
      c.origin match
        case _: Resolution.Field => true
        case _                   => false
    }
    candidates.headOption match
      case Some(c) =>
        val (s1, ty) = c()
        ty match
          case Type.ArrowType(_, result, _) =>
            c.origin match
              case Resolution.Field(_, index) =>
                val ft = s1.unifier.zonk(result)
                (s1, Some(FieldStep(index, resolved, ft)))
              case _ => (s1, None)
          case _ => (s1, None)
      case None =>
        val s1 = s.error(DiagCode.T001, span, s"not found: field $field of ${s.symbols.render(resolved)}")
        (s1, None)

  /** `path ( "." path )*` after `{`, through the closing `}`; `-1` when it does not match. */
  private def pathEnd(text: String, start: Int): (List[String], Int) =
    def identStart(c: Char): Boolean = c == '_' || (c >= 'a' && c <= 'z')
    def identPart(c: Char): Boolean = identStart(c) || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')
    val len = text.length
    @tailrec
    def scan(i: Int): Int =
      if i < len && identPart(text.charAt(i)) then scan(i + 1) else i
    def ident(i: Int): Int =
      if i >= len || !identStart(text.charAt(i)) then -1 else scan(i + 1)
    val first = ident(start)
    if first < 0 then (Nil, -1)
    else
      @tailrec
      def loop(i: Int, acc: List[String]): Option[(List[String], Int)] =
        if i < len && text.charAt(i) == '.' then
          val next = ident(i + 1)
          if next < 0 then None else loop(next, acc :+ text.substring(i + 1, next))
        else if i < len && text.charAt(i) == '}' then Some((acc, i + 1))
        else None
      loop(first, List(text.substring(start, first))).getOrElse((Nil, -1))

  private def raw(text: String): List[Raw] =
    val out = ListBuffer.empty[Raw]
    val buf = new StringBuilder
    def flush(): Unit =
      if buf.nonEmpty then
        out += Raw.Text(buf.toString)
        buf.clear()
    val len = text.length
    @tailrec
    def go(i: Int): Unit =
      if i < len then
        val c = text.charAt(i)
        if c == '{' && i + 1 < len && text.charAt(i + 1) == '{' then
          buf += '{'
          go(i + 2)
        else if c == '}' && i + 1 < len && text.charAt(i + 1) == '}' then
          buf += '}'
          go(i + 2)
        else if c == '{' then
          val (names, end) = pathEnd(text, i + 1)
          if end >= 0 then
            flush()
            out += Raw.Path(names)
            go(end)
          else
            buf += '{'
            go(i + 1)
        else
          buf += c
          go(i + 1)
    go(0)
    flush()
    out.toList
