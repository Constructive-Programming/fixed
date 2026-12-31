package fixed.json

import fixed.source.{SourceFile, Span}

/** Deterministic, RFC 8259-compliant JSON value builders and compact serializer for compiler reports.
  *
  * Object fields preserve insertion order. String escaping encodes every required JSON escape,
  * control characters below `0x20`, and UTF-16 surrogates (`\uXXXX`), so arbitrary file paths,
  * identifiers, obligations, and diagnostic messages round-trip safely.
  */
object Json:
  /** A pre-encoded compact JSON fragment. */
  opaque type Value = String

  private val escapes: Map[Char, String] = Map(
    '"' -> "\\\"",
    '\\' -> "\\\\",
    '\b' -> "\\b",
    '\f' -> "\\f",
    '\n' -> "\\n",
    '\r' -> "\\r",
    '\t' -> "\\t"
  )

  val Null: Value = "null"

  def str(value: String): Value = quote(value)

  def num(value: Long): Value = value.toString

  def dec(value: BigDecimal): Value = value.bigDecimal.stripTrailingZeros.toPlainString

  def bool(value: Boolean): Value = if value then "true" else "false"

  def arr(items: Seq[Value]): Value = items.mkString("[", ",", "]")

  def obj(fields: (String, Value)*): Value = objList(fields.toList)

  def objList(fields: List[(String, Value)]): Value =
    fields.map((k, v) => s"${quote(k)}:$v").mkString("{", ",", "}")

  /** A source position as `{file, line, column}`, or `null` for [[Span.NoSpan]]. */
  def location(defaultSource: SourceFile, span: Span): Value =
    if span == Span.NoSpan then Null
    else
      val src = span.file.getOrElse(defaultSource)
      val (line, column) = src.lineColumn(span.start)
      obj(
        "file" -> str(src.path),
        "line" -> num(line.toLong),
        "column" -> num(column.toLong)
      )

  /** Escape `text` as a JSON string literal. */
  def quote(text: String): String =
    val init = new StringBuilder(text.length + 2).append('"')
    text
      .foldLeft(init) { (buf, ch) =>
        escapes.get(ch) match
          case Some(esc)                                      => buf.append(esc)
          case None if ch < 0x20 || Character.isSurrogate(ch) => buf.append(f"\\u${ch.toInt}%04x")
          case None                                           => buf.append(ch)
      }
      .append('"')
      .result()

  /** Render `value` as compact JSON with deterministic field order. */
  def render(value: Value): String = value
