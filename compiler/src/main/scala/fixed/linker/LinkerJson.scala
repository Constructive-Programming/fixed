package fixed.linker

import java.nio.charset.StandardCharsets.UTF_8
import java.security.MessageDigest

import scala.annotation.tailrec

/** Deterministic JSON codec for linker inputs and outputs (lock files, profiles, objectives,
  * package interfaces, and selection reports). Supports finite decimal numbers (`BigDecimal`),
  * rejects duplicate object keys, trailing garbage, and unescaped control characters, and offers
  * canonical rendering + SHA-256 hashing for objective identities (`spec/compilation_model.md` Rule CM8.5).
  */
object LinkerJson:

  enum Json:
    case Obj(entries: Vector[(String, Json)])
    case Arr(elems: Vector[Json])
    case Str(text: String)
    case Num(amount: BigDecimal)
    case Bool(flag: Boolean)
    case Null

    def asObj: Either[String, Map[String, Json]] = this match
      case Obj(es) => Right(es.toMap)
      case _       => Left("expected JSON object")

    def asArr: Either[String, Vector[Json]] = this match
      case Arr(es) => Right(es)
      case _       => Left("expected JSON array")

    def asStr: Either[String, String] = this match
      case Str(t) => Right(t)
      case _      => Left("expected JSON string")

    def asNum: Either[String, BigDecimal] = this match
      case Num(n) => Right(n)
      case _      => Left("expected JSON number")

    def asDouble: Either[String, Double] = asNum.flatMap { n =>
      val d = n.toDouble
      if d.isNaN || d.isInfinite then Left(s"non-finite number: $n") else Right(d)
    }

    def asBool: Either[String, Boolean] = this match
      case Bool(b) => Right(b)
      case _       => Left("expected JSON boolean")

  def obj(entries: (String, Json)*): Json = Json.Obj(entries.toVector)
  def arr(elems: Seq[Json]): Json = Json.Arr(elems.toVector)

  def reqField(fields: Map[String, Json], key: String): Either[String, Json] =
    fields.get(key).toRight(s"missing required field '$key'")

  def optField[A](
      fields: Map[String, Json],
      key: String
  )(decode: Json => Either[String, A]): Either[String, Option[A]] =
    fields.get(key) match
      case None | Some(Json.Null) => Right(None)
      case Some(v)                => decode(v).map(Some(_)).left.map(e => s"field '$key': $e")

  def optStr(fields: Map[String, Json], key: String): Either[String, Option[String]] = optField(fields, key)(_.asStr)
  def optNum(fields: Map[String, Json], key: String): Either[String, Option[BigDecimal]] =
    optField(fields, key)(_.asNum)
  def optBool(fields: Map[String, Json], key: String): Either[String, Option[Boolean]] = optField(fields, key)(_.asBool)

  /** Parse a JSON object and validate optional `format` and `version` header fields. */
  def parseVersioned(
      text: String,
      kind: String,
      expectedFormat: String,
      expectedVersion: Int
  ): Either[String, Map[String, Json]] =
    for
      root <- parse(text).left.map(e => s"malformed $kind JSON: $e")
      fields <- root.asObj
      fmt <- optStr(fields, "format")
      _ <- Either.cond(fmt.forall(_ == expectedFormat), (), s"unsupported $kind format '${fmt.getOrElse("")}'")
      ver <- optNum(fields, "version")
      _ <- Either.cond(
        ver.forall(_ == BigDecimal(expectedVersion)),
        (),
        s"unsupported $kind version '${ver.getOrElse("")}'"
      )
    yield fields

  private def traverseIndexed[A, B](items: Seq[A])(f: (A, Int) => Either[String, B]): Either[String, List[B]] =
    items.zipWithIndex.foldLeft[Either[String, List[B]]](Right(Nil)) { case (acc, (item, idx)) =>
      for xs <- acc; b <- f(item, idx) yield xs :+ b
    }

  type JsonObj = Map[String, Json]

  /** Decode an optional JSON array into a `List[A]`, treating `None` or `null` as `Nil`. */
  def decodeList[A](raw: Option[Json])(fn: Json => Either[String, A]): Either[String, List[A]] =
    raw match
      case None | Some(Json.Null) => Right(Nil)
      case Some(v)                => v.asArr.flatMap(es => traverseIndexed(es)((item, _) => fn(item)))

  /** Decode an optional JSON array of objects with element indices. */
  def decodeObjList[A](raw: Option[Json])(fn: (JsonObj, Int) => Either[String, A]): Either[String, List[A]] =
    decodeList(raw)(_.asObj).flatMap(objs => traverseIndexed(objs)(fn))

  /** Decode an optional JSON object into a `Map[String, A]`, treating `None` or `null` as empty. */
  def decodeMap[A](raw: Option[Json])(decode: (String, Json) => Either[String, A]): Either[String, Map[String, A]] =
    raw match
      case None | Some(Json.Null) => Right(Map.empty)
      case Some(v)                =>
        v.asObj.flatMap(_.foldLeft[Either[String, Map[String, A]]](Right(Map.empty)) { case (acc, (k, jv)) =>
          for m <- acc; a <- decode(k, jv) yield m + (k -> a)
        })

  def escapeString(raw: String): String =
    val body = raw.map {
      case '"'                                       => "\\\""
      case '\\'                                      => "\\\\"
      case '\n'                                      => "\\n"
      case '\r'                                      => "\\r"
      case '\t'                                      => "\\t"
      case '\b'                                      => "\\b"
      case '\f'                                      => "\\f"
      case c if c < 0x20 || Character.isSurrogate(c) => f"\\u${c.toInt}%04x"
      case c                                         => c.toString
    }.mkString
    s"\"$body\""

  def renderCompact(json: Json): String = render(json, indent = None, canonical = false, depth = 0)
  def renderCanonical(json: Json): String = render(json, indent = None, canonical = true, depth = 0)
  def renderPretty(json: Json, indent: Int = 2): String =
    render(json, indent = Some(indent), canonical = false, depth = 0)

  /** Lowercase hex SHA-256 digest of UTF-8 text. */
  def sha256Hex(text: String): String =
    MessageDigest.getInstance("SHA-256").digest(text.getBytes(UTF_8)).map(b => f"${b & 0xff}%02x").mkString

  private def formatDecimal(n: BigDecimal, canonical: Boolean): String =
    val plain = n.bigDecimal.stripTrailingZeros().toPlainString
    if canonical && plain == "-0" then "0" else plain

  private def renderBlock(
      open: String,
      close: String,
      items: Vector[String],
      indent: Option[Int],
      depth: Int
  ): String =
    if items.isEmpty then open + close
    else
      indent match
        case None       => items.mkString(open, ",", close)
        case Some(step) =>
          val in = " " * ((depth + 1) * step)
          val cl = " " * (depth * step)
          items.map(in + _).mkString(s"$open\n", ",\n", s"\n$cl$close")

  private def render(json: Json, indent: Option[Int], canonical: Boolean, depth: Int): String = json match
    case Json.Null    => "null"
    case Json.Bool(b) => if b then "true" else "false"
    case Json.Str(s)  => escapeString(s)
    case Json.Num(n)  => formatDecimal(n, canonical)
    case Json.Arr(es) =>
      renderBlock("[", "]", es.map(render(_, indent, canonical, depth + 1)), indent, depth)
    case Json.Obj(es) =>
      val ordered = if canonical then es.sortBy(_._1) else es
      val sep = if indent.isDefined then ": " else ":"
      val pairs = ordered.map((k, v) => s"${escapeString(k)}$sep${render(v, indent, canonical, depth + 1)}")
      renderBlock("{", "}", pairs, indent, depth)

  def parse(input: String): Either[String, Json] =
    val reader = new Reader(input)
    reader.parseValue(reader.skipWs(0), 0).flatMap { (v, next) =>
      val end = reader.skipWs(next)
      if end == input.length then Right(v)
      else Left(s"unexpected trailing character at offset $end")
    }

  final private class Reader(src: String):
    private val len: Int = src.length

    @tailrec
    def skipWs(at: Int): Int =
      if at < len &&
        (src.charAt(at) == ' ' || src.charAt(at) == '\t' || src.charAt(at) == '\r' || src.charAt(at) == '\n')
      then skipWs(at + 1)
      else at

    def parseValue(at: Int, depth: Int): Either[String, (Json, Int)] =
      if depth > 128 then Left("JSON nesting depth exceeds limit")
      else if at >= len then Left("unexpected end of JSON input")
      else
        src.charAt(at) match
          case '{' => parseObj(at + 1, depth + 1)
          case '[' => parseArr(at + 1, depth + 1)
          case '"' => parseStr(at + 1, new StringBuilder).map((s, p) => (Json.Str(s), p))
          case 't' => expectKeyword(at, "true", Json.Bool(true))
          case 'f' => expectKeyword(at, "false", Json.Bool(false))
          case 'n' => expectKeyword(at, "null", Json.Null)
          case c if c == '-' || (c >= '0' && c <= '9') => parseNum(at)
          case other                                   => Left(s"unexpected character '$other' at offset $at")

    private def expectKeyword(at: Int, kw: String, value: Json): Either[String, (Json, Int)] =
      if src.startsWith(kw, at) then Right((value, at + kw.length))
      else Left(s"expected '$kw' at offset $at")

    @tailrec
    private def parseStr(at: Int, sb: StringBuilder): Either[String, (String, Int)] =
      if at >= len then Left("unterminated string")
      else
        val ch = src.charAt(at)
        if ch == '"' then Right((sb.result(), at + 1))
        else if ch < 0x20 then Left(s"unescaped control character in string at offset $at")
        else if ch == '\\' then
          if at + 1 >= len then Left("unterminated escape sequence")
          else
            src.charAt(at + 1) match
              case '"'  => val _ = sb.append('"'); parseStr(at + 2, sb)
              case '\\' => val _ = sb.append('\\'); parseStr(at + 2, sb)
              case '/'  => val _ = sb.append('/'); parseStr(at + 2, sb)
              case 'b'  => val _ = sb.append('\b'); parseStr(at + 2, sb)
              case 'f'  => val _ = sb.append('\f'); parseStr(at + 2, sb)
              case 'n'  => val _ = sb.append('\n'); parseStr(at + 2, sb)
              case 'r'  => val _ = sb.append('\r'); parseStr(at + 2, sb)
              case 't'  => val _ = sb.append('\t'); parseStr(at + 2, sb)
              case 'u'  =>
                if at + 6 > len then Left("truncated unicode escape")
                else
                  val hex = src.substring(at + 2, at + 6)
                  val parsed =
                    try Right(Integer.parseInt(hex, 16).toChar)
                    catch case _: NumberFormatException => Left(s"invalid unicode escape \\u$hex")
                  parsed match
                    case Right(c) => val _ = sb.append(c); parseStr(at + 6, sb)
                    case Left(e)  => Left(e)
              case bad => Left(s"invalid escape character '\\$bad'")
        else
          val _ = sb.append(ch)
          parseStr(at + 1, sb)

    @tailrec
    private def scanDigits(at: Int): Int =
      if at < len && src.charAt(at) >= '0' && src.charAt(at) <= '9' then scanDigits(at + 1) else at

    private def parseNum(start: Int): Either[String, (Json, Int)] =
      val afterSign = if start < len && src.charAt(start) == '-' then start + 1 else start
      val intEnd: Either[String, Int] =
        if afterSign >= len then Left(s"invalid number at offset $start")
        else if src.charAt(afterSign) == '0' then Right(afterSign + 1)
        else if src.charAt(afterSign) >= '1' && src.charAt(afterSign) <= '9' then Right(scanDigits(afterSign + 1))
        else Left(s"invalid number at offset $start")

      intEnd.flatMap { iEnd =>
        val fracEnd: Either[String, Int] =
          if iEnd < len && src.charAt(iEnd) == '.' then
            val fEnd = scanDigits(iEnd + 1)
            if fEnd == iEnd + 1 then Left(s"invalid fractional number at offset $start") else Right(fEnd)
          else Right(iEnd)

        fracEnd.flatMap { fEnd =>
          val numEnd: Either[String, Int] =
            if fEnd < len && (src.charAt(fEnd) == 'e' || src.charAt(fEnd) == 'E') then
              val sgn =
                if fEnd + 1 < len && (src.charAt(fEnd + 1) == '+' || src.charAt(fEnd + 1) == '-') then fEnd + 2
                else fEnd + 1
              val eEnd = scanDigits(sgn)
              if eEnd == sgn then Left(s"invalid exponent at offset $start") else Right(eEnd)
            else Right(fEnd)

          numEnd.flatMap { end =>
            val raw = src.substring(start, end)
            try Right((Json.Num(BigDecimal(raw)), end))
            catch case _: NumberFormatException => Left(s"invalid decimal number '$raw'")
          }
        }
      }

    private def parseDelimited[A](start: Int, close: Char, empty: Json)(
        readItem: Int => Either[String, (A, Int)],
        finish: Vector[A] => Either[String, Json]
    ): Either[String, (Json, Int)] =
      val first = skipWs(start)
      if first < len && src.charAt(first) == close then Right((empty, first + 1))
      else
        @tailrec
        def loop(at: Int, acc: Vector[A]): Either[String, (Json, Int)] =
          readItem(skipWs(at)) match
            case Left(e)           => Left(e)
            case Right((a, after)) =>
              val next = skipWs(after)
              if next < len && src.charAt(next) == ',' then loop(next + 1, acc :+ a)
              else if next < len && src.charAt(next) == close then finish(acc :+ a).map(_ -> (next + 1))
              else Left(s"expected ',' or '$close' at offset $next")
        loop(first, Vector.empty)

    private def parseArr(start: Int, depth: Int): Either[String, (Json, Int)] =
      parseDelimited[Json](start, ']', Json.Arr(Vector.empty))(
        at => parseValue(at, depth),
        items => Right(Json.Arr(items))
      )

    private def parseObj(start: Int, depth: Int): Either[String, (Json, Int)] =
      parseDelimited[(String, Json)](start, '}', Json.Obj(Vector.empty))(
        keyAt =>
          if keyAt >= len || src.charAt(keyAt) != '"' then Left(s"expected object key at offset $keyAt")
          else
            parseStr(keyAt + 1, new StringBuilder).flatMap { (k, afterKey) =>
              val colon = skipWs(afterKey)
              if colon >= len || src.charAt(colon) != ':' then Left(s"expected ':' after key '$k'")
              else parseValue(skipWs(colon + 1), depth).map((v, afterVal) => ((k -> v), afterVal))
            }
        ,
        entries =>
          val dup = entries.groupBy(_._1).collectFirst { case (k, vs) if vs.size > 1 => k }
          dup.map(k => Left(s"duplicate object key '$k'")).getOrElse(Right(Json.Obj(entries)))
      )
