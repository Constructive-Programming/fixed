package fixed.json

import scala.util.control.NonFatal

/** Strict deterministic JSON subset (strings, integer numbers, booleans, null, arrays, ordered objects).
  * Parsing rejects duplicate keys, trailing input, unescaped control characters and non-integer numbers;
  * encoding escapes every character JSON requires and every UTF-16 surrogate, so any Java string
  * round-trips losslessly. Shared by `props.lock` and `fixed.packages` manifests/artifacts (distinct from
  * `fixed.json.Json` used by reports).
  */
object ArtifactJson:
  enum Value:
    case Str(value: String)
    case Num(value: Long)
    case Bool(value: Boolean)
    case Null
    case Arr(items: List[Value])
    case Obj(fields: List[(String, Value)])

  type Fields = Map[String, Value]
  type Decoder[A] = Value => Option[A]

  def obj(fields: (String, Value)*): Value = Value.Obj(fields.toList)

  def tagged(kind: String, fields: (String, Value)*): Value =
    Value.Obj(("kind" -> Value.Str(kind)) :: fields.toList)

  def strArr(xs: List[String]): Value = Value.Arr(xs.map(Value.Str(_)))

  def encodeMap[A](m: Map[String, A])(f: A => Value): Value =
    Value.Obj(m.toList.sortBy(_._1).map((k, v) => k -> f(v)))

  def asObj(v: Value): Option[Fields] = v match
    case Value.Obj(fs) => Some(fs.toMap)
    case _             => None

  def str(fs: Fields, k: String): Option[String] = fs.get(k).collect { case Value.Str(s) => s }
  def num(fs: Fields, k: String): Option[Long] = fs.get(k).collect { case Value.Num(n) => n }
  def int(fs: Fields, k: String): Option[Int] = num(fs, k).filter(_.isValidInt).map(_.toInt)
  def bool(fs: Fields, k: String): Option[Boolean] = fs.get(k).collect { case Value.Bool(b) => b }
  def arr(fs: Fields, k: String): Option[List[Value]] = fs.get(k).collect { case Value.Arr(xs) => xs }

  def traverse[A, B](xs: List[A])(f: A => Option[B]): Option[List[B]] =
    xs.foldRight(Option(List.empty[B]))((a, acc) => for b <- f(a); rest <- acc yield b :: rest)

  def listField[A](fs: Fields, k: String)(f: Decoder[A]): Option[List[A]] =
    arr(fs, k).flatMap(traverse(_)(f))

  def strListField(fs: Fields, k: String): Option[List[String]] =
    listField(fs, k) { case Value.Str(s) => Some(s); case _ => None }

  def mapField[A](fs: Fields, k: String)(f: Decoder[A]): Option[Map[String, A]] =
    fs.get(k).flatMap(asObj).flatMap(m => traverse(m.toList)((key, v) => f(v).map(key -> _)).map(_.toMap))

  def optStrField(fs: Fields, k: String): Option[Option[String]] =
    fs.get(k).filterNot(_ == Value.Null).fold[Option[Option[String]]](Some(None)) {
      case Value.Str(s) => Some(Some(s))
      case _            => None
    }

  def quote(s: String): String =
    val out = new StringBuilder("\"")
    s.foreach {
      case '"'                                      => out.append("\\\"")
      case '\\'                                     => out.append("\\\\")
      case '\b'                                     => out.append("\\b")
      case '\f'                                     => out.append("\\f")
      case '\n'                                     => out.append("\\n")
      case '\r'                                     => out.append("\\r")
      case '\t'                                     => out.append("\\t")
      case c if c < ' ' || Character.isSurrogate(c) => out.append(f"\\u${c.toInt}%04x")
      case c                                        => out.append(c)
    }
    out.append('"').result()

  def render(value: Value): String = value match
    case Value.Str(s)  => quote(s)
    case Value.Num(n)  => n.toString
    case Value.Bool(b) => b.toString
    case Value.Null    => "null"
    case Value.Arr(xs) => xs.map(render).mkString("[", ",", "]")
    case Value.Obj(fs) => fs.map((k, v) => s"${quote(k)}:${render(v)}").mkString("{", ",", "}")

  def parse(text: String): Option[Value] =
    try
      val parser = Parser(text)
      parser.value(parser.skip(0)).flatMap { (v, at) =>
        if parser.skip(at) == text.length then Some(v) else None
      }
    catch
      case _: StackOverflowError => None
      case NonFatal(_)           => None

  /** Canonical SHA-256 digest of `text`, truncated to 32 hex chars (128 bits), matching `PropsLock.hash`. */
  def sha256(text: String): String =
    val digest = java.security.MessageDigest.getInstance("SHA-256").digest(text.getBytes("UTF-8"))
    java.util.HexFormat.of.formatHex(digest).take(32)

  final private class Parser(s: String):
    def skip(i: Int): Int =
      @annotation.tailrec
      def go(at: Int): Int =
        if at < s.length &&
          (s.charAt(at) == ' ' || s.charAt(at) == '\t' || s.charAt(at) == '\r' ||
            s.charAt(at) == '\n')
        then go(at + 1)
        else at
      go(i)

    def value(i: Int): Option[(Value, Int)] =
      if i >= s.length then None
      else
        s.charAt(i) match
          case '{'                       => obj(i + 1, Nil, first = true)
          case '['                       => arr(i + 1, Nil, first = true)
          case '"'                       => string(i + 1, new StringBuilder).map((k, at) => Value.Str(k) -> at)
          case 't'                       => literal("true", i, Value.Bool(true))
          case 'f'                       => literal("false", i, Value.Bool(false))
          case 'n'                       => literal("null", i, Value.Null)
          case c if c == '-' || digit(c) => number(i).map((n, at) => Value.Num(n) -> at)
          case _                         => None

    private def digit(c: Char): Boolean = c >= '0' && c <= '9'

    private def hex(c: Char): Option[Int] =
      if c >= '0' && c <= '9' then Some(c - '0')
      else if c >= 'a' && c <= 'f' then Some(c - 'a' + 10)
      else if c >= 'A' && c <= 'F' then Some(c - 'A' + 10)
      else None

    private def unicode(text: String): Option[Char] =
      if text.length != 4 then None
      else text.foldLeft(Option(0))((acc, c) => for a <- acc; d <- hex(c) yield a * 16 + d).map(_.toChar)

    private def string(i: Int, out: StringBuilder): Option[(String, Int)] =
      if i >= s.length then None
      else
        s.charAt(i) match
          case '"'  => Some(out.result() -> (i + 1))
          case '\\' =>
            if i + 1 >= s.length then None
            else
              s.charAt(i + 1) match
                case '"'                      => out.append('"'); string(i + 2, out)
                case '\\'                     => out.append('\\'); string(i + 2, out)
                case '/'                      => out.append('/'); string(i + 2, out)
                case 'b'                      => out.append('\b'); string(i + 2, out)
                case 'f'                      => out.append('\f'); string(i + 2, out)
                case 'n'                      => out.append('\n'); string(i + 2, out)
                case 'r'                      => out.append('\r'); string(i + 2, out)
                case 't'                      => out.append('\t'); string(i + 2, out)
                case 'u' if i + 6 <= s.length =>
                  unicode(s.substring(i + 2, i + 6)) match
                    case Some(c) => out.append(c); string(i + 6, out)
                    case None    => None
                case _ => None
          case c if c < ' ' => None
          case c            => out.append(c); string(i + 1, out)

    private def number(i: Int): Option[(Long, Int)] =
      val start = i
      val j = if i < s.length && s.charAt(i) == '-' then i + 1 else i
      @annotation.tailrec
      def digits(at: Int): Int = if at < s.length && digit(s.charAt(at)) then digits(at + 1) else at
      val end = digits(j)
      if end == j then None
      else if s.charAt(j) == '0' && end - j > 1 then None
      else s.substring(start, end).toLongOption.map(n => n -> end)

    private def literal(word: String, i: Int, v: Value): Option[(Value, Int)] =
      if s.startsWith(word, i) then Some(v -> (i + word.length)) else None

    private def obj(i: Int, fields: List[(String, Value)], first: Boolean): Option[(Value, Int)] =
      val j = skip(i)
      if first && j < s.length && s.charAt(j) == '}' then Some(Value.Obj(Nil) -> (j + 1))
      else if j < s.length && s.charAt(j) == '"' then
        string(j + 1, new StringBuilder).flatMap { (k, at) =>
          val colon = skip(at)
          if colon < s.length && s.charAt(colon) == ':' && !fields.exists(_._1 == k) then
            value(skip(colon + 1)).flatMap { (v, after) =>
              val sep = skip(after)
              if sep < s.length && s.charAt(sep) == ',' then obj(sep + 1, (k -> v) :: fields, first = false)
              else if sep < s.length && s.charAt(sep) == '}' then
                Some(Value.Obj(((k -> v) :: fields).reverse) -> (sep + 1))
              else None
            }
          else None
        }
      else None

    private def arr(i: Int, items: List[Value], first: Boolean): Option[(Value, Int)] =
      val j = skip(i)
      val empty = first && j < s.length && s.charAt(j) == ']'
      if empty then Some(Value.Arr(Nil) -> (j + 1))
      else
        value(j).flatMap { (item, after) =>
          val next = skip(after)
          if next >= s.length then None
          else
            s.charAt(next) match
              case ',' => arr(next + 1, item :: items, first = false)
              case ']' => Some(Value.Arr((item :: items).reverse) -> (next + 1))
              case _   => None
        }
