package fixed.backend

import fixed.diagnostics.DiagCode

/** `trim` and `trimAscii` on bytes that a test program cannot write as a literal: text that is not
  * valid UTF-8, read from the standard input (spec/stdlib.md Rule S3.7.b); and which types have
  * `parse` (Rules S4.9.b, S4.9.c); which data type holds a `Result` (Rule S4.9.d). The programs of `modes/trim_text`, `modes/parse_int` and
  * `modes/parse_float` cover valid text.
  */
class TextSuite extends munit.FunSuite with EmitHarness:

  /** A program that prints `n` lines of its input, `member` applied to each, between brackets. */
  private def echo(member: String, n: Int) =
    header + "fn main() -> () with Console + Decode =\n" +
      s"    Console.printLine(\"[\".concat(Console.readLine().$member()).concat(\"]\"))\n" * n

  /** Standard output (bytes) and the runtime's counters of the checked test build of `source` run on `input`. */
  private def run(name: String, source: String, input: Array[Byte]): (Array[Byte], Map[String, Long]) =
    val exe =
      Backend.ship(ir(name, source, Mode.Default), dir.resolve(name), true, true).fold(d => fail(d.message), identity)
    val (code, out, stderr) = Native.exec(Seq(exe.toAbsolutePath.toString), input, exe, Map("FIXED_RT_STATS" -> "1"))
    val err = String(stderr, "UTF-8")
    assertEquals(code, 0, err)
    val counts = Native.counters(err)
    assertEquals(counts.get("allocs"), counts.get("frees"), s"leak: $err")
    (out, counts)

  /** The bytes of `s`, where `<hh>` is the byte of hexadecimal value `hh` and any other character its own (ASCII) byte. */
  private def bytes(s: String): Array[Byte] =
    "<([0-9A-F]{2})>".r.replaceAllIn(s, m => Integer.parseInt(m.group(1), 16).toChar.toString).getBytes("ISO-8859-1")

  /** The lines of `input` through `member`, each byte shown as [[bytes]] reads it. */
  private def lines(member: String, input: List[String]): List[String] =
    val out = run(s"text_$member", echo(member, input.size), bytes(input.mkString("", "\n", "\n")))._1
    String(
      out,
      "ISO-8859-1"
    ).linesIterator.map(_.flatMap(c => if c >= 0x20 && c < 0x80 then c.toString else f"<${c.toInt}%02X>")).toList

  test("trim stops at a NUL or non-whitespace Unicode code point, which stays, at either end"):
    val cases = List(
      "<E3><80><80>x<E3><80><80>" -> "[x]",
      " <E2><80><8B> x <EF><BB><BF> " -> "[<E2><80><8B> x <EF><BB><BF>]",
      "<C2><85>x<C2><A0>" -> "[x]",
      "<00>x <00>" -> "[<00>x <00>]"
    )
    assertEquals(lines("trim", cases.map(_._1)), cases.map(_._2), "trim")

  test("trimAscii takes off ASCII white space only, leaving Unicode whitespace and NUL intact"):
    val cases = List(
      " x \t" -> "[x]",
      "<00> x<00>" -> "[<00> x<00>]",
      "<E3><80><80> x<C2><85>" -> "[<E3><80><80> x<C2><85>]"
    )
    assertEquals(lines("trimAscii", cases.map(_._1)), cases.map(_._2), "trimAscii")

  test("a text with nothing to trim is the same string: no new string is allocated"):
    for member <- List("trim", "trimAscii") do
      val allocs = (input: String) => run(s"alloc_$member", echo(member, 1), bytes(input + "\n"))._2("allocs")
      assertEquals(allocs(" abc"), allocs("abc") + 1, member)

  test("a string trim returns unchanged is still the caller's, used after it and freed once"):
    val src = header + "fn main() -> () with Console + Decode =\n    let l = Console.readLine()\n" +
      "    Console.printLine(l.trim())\n    Console.printLine(l)\n" +
      "    Console.printLine(l.trimAscii())\n    Console.printLine(l)\n"
    assertEquals(String(run("trim_kept", src, bytes("abc\n"))._1, "ISO-8859-1"), "abc\n" * 4)

  /** The text of `x` by Rule S4.10.a, from exact decimals: the first count of digits that reads back. */
  private def shown(x: Double): String =
    val exact = java.math.BigDecimal(x.abs)
    val near = (n: Int) => exact.round(java.math.MathContext(n, java.math.RoundingMode.HALF_EVEN))
    val d = Iterator.range(1, 18).map(near).find(_.doubleValue == x.abs).get.stripTrailingZeros
    val (digits, power) = (d.unscaledValue.toString, d.precision - d.scale - 1)
    val sign = if x < 0 || 1 / x < 0 then "-" else ""
    if x == 0 then s"${sign}0.0"
    else if power < -4 || power > 15 then
      val tail = if digits.sizeIs > 1 then s".${digits.tail}" else ""
      f"$sign${digits.head}${tail}e${if power < 0 then "-" else "+"}${power.abs}%02d"
    else sign + d.setScale(d.scale.max(1)).toPlainString

  test("Rules S4.9.c and S4.10.a: floats are read to the nearest and shown in the fewest digits that read back"):
    val random = scala.util.Random(7)
    val positive = (n: Int) => random.nextLong() >>> (1 + random.nextInt(n))
    val finite = Iterator.continually(java.lang.Double.longBitsToDouble(positive(60))).filter(_.isFinite)
    val halves = finite.map(x => java.math.BigDecimal(x).add(java.math.BigDecimal(Math.nextUp(x))))
      .map(_.divide(java.math.BigDecimal(2)).toPlainString)
    val singles = Iterator.continually(java.lang.Float.intBitsToFloat(positive(40).toInt.abs)).filter(_.isFinite)
      .map(x => java.math.BigDecimal(x.toDouble).add(java.math.BigDecimal(Math.nextUp(x).toDouble)))
      .map(_.divide(java.math.BigDecimal(2)).toPlainString)
    val texts =
      List("0", "-0.0", "1e23", "9007199254740993", "4.9e-324", "2.4e-324", "2.5e-324", "1e-400", "007.250e2") ++
        finite.map(shown(_).replace("+", "")).take(1500) ++ halves.take(300) ++ halves.map(t => s"-${t}1").take(300) ++
        singles.take(300) ++ List.tabulate(700)(i => s"${random.nextInt(100000)}.${i}e${random.nextInt(80) - 40}")
    val source = header +
      "fn text(s: String) -> String with Rounding =\n    f64.parse(s).fold((x) -> x.show(), (e) -> e.show()).concat(\" \")" +
      ".concat(f32.parse(s).fold((x) -> x.show(), (e) -> e.show()))\n\n" +
      "rec fn each(n: u64) -> () with Console + Decode + Rounding =\n    if n == 0: ()\n    else:\n" +
      "        Console.printLine(text(Console.readLine()))\n        each(n - 1)\n\n" +
      s"fn main() -> () with Console + Decode + Rounding = each(${texts.size})\n"
    val out = String(run("float_text", source, bytes(texts.mkString("", "\n", "\n")))._1, "UTF-8").linesIterator.toList
    val expected = texts.map { t =>
      val single = t.toFloat
      s"${shown(t.toDouble)} ${if single.isInfinite then "out of range" else shown(single.toDouble)}"
    }
    texts.lazyZip(out).lazyZip(expected).foreach((t, got, want) => assertEquals(got, want, t))
    assertEquals(out.size, texts.size)

  test("Rule S4.10.c: `fixed` and `scientific` round the exact value, of two as near to the even one"):
    val random = scala.util.Random(11)
    val any = Iterator.continually(java.lang.Double.longBitsToDouble(random.nextLong())).filter(_.isFinite)
    val near = Iterator.continually((random.nextInt(4000000) - 2000000) / math.pow(2, random.nextInt(16)))
    val made = List(0.0, -0.0, 0.5, 1.5, 2.5, 0.05, 9.995, 99.5, -0.001, Double.MinPositiveValue, Double.MaxValue) ++
      any.take(300) ++ near.take(900)
    val cases = made.map(_ -> random.nextInt(9)) ++ List(5e-324 -> 1080, 0.1 -> 60)
    val source = header +
      "rec fn each(n: u64) -> () with Console + Decode + Rounding =\n    if n == 0: ()\n    else:\n" +
      "        let x = f64.parse(Console.readLine()).fold((x) -> x, (_) -> 0.0)\n" +
      "        let p = u64.parse(Console.readLine()).fold((p) -> p, (_) -> 0)\n" +
      "        Console.printLine(s\"${x.fixed(p)} ${x.scientific(p)}\")\n        each(n - 1)\n\n" +
      s"fn main() -> () with Console + Decode + Rounding = each(${cases.size})\n"
    val input = cases.map((x, p) => s"${shown(x).replace("+", "")}\n$p\n").mkString
    val out = String(run("float_layout", source, bytes(input))._1, "UTF-8").linesIterator.toList
    val expected = cases.map { (x, p) =>
      val (exact, even) = (java.math.BigDecimal(x.abs), java.math.RoundingMode.HALF_EVEN)
      val sign = if x < 0 || 1 / x < 0 then "-" else ""
      val d = exact.round(java.math.MathContext(p + 1, even))
      val digits = if x == 0 then "0" * (p + 1) else d.unscaledValue.toString.padTo(p + 1, '0').take(p + 1)
      val power = if x == 0 then 0 else d.precision - d.scale - 1
      val tail = if p == 0 then "" else s".${digits.tail}"
      s"$sign${exact.setScale(p, even).toPlainString} " +
        f"$sign${digits.head}${tail}e${if power < 0 then "-" else "+"}${power.abs}%02d"
    }
    cases.lazyZip(out).lazyZip(expected).foreach((c, got, want) => assertEquals(got, want, c.toString))
    assertEquals(out.size, cases.size)

  test("parse is a member of the integer and float types only"):
    val missing = Map("bool" -> "member parse of bool", "char" -> "member parse of char", "String" -> "String.parse")
    for (t, what) <- missing do
      val bad = fixed.driver.Compiler.compile(fixed.driver.CompilationUnit(fixed.source.SourceFile.fromString(
        "g.fixed",
        s"fn g(s: String) -> is Result of (ParseError, $t) = $t.parse(s)\n"
      )))
      assertEquals(
        bad.diagnostics.map(d => (d.code, d.message)).take(1),
        List((DiagCode.T001, s"not found: $what")),
        t
      )

  test("a pattern of Parsed where the program's own Result type represents the value matches its variant of `ok`"):
    val src = header + "data Outcome of (E, A):\n    Success(value: A)\n    Failure(error: E)\n\n" +
      "Outcome satisfies Result:\n    Success as ok\n    Failure as err\n\n" +
      "fn whole(s: String) -> u64 =\n    match u64.parse(s):\n        Parsed.Ok(v) => v\n        Parsed.Err(_) => 0\n\n" +
      "fn main() -> () with Console =\n    Console.printLine(whole(\"42\").show())\n" +
      "    Console.printLine(whole(\"x\").show())\n"
    check("foreign_pattern", src, "42\n0\n")

  /** The codes of the backend's diagnostics for `src`, none where it lowers. */
  private def backendCodes(name: String, src: String): List[DiagCode] =
    lowered(name, src).left.toOption.toList.flatten.map(_.code).distinct

  test("a pattern of Parsed stays B005 where the program's Result type has a variant no constructor maps"):
    val src = header + "data Outcome of (E, A):\n    Good(v: A)\n    Bad(e: E)\n    Pending\n\n" +
      "Outcome satisfies Result of (E, A):\n    Good as ok\n    Bad as err\n" +
      "    fn fold(onOk: A -> R, onErr: E -> R) -> R = match self:\n        Outcome.Good(v) => onOk(v)\n" +
      "        Outcome.Bad(e) => onErr(e)\n        Outcome.Pending => unreachable\n\n" +
      "fn param(r: is Result of (ParseError, i8)) -> i8 = match r:\n    Parsed.Ok(v) => v\n    Parsed.Err(_) => 1\n\n" +
      "fn main() -> () with Console = Console.printLine(param(i8.parse(\"3\")).show())\n"
    assertEquals(backendCodes("pending_pattern", src), List(DiagCode.B005))

  test("only Parsed gives way to a program's type: an own Optional or Ordering type is still B005, not a misread cell"):
    val optional = header + "data Opt of A:\n    No\n    Yes(v: A)\n\nOpt satisfies Optional:\n    Yes as some\n" +
      "    No as none\n\nOpt satisfies Folding:\n    fn fold(init: R, f: (R, Part) -> R) = init\n" +
      "    fn foldRight(init: R, f: (Part, R) -> R) = init\n    fn find(pred: Part -> bool) = self\n\n" +
      "fn first(xs: List of u64) -> u64 =\n    match xs.head:\n        Opt.Yes(v) => v\n        Opt.No => 0\n\n" +
      "fn main() -> () with Console = Console.printLine(first([5, 6]).show())\n"
    val ordering = header + "data Cmp:\n    Gt\n    Same\n    Lt\n\nCmp satisfies Ordering:\n    Lt as lt\n" +
      "    Same as eq\n    Gt as gt\n\nfn name(a: u64, b: u64) -> String =\n    match a.compare(b):\n" +
      "        Cmp.Lt => \"lt\"\n        Cmp.Same => \"eq\"\n        Cmp.Gt => \"gt\"\n\n" +
      "fn main() -> () with Console = Console.printLine(name(1, 2))\n"
    assertEquals(backendCodes("own_optional", optional), List(DiagCode.B005), "Optional")
    assertEquals(backendCodes("own_ordering", ordering), List(DiagCode.B005), "Ordering")

  test("a type that satisfies one capability at two instantiations is B005, not the other instantiation's body"):
    val src = header + "cap Holder of A:\n    fn put(a: A) -> u8\ndata Both:\n    Both(n: u8)\n" +
      "Both satisfies Holder of u8:\n    fn put(a: u8) = 1\nBoth satisfies Holder of String:\n    fn put(a: String) = 2\n" +
      "fn main() -> () with Console = Console.printLine(Both.Both(0).put(7).show())\n"
    def problems(src: String) =
      lowered("two_instantiations", src).left.toOption.toList.flatten.map(d => (d.code, d.span.start))
    assertEquals(problems(src), List((DiagCode.B005, src.indexOf("Both satisfies Holder of String"))))
    val viaExtends = src.replace("Both satisfies Holder of String:\n    fn put(a: String) = 2\n", "") +
      "cap Sub extends Holder of String\nBoth satisfies Sub:\n    fn put(a: String) = 2\n"
    assert(problems(viaExtends).contains((DiagCode.B005, viaExtends.indexOf("Both satisfies Sub"))), "through extends")

  test("Parsed does not hold a Result whose error is not a ParseError"):
    val src = header + "fn div(a: u64, b: u64) -> u64 with DivideByZero = a / b\n\n" +
      "fn main() -> () with Console =\n" +
      "    Console.printLine(arithmeticOrError(() -> div(1, 0)).fold((v) -> v.show(), (e) -> e.show()))\n"
    assertEquals(backendCodes("arith_result", src), List(DiagCode.B005))

  /** Execute the checked test build of `source` on `input`, returning `(exitCode, stdoutBytes, stderr)`. */
  private def execChecked(name: String, source: String, input: Array[Byte]): (Int, Array[Byte], String) =
    val exe =
      Backend.ship(ir(name, source, Mode.Default), dir.resolve(name), true, true).fold(d => fail(d.message), identity)
    val (code, out, stderr) = Native.exec(Seq(exe.toAbsolutePath.toString), input, exe)
    (code, out, String(stderr, "UTF-8"))

  test("Rules S3.7 & S3.7.a: unhandled Decode at main panics with status 101 and first invalid byte offset"):
    val src = header + "fn main() -> () with Console + Decode = Console.printLine(Console.readLine())\n"
    val (code, out, err) = execChecked("decode_unhandled", src, bytes("<FF>\n"))
    assertEquals(code, 101, err)
    assertEquals(out.toList, Nil)
    assertEquals(err, "fixed: panic: invalid UTF-8 at byte offset 0\n")

    val (code2, out2, err2) = execChecked("decode_unhandled_offset", src, bytes("abc<FF>z\n"))
    assertEquals(code2, 101, err2)
    assertEquals(out2.toList, Nil)
    assertEquals(err2, "fixed: panic: invalid UTF-8 at byte offset 3\n")

  test("Rules S3.7 & S3.7.a: valid multilingual UTF-8 and embedded NUL are preserved without normalization"):
    val src = header + "fn main() -> () with Console + Decode =\n" +
      "    Console.printLine(Console.readLine())\n" * 4
    val input = bytes("hello\n<C3><A9> <E6><97><A5><E6><9C><AC><E8><AA><9E> <F0><9F><8C><8D>\na<00>b\ne<CC><81>\n")
    val (out, _) = run("decode_valid", src, input)
    assertEquals(out.toList, input.toList)

  test(
    "Rule S3.7.a: String.fromUtf8 and Console.readLine report exact first invalid byte offset across all UTF-8 error classes"
  ):
    val cases = List(
      "leading_ff" -> ("<FF>", 0),
      "leading_fe" -> ("a<FE>b", 1),
      "stray_cont" -> ("ab<80>c", 2),
      "bad_cont_2byte" -> ("<C2>a", 0),
      "overlong_2byte_c0" -> ("x<C0><AF>", 1),
      "overlong_2byte_c1" -> ("x<C1><BF>", 1),
      "overlong_3byte_e0" -> ("<E0><9F><BF>", 0),
      "overlong_4byte_f0" -> ("<F0><8F><BF><BF>", 0),
      "surrogate_low" -> ("<ED><A0><80>", 0),
      "surrogate_high" -> ("hi<ED><BF><BF>", 2),
      "out_of_range_f4" -> ("<F4><90><80><80>", 0),
      "out_of_range_f5" -> ("<F5><80><80><80>", 0),
      "truncated_2byte" -> ("ab<C2>", 2),
      "truncated_3byte_1" -> ("a<E2>", 1),
      "truncated_3byte_2" -> ("a<E2><82>", 1),
      "truncated_4byte_2" -> ("<F0><9F>", 0),
      "truncated_4byte_3" -> ("<F0><9F><8C>", 0),
      "after_multibyte" -> ("<C3><A9><E2><82><AC><F0><9F><8C><8D><FF>", 9)
    )
    val src = header +
      "fn readChecked() -> String with Console =\n" +
      "    decodeOrError(() -> Console.readLine()).fold((s) -> \"ok:\".concat(s), (e) -> match e:\n" +
      "        DecodeError.InvalidUtf8(at) => \"err:\".concat(at.show())\n" +
      "    )\n\n" +
      "fn main() -> () with Console =\n" +
      "    Console.printLine(readChecked())\n" * cases.size
    val input = bytes(cases.map(_._2._1).mkString("", "\n", "\n"))
    val (out, _) = run("decode_error_classes", src, input)
    val actual = String(out, "UTF-8").linesIterator.toList
    val expected = cases.map { case (_, (_, off)) => s"err:$off" }
    assertEquals(actual, expected)

  test(
    "Rule S3.7.a: Console.readBytes preserves raw bytes including invalid UTF-8 and NUL, with Bytes Sequencing/Eq/Ord and decodeOrNone"
  ):
    val src = header +
      "fn byteAt(b: Bytes, i: u64) -> u8 with Overflow =\n" +
      "    Nat.unfold(i, (k: u64, build) -> if k == 0: Nat.Zero else: Nat.Succ(build(k - 1)))\n" +
      "        .fold(() -> b, (cur) -> cur.tail()).head().fold((v) -> v, () -> 0)\n\n" +
      "fn main() -> () with Console + Overflow =\n" +
      "    let raw = Console.readBytes()\n" +
      "    Console.printLine(raw.size().show())\n" +
      "    Console.printLine(byteAt(raw, 0).show())\n" +
      "    Console.printLine(byteAt(raw, 1).show())\n" +
      "    Console.printLine(byteAt(raw, 2).show())\n" +
      "    Console.printLine(decodeOrNone(() -> String.fromUtf8(raw)).fold((s) -> s, () -> \"none\"))\n" +
      "    let built = Bytes.cons(65, Bytes.cons(66, Bytes.empty()))\n" +
      "    let ok = decodeOrNone(() -> String.fromUtf8(built)).fold((s) -> s, () -> \"none\")\n" +
      "    Console.printLine(ok)\n" +
      "    Console.printLine((built == built).show())\n" +
      "    Console.printLine((built < Bytes.cons(65, Bytes.cons(67, Bytes.empty()))).show())\n"
    val (out, _) = run("decode_bytes_raw", src, bytes("<FF><00><80>\n"))
    assertEquals(String(out, "UTF-8"), "3\n255\n0\n128\nnone\nAB\ntrue\ntrue\n")

  test(
    "Rule S3.7.a: Bytes.cons converts typed List tails, non-ASCII bytes and generic table tails; checked memory in both modes"
  ):
    val src = header +
      "fn prepend(xs: is Sequencing of u8, h: u8) -> Bytes = Bytes.cons(h, xs)\n" +
      "fn build(x: T is Sequencing of u8, h: u8, ys: List of u8) -> T = T.cons(h, ys)\n" +
      "fn main() -> () with Console + Overflow + Decode =\n" +
      "    let empty = Bytes.cons(65, List.Nil)\n" +
      "    let nonEmpty = Bytes.cons(65, List.Cons(66, List.Nil))\n" +
      "    Console.printLine(String.fromUtf8(empty))\n" +
      "    Console.printLine(String.fromUtf8(nonEmpty))\n" +
      "    let utf8 = Bytes.cons(195, List.Cons(169, List.Nil))\n" +
      "    Console.printLine(String.fromUtf8(utf8))\n" +
      "    let raw = Bytes.cons(200, List.Nil)\n" +
      "    Console.printLine(raw.size().show())\n" +
      "    Console.printLine(raw.head().fold((b) -> b, () -> 0).show())\n" +
      "    Console.printLine((raw > Bytes.cons(127, List.Nil)).show())\n" +
      "    Console.printLine((raw == Bytes.cons(200, List.Nil)).show())\n" +
      "    let viaAnon = prepend(List.Cons(66, List.Nil), 65)\n" +
      "    Console.printLine(String.fromUtf8(viaAnon))\n" +
      "    let viaGeneric = build(Bytes.empty(), 65, List.Cons(66, List.Nil))\n" +
      "    Console.printLine(String.fromUtf8(viaGeneric))\n"
    val counts = check("bytes_cons_tails", src, "A\nAB\né\n1\n200\ntrue\ntrue\nAB\nAB\n")
    assert(counts(Mode.Default)("allocs") > 0)

  test(
    "Rule S3.7.a: Sequencing.cons and empty select expected Bytes; direct, generic and anonymous-bound calls convert list tails"
  ):
    val src = header +
      "fn make() -> Bytes = Sequencing.cons(65, List.Cons(66, List.Nil))\n" +
      "fn empty() -> Bytes = Sequencing.empty()\n" +
      "fn prepend(xs: is Sequencing of u8, h: u8) -> Bytes = Sequencing.cons(h, xs)\n" +
      "fn prependBytes(xs: is Sequencing of u8, h: u8) -> Bytes = Bytes.cons(h, xs)\n" +
      "fn generic(x: T is Sequencing of u8, h: u8, ys: List of u8) -> T = T.cons(h, ys)\n" +
      "fn genericEmpty(x: T is Sequencing of u8) -> T = T.empty()\n" +
      "fn main() -> () with Console + Overflow + Decode =\n" +
      "    Console.printLine(String.fromUtf8(make()))\n" +
      "    Console.printLine(String.fromUtf8(empty()).concat(\"!\"))\n" +
      "    Console.printLine(String.fromUtf8(prepend(List.Cons(66, List.Nil), 65)))\n" +
      "    Console.printLine(String.fromUtf8(prependBytes(List.Cons(66, List.Nil), 65)))\n" +
      "    Console.printLine(String.fromUtf8(generic(Bytes.empty(), 65, List.Cons(66, List.Nil))))\n" +
      "    Console.printLine(genericEmpty(Bytes.empty()).size().show())\n"
    val counts = check("bytes_sequencing", src, "AB\n!\nAB\nAB\nAB\n0\n")
    assert(counts(Mode.Default)("allocs") > 0)

  test("Rule S3.7.a: String.fromUtf8 reads a program's own bytes by their own members, also behind a bound"):
    val src = header +
      "data Mine:\n    More(first: u8, rest: Mine)\n    Done\n" +
      "Mine satisfies Sequencing of u8:\n    More as cons\n    Done as empty\n" +
      "    fn head = match self:\n        Mine.Done => Optional.none\n        Mine.More(h, _) => Optional.some(h)\n" +
      "    fn tail = match self:\n        Mine.Done => Mine.Done\n        Mine.More(_, t) => t\n" +
      "Mine satisfies RandomAccess of (u8, u64):\n" +
      "    rec fn size = match self:\n        Mine.Done => 0\n        Mine.More(_, t) => t.size().wrappingAdd(1)\n" +
      "    rec fn get(key: u64) = match self:\n        Mine.Done => Optional.none\n" +
      "        Mine.More(h, t) => if key == 0: Optional.some(h) else: t.get(key - 1)\n" +
      "    assume prop validIndex\nMine satisfies Eq\nMine satisfies Ord\n" +
      "Mine satisfies LittleEndian:\n    fn u16Le(at: u64) -> u16 with OutOfBounds = 0\n" +
      "    fn f32Le(at: u64) -> f32 with OutOfBounds = 0.0\n" +
      "fn text(b: B is Bytes) -> String with Decode = String.fromUtf8(b)\n" +
      "fn main() -> () with Console + Decode =\n" +
      "    let own = Mine.More(195, Mine.More(169, Mine.Done))\n" +
      "    Console.printLine(String.fromUtf8(own))\n" +
      "    Console.printLine(text(own))\n" +
      "    Console.printLine(String.fromUtf8(Mine.Done).concat(\"|\"))\n" +
      "    Console.printLine(decodeOrNone(() -> text(Mine.More(255, Mine.Done))).fold((s) -> s, () -> \"none\"))\n"
    check("bytes_own_type", src, "é\né\n|\nnone\n")

  test("Rule S3.7.a: Bytes head/tail/empty/size, bytewise Eq/Ord and generic tables keep unsigned order and memory"):
    val src = header +
      "data MySeq:\n    More(head: u8, tail: MySeq)\n    Empty\n" +
      "MySeq satisfies Sequencing of u8:\n    More as cons\n    Empty as empty\n" +
      "    fn head = match self:\n        MySeq.Empty => Optional.none\n        MySeq.More(h, _) => Optional.some(h)\n" +
      "    fn tail = match self:\n        MySeq.Empty => MySeq.Empty\n        MySeq.More(_, t) => t\n" +
      "fn eqT(a: T is Eq, b: T) -> bool = a == b\n" +
      "fn ltT(a: T is Ord, b: T) -> bool = a < b\n" +
      "fn leT(a: T is Ord, b: T) -> bool = a <= b\n" +
      "fn cmpT(a: T is Ord, b: T) -> Order = a.compare(b)\n" +
      "fn lenT(xs: T is Sized of (u8, u64)) -> u64 = xs.size()\n" +
      "fn headT(xs: T is Sequencing of u8) -> u8 with Overflow = xs.head().fold((v) -> v, () -> 0)\n" +
      "fn tailT(xs: T is Sequencing of u8) -> T = xs.tail()\n" +
      "fn main() -> () with Console + Overflow + Decode =\n" +
      "    let e = Bytes.empty()\n" +
      "    let b = Bytes.cons(195, Bytes.cons(169, Bytes.empty()))\n" +
      "    Console.printLine(e.size().show())\n" +
      "    Console.printLine(b.size().show())\n" +
      "    Console.printLine(b.head().fold((x) -> x, () -> 99).show())\n" +
      "    Console.printLine(b.tail().head().fold((x) -> x, () -> 99).show())\n" +
      "    Console.printLine(e.head().fold((x) -> x, () -> 99).show())\n" +
      "    Console.printLine(e.tail().size().show())\n" +
      "    Console.printLine((Bytes.cons(128, Bytes.empty()) > Bytes.cons(127, Bytes.empty())).show())\n" +
      "    Console.printLine((Bytes.cons(128, Bytes.empty()) < Bytes.cons(127, Bytes.empty())).show())\n" +
      "    Console.printLine((Bytes.cons(255, Bytes.empty()) == Bytes.cons(255, Bytes.empty())).show())\n" +
      "    Console.printLine(eqT(b, Bytes.cons(195, Bytes.cons(169, Bytes.empty()))).show())\n" +
      "    Console.printLine(ltT(Bytes.cons(127, Bytes.empty()), Bytes.cons(128, Bytes.empty())).show())\n" +
      "    Console.printLine(ltT(Bytes.cons(128, Bytes.empty()), Bytes.cons(127, Bytes.empty())).show())\n" +
      "    Console.printLine(leT(b, b).show())\n" +
      "    Console.printLine(cmpT(b, Bytes.cons(195, Bytes.cons(170, Bytes.empty()))).fold(() -> \"lt\", () -> \"eq\", () -> \"gt\"))\n" +
      "    Console.printLine(lenT(b).show())\n" +
      "    Console.printLine(headT(b).show())\n" +
      "    Console.printLine(tailT(b).head().fold((x) -> x, () -> 99).show())\n" +
      "    let custom = Bytes.cons(65, MySeq.More(66, MySeq.More(67, MySeq.Empty)))\n" +
      "    Console.printLine(custom.size().show())\n" +
      "    Console.printLine(custom.head().fold((x) -> x, () -> 0).show())\n" +
      "    Console.printLine(String.fromUtf8(custom).concat(\"|\").concat(decodeOrNone(() -> String.fromUtf8(b)).fold((s) -> s, () -> \"none\")))\n"
    check(
      "bytes_ops_tables",
      src,
      "0\n2\n195\n169\n99\n0\ntrue\nfalse\ntrue\ntrue\ntrue\nfalse\ntrue\nlt\n2\n195\n169\n3\n65\nABC|é\n"
    )

  private val dots = "rec fn dots(n: u64, s: String) -> String = if n == 0: s else: dots(n - 1, s.concat(\"ab\"))\n\n"

  private def printed(name: String, body: String): (String, Long) =
    val (out, counts) = run(name, header + dots + body, Array.emptyByteArray)
    (String(out, "UTF-8"), counts("allocs"))

  test("Rule PR8.2.b: a text that grows piece by piece stays in its cell"):
    val (out, allocs) =
      printed("grow", "fn main() -> () with Console = Console.printLine(dots(20000, \"\"))\n")
    assertEquals(out, "ab" * 20000 + "\n")
    assert(allocs < 20, allocs.toString)

  test("Rule PR8.2.b: a text grows in place through a function that only reads it, and before the values of `s\"…\"`"):
    val fns =
      "fn dotted(s: String) -> String = s.concat(\"ab\")\nfn twice(s: String) -> String = dotted(dotted(s))\n\n" +
        "rec fn both(n: u64, s: String) -> String = if n == 0: s else: both(n - 1, s\"${twice(s)}$n\")\n\n"
    val (out, allocs) =
      printed("reader", fns + "fn main() -> () with Console = Console.printLine(both(9000, \"\"))\n")
    assertEquals(out, (9000 to 1 by -1).map(n => s"abab$n").mkString + "\n")
    assert(allocs < 9100, allocs.toString)

  test("Rule PR8.2.b: a text with another holder is copied, short, long, static, or followed by itself"):
    val shares = (n: Int) =>
      s"""    let s$n = dots($n, "")
         |    let t$n = s$n.concat("!")
         |    let u$n = t$n.concat(t$n)
         |    Console.printLine(s$n.concat("?").concat(t$n).concat(u$n).concat(s$n))
         |""".stripMargin
    val sizes = List(0, 1, 40, 52, 53, 300)
    val expected = sizes.map { n =>
      val s = "ab" * n
      s"$s?$s!$s!$s!$s\n"
    }
    assertEquals(
      printed("shares", "fn main() -> () with Console =\n" + sizes.map(shares).mkString)._1,
      expected.mkString
    )

  test("spec/stdlib.md Rule S4.7.e: the derived `show` of a list makes the text of no part apart"):
    val list = "rec fn upto(n: u64, l: List of String) -> List of String = " +
      "if n == 0: l else: upto(n - 1, List.Cons(\"a\", l))\n\n"
    val allocs = List(100, 1000).map(n =>
      printed(s"show_$n", s"${list}fn main() -> () with Console = Console.printLine(upto($n, List.Nil).show())\n")
    )
    assertEquals(allocs.map(_._1), List(100, 1000).map(n => "Cons(a, " * n + "Nil" + ")" * n + "\n"))
    assert(allocs.last._2 < 1020, allocs.toString)

  private val (digitsAdded, digitsAppended) = ("@fx_str_concat_u32(ptr", "@fx_str_append_u32(ptr")

  /** Whether `source` adds the digits of a `u32` to a text it keeps, and to one that ends there ([[Digits]]). */
  private def digits(name: String, source: String): (Boolean, Boolean) =
    val calls = ir(name, header + source, Mode.Default).linesIterator.filterNot(_.startsWith("declare")).mkString("\n")
    (calls.contains(digitsAdded), calls.contains(digitsAppended))

  test("Rule PR8.2.b: a `u32` shown at the end of a text prints as its own text joined to it, in every mode"):
    val powers = Iterator.iterate(10L)(_ * 10).takeWhile(_ <= 0xffffffffL).toList
    val values = (List(0L, 1L, 0x7fffffffL, 0x80000000L, 0xffffffffL) ++ powers.flatMap(p => List(p - 1, p))).distinct
    val prefixes = List("", "a", "<C3><A9><F0><9F><98><80>", "<00>", "x<00>y", "k" * 60, "k" * 500)
    val source = header +
      s"""fn number(s: String) -> u32 = u32.parse(s).fold((n) -> n, (_) -> 7)
         |fn kept(p: String, n: u32) -> String = p.concat(n.show()).concat("|").concat(p)
         |fn ended(p: String, n: u32) -> String = p.concat("-").concat(n.show()).concat(n.show())
         |fn apart(p: String, n: u32) -> String =
         |    let s = n.show()
         |    p.concat(s).concat(s)
         |rec fn each(k: u64, p: String) -> () with Console + Decode =
         |    if k == 0: ()
         |    else:
         |        let n = number(Console.readLine())
         |        Console.printLine(kept(p, n))
         |        Console.printLine(ended(p, n))
         |        Console.printLine(apart(p, n))
         |        each(k - 1, p)
         |rec fn all(k: u64) -> () with Console + Decode =
         |    if k == 0: ()
         |    else:
         |        each(${values.size + 1}, Console.readLine())
         |        all(k - 1)
         |fn main() -> () with Console + Decode = all(${prefixes.size})
         |""".stripMargin
    val input = bytes(prefixes.map(p => s"$p\n${values.mkString("\n")}\n4294967296\n").mkString)
    val expected = prefixes.flatMap(p => (values :+ 7L).map(n => s"$p$n|$p\n$p-$n$n\n$p$n$n\n")).mkString
    for (mode, i) <- (modes ++ cellModes :+ unfused).zipWithIndex do
      val built = ir(s"digits_$i", source, mode)
      val exe = Backend.ship(built, dir.resolve(s"digits_$i"), true, true).fold(d => fail(d.message), identity)
      val (code, out, err) = Native.exec(Seq(exe.toAbsolutePath.toString), input, exe, Map("FIXED_RT_STATS" -> "1"))
      val counts = Native.counters(String(err, "UTF-8"))
      assertEquals(code, 0, String(err, "UTF-8"))
      assertEquals(counts.get("allocs"), counts.get("frees"), mode.toString)
      assertEquals(String(out, "ISO-8859-1"), String(bytes(expected), "ISO-8859-1"), mode.toString)

  test("Rule PR8.2.b: only the prelude's `show` of `u32`, read nowhere else, is added as digits"):
    val size = "fn text(p: String, n: u32) -> String = "
    val line = "    Console.printLine(text(Console.readLine(), 3))\n"
    def of(name: String, text: String) = digits(name, s"$text\nfn main() -> () with Console + Decode =\n$line")
    assertEquals(of("digits_last", size + "p.concat(n.show())"), (false, true), "the text ends there")
    assertEquals(of("digits_kept", size + "\"k\".concat(n.show()).concat(p)"), (true, false), "a literal")
    assertEquals(of("digits_first", size + "n.show().concat(p)"), (false, false), "the first operand")
    val shared = size + "\n    let s = n.show()\n    p.concat(s).concat(s)"
    assertEquals(of("digits_shared", shared), (false, false), "a text read twice")
    val same = size + "\n    let s = n.show()\n    s.concat(s)"
    assertEquals(of("digits_same", same), (false, false), "a text joined to itself")
    val loud = "cap Loud extends Show:\n    fn show -> String = \"loud\"\nu32 satisfies Loud\n"
    assertEquals(of("digits_loud", loud + size + "p.concat(n.show())"), (false, false), "a program's own `show`")
    assertEquals(
      printed(
        "digits_loud",
        loud + "fn main() -> () with Console = Console.printLine(\"a\".concat(5.toU32().show()))\n"
      )._1,
      "aloud\n"
    )

  test("Rule PR8.2.b: numbers added to a text that grows stay in its cell, and a wrapper of a `u32` keeps its `show`"):
    val grow = "rec fn numbers(n: u32, s: String) -> String = if n == 0: s else: numbers(n - 1, s.concat(n.show()))\n"
    val (out, allocs) = printed(
      "digits_grow",
      grow + "fn main() -> () with Console = Console.printLine(numbers(20000, \"\"))\n"
    )
    assertEquals(out, (20000 to 1 by -1).mkString("", "", "\n"))
    assert(allocs < 20, allocs.toString)
    val port = "data Port:\n    Port(n: u32)\nPort satisfies Show:\n    fn show = \"port:\".concat(self.n.show())\n" +
      "fn text(p: String, x: Port) -> String = p.concat(x.show())\n" +
      "fn main() -> () with Console = Console.printLine(text(\"a \", Port.Port(80)))\n"
    assertEquals(printed("digits_port", port)._1, "a port:80\n")
