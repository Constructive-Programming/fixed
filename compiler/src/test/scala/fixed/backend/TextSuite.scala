package fixed.backend

import java.io.{ByteArrayInputStream, ByteArrayOutputStream}

import scala.sys.process.{Process, ProcessLogger}

import fixed.util.DiagCode

/** `trim` and `trimAscii` on bytes that a test program cannot write as a literal: text that is not
  * valid UTF-8, read from the standard input (spec/stdlib.md Rule S3.7.b); and which types have
  * `parse` (Rules S4.9.b, S4.9.c); which data type holds a `Result` (Rule S4.9.d). The programs of `modes/trim_text`, `modes/parse_int` and
  * `modes/parse_float` cover valid text.
  */
class TextSuite extends munit.FunSuite with EmitHarness:

  /** A program that prints `n` lines of its input, `member` applied to each, between brackets. */
  private def echo(member: String, n: Int) =
    header + "fn main() -> () with Console =\n" +
      s"    Console.printLine(\"[\".concat(Console.readLine().$member()).concat(\"]\"))\n" * n

  /** Standard output (bytes) and the runtime's counters of the checked test build of `source` run on `input`. */
  private def run(name: String, source: String, input: Array[Byte]): (Array[Byte], Map[String, Long]) =
    val exe =
      Backend.ship(ir(name, source, Mode.Default), dir.resolve(name), true, true).fold(d => fail(d.message), identity)
    val (out, err) = (ByteArrayOutputStream(), StringBuilder())
    val code =
      (Process(Seq(exe.toAbsolutePath.toString), None, "FIXED_RT_STATS" -> "1") #< ByteArrayInputStream(input) #> out)
        .!(ProcessLogger(_ => (), l => { val _ = err.append(l).append('\n') }))
    assertEquals(code, 0, err.toString)
    val counts = Native.counters(err.toString)
    assertEquals(counts.get("allocs"), counts.get("frees"), s"leak: $err")
    (out.toByteArray, counts)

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

  test("trim stops at a byte that is not valid UTF-8, or at a NUL, which stays, at either end"):
    val cases = List(
      "<E3><80><80><FF>x<FF><E3><80><80>" -> "[<FF>x<FF>]",
      "<80> x <80>" -> "[<80> x <80>]",
      " x<E3><80>" -> "[x<E3><80>]",
      "<E3><80> x" -> "[<E3><80> x]",
      "<C0><A0>x<C0><A0>" -> "[<C0><A0>x<C0><A0>]",
      " x<E3><80><80><80>" -> "[x<E3><80><80><80>]",
      "<85>x<A0>" -> "[<85>x<A0>]",
      "<ED><A0><80> <E3><80><80>" -> "[<ED><A0><80>]",
      "x<E2><C2><85>" -> "[x<E2>]",
      "<00>x <00>" -> "[<00>x <00>]"
    )
    assertEquals(lines("trim", cases.map(_._1)), cases.map(_._2), "trim")

  test("trimAscii takes off ASCII white space only, whatever the bytes between"):
    val cases = List(
      " <FF> x <FF>\t" -> "[<FF> x <FF>]",
      "<00> x<00>" -> "[<00> x<00>]",
      "<E3><80><80> x<C2><85>" -> "[<E3><80><80> x<C2><85>]"
    )
    assertEquals(lines("trimAscii", cases.map(_._1)), cases.map(_._2), "trimAscii")

  test("a text with nothing to trim is the same string: no new string is allocated"):
    for member <- List("trim", "trimAscii") do
      val allocs = (input: String) => run(s"alloc_$member", echo(member, 1), bytes(input + "\n"))._2("allocs")
      assertEquals(allocs(" abc"), allocs("abc") + 1, member)

  test("a string trim returns unchanged is still the caller's, used after it and freed once"):
    val src = header + "fn main() -> () with Console =\n    let l = Console.readLine()\n" +
      "    Console.printLine(l.trim())\n    Console.printLine(l)\n" +
      "    Console.printLine(l.trimAscii())\n    Console.printLine(l)\n"
    assertEquals(String(run("trim_kept", src, bytes("abc\n"))._1, "ISO-8859-1"), "abc\n" * 4)

  test("parse is a member of the integer and float types only"):
    val missing = Map("bool" -> "member parse of bool", "char" -> "member parse of char", "String" -> "String.parse")
    for (t, what) <- missing do
      val bad = fixed.Compiler.compile(fixed.CompilationUnit(fixed.util.SourceFile.fromString(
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
