package fixed.backend

import java.io.{ByteArrayInputStream, ByteArrayOutputStream}

import scala.sys.process.{Process, ProcessLogger}

import fixed.util.DiagCode

/** `trim` and `trimAscii` on bytes that a test program cannot write as a literal: text that is not
  * valid UTF-8, read from the standard input (spec/stdlib.md Rule S3.7.b); and which types have
  * `parse` (Rules S4.9.b, S4.9.c). The programs of `modes/trim_text`, `modes/parse_int` and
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
        s"fn g(s: String) -> is Result of (String, $t) = $t.parse(s)\n"
      )))
      assertEquals(
        bad.diagnostics.map(d => (d.code, d.message)).take(1),
        List((DiagCode.T001, s"not found: $what")),
        t
      )
