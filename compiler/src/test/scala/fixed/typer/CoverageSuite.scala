package fixed.typer

import fixed.diagnostics.{DiagCode, Diagnostic}
import fixed.driver.{CompilationUnit, Compiler}
import fixed.source.SourceFile

/** `E091` and `E093` (`spec/pattern_matching.md` Rules M6.1, M6.4.c; `spec/effects.md` §5.3; the owner's decision of
  * 2026-12-16, "point 3: A"): the specs' numbers, their messages, and suggestions that compile once pasted.
  */
class CoverageSuite extends munit.FunSuite:

  private val header = "data L:\n    E\n    C(h: u64, t: L)\n    D(x: u64)\n\n" +
    "effect Log:\n    fn log(msg: String, level: u64) -> ()\n    fn flush() -> ()\n\n"

  private def errors(src: String): List[Diagnostic] =
    Compiler.compile(CompilationUnit(SourceFile.fromString("t", src))).diagnostics.filter(_.isError).toList

  private def warnings(src: String): List[Diagnostic] =
    Compiler.compile(CompilationUnit(SourceFile.fromString("t", src))).diagnostics
      .filter(d => !d.isError && d.code == DiagCode.W092)
      .toList

  /** `src` with the suggestion of `d` pasted after the line holding `after`, at that line's indentation, each `...`
    * body written as `body`.
    */
  private def pasted(src: String, after: String, d: Diagnostic, body: String = "=> unreachable"): String =
    val lines = src.linesIterator.toList
    val at = lines.indexWhere(_.contains(after))
    val indent = lines(at).takeWhile(_ == ' ')
    val added =
      d.suggestion.getOrElse(fail(s"no suggestion: $d")).linesIterator.map(indent + _.replace("=> ...", body)).toList
    (lines.take(at + 1) ++ added ++ lines.drop(at + 1)).mkString("", "\n", "\n")

  test("a match that is not exhaustive is E091 naming a missing value, with one case per missing constructor"):
    val src = header + "fn f(l: L) -> u64 =\n    match l:\n        L.E => 0\n\nfn main() -> () = ()\n"
    val List(d) = errors(src): @unchecked
    assertEquals((d.code, d.message), (DiagCode.E091, "non-exhaustive match: missing case L.C(_, _)"))
    assertEquals(d.suggestion, Some("L.C(_, _) => ...\nL.D(_) => ..."))
    assertEquals(errors(pasted(src, "L.E => 0", d)), Nil)

  test("a pasted case whose body is not written does not parse"):
    val src = header + "fn f(l: L) -> u64 =\n    match l:\n        L.E => 0\n\nfn main() -> () = ()\n"
    val List(d) = errors(src): @unchecked
    assertEquals(
      errors(pasted(src, "L.E => 0", d, "=> ...")).map(e => (e.code, e.message)),
      List.fill(2)((DiagCode.P007, "expected an expression: write the body in place of `...`"))
    )

  test("below the top the suggestion is the value the check names; pasted, the error moves to the next one"):
    val src = header +
      "fn g(b: bool, l: L) -> u64 =\n    match (b, l):\n        (true, _) => 1\n        (false, L.E) => 2\n\n" +
      "fn main() -> () = ()\n"
    val List(d) = errors(src): @unchecked
    assertEquals(d.suggestion, Some("(false, L.C(_, _)) => ..."))
    val List(next) = errors(pasted(src, "(false, L.E) => 2", d)): @unchecked
    assertEquals((next.code, next.message), (DiagCode.E091, "non-exhaustive match: missing case (false, L.D(_))"))

  test("a number's other values are `_`; a guarded case counts for nothing"):
    val numbers = header + "fn n(x: u64) -> u64 =\n    match x:\n        0 => 1\n\nfn main() -> () = ()\n"
    val List(d) = errors(numbers): @unchecked
    assertEquals(d.suggestion, Some("_ => ..."))
    assertEquals(errors(pasted(numbers, "0 => 1", d)), Nil)
    val guarded = header + "fn h(l: L) -> u64 =\n    match l:\n        L.E => 0\n        L.D(x) if x > 0 => x\n" +
      "        L.C(_, _) => 1\n\nfn main() -> () = ()\n"
    assertEquals(errors(guarded).flatMap(_.suggestion), List("L.D(_) => ..."))

  test("a handler that misses an operation is E093 with its clause head, parameters named as declared"):
    val src = header +
      "fn noisy() -> u64 with Log =\n    Log.flush()\n    3\n\nfn h() -> u64 =\n    handle noisy():\n" +
      "        Log.flush() => resume(())\n        return(v) => v\n\nfn main() -> () = ()\n"
    val List(d) = errors(src): @unchecked
    assertEquals((d.code, d.message), (DiagCode.E093, "handler does not cover operations Log.log"))
    assertEquals(d.suggestion, Some("Log.log(msg, level) => ..."))
    assertEquals(errors(pasted(src, "Log.flush() => resume", d)), Nil)

  test("Rule M7.1: a duplicate bool case warns at that case only and still compiles"):
    val src =
      "fn choose(x: bool) -> u64 =\n    match x:\n        true => 1\n        true => 2\n        false => 3\n\n" +
        "fn main() -> () = ()\n"
    val List(w) = warnings(src): @unchecked
    assertEquals(errors(src), Nil)
    val second = src.indexOf("true", src.indexOf("true") + 1)
    assertEquals(w.span.start, second)
    assertEquals(w.message, "unreachable match case true: subsumed by earlier case true")

  test("Rule M7.1: duplicate literals are dead, and a wildcard covers later literals"):
    val ints =
      "fn f(x: u64) -> u64 =\n    match x:\n        0 => 1\n        0 => 2\n        _ => 3\n\nfn main() -> () = ()\n"
    val List(w1) = warnings(ints): @unchecked
    assertEquals(w1.message, "unreachable match case 0: subsumed by earlier case 0")
    val strings =
      "fn f(s: String) -> u64 =\n    match s:\n        _ => 2\n        \"a\" => 3\n\n" +
        "fn main() -> () = ()\n"
    val List(w2) = warnings(strings): @unchecked
    assertEquals(w2.message, "unreachable match case \"a\": subsumed by earlier case _")

  test("Rule M7.1: nested patterns detect joint subsumption and name both covering cases"):
    val src = "fn f(p: (bool, bool)) -> u64 =\n    match p:\n        (true, true) => 1\n" +
      "        (true, false) => 2\n        (true, _) => 3\n        _ => 4\n\nfn main() -> () = ()\n"
    val List(w) = warnings(src): @unchecked
    assertEquals(w.message, "unreachable match case (true, _): subsumed by earlier cases (true, true), (true, false)")
    assertEquals(errors(src), Nil)

  test("Rule M7.1: an or-pattern case warns only when every alternative is dead"):
    val partly =
      "fn f(x: bool) -> u64 =\n    match x:\n        true => 1\n        true | false => 2\n        false => 3\n\n" +
        "fn main() -> () = ()\n"
    val List(w1) = warnings(partly): @unchecked
    assertEquals(w1.message, "unreachable match case false: subsumed by earlier case true | false")
    val wholly =
      "fn f(x: bool) -> u64 =\n    match x:\n        true => 1\n        false => 2\n        true | false => 3\n\n" +
        "fn main() -> () = ()\n"
    val List(w2) = warnings(wholly): @unchecked
    assertEquals(w2.message, "unreachable match case true | false: subsumed by earlier cases true, false")
    assertEquals(w2.span.start, wholly.indexOf("true | false"))

  test("Rule M7.1: wildcards, binders and guards cover soundly"):
    val wild =
      "fn f(x: bool) -> u64 =\n    match x:\n        _ => 1\n        true => 2\n\nfn main() -> () = ()\n"
    val List(w) = warnings(wild): @unchecked
    assertEquals(w.message, "unreachable match case true: subsumed by earlier case _")
    val guarded =
      "fn f(x: bool, flag: bool) -> u64 =\n    match x:\n        _ if flag => 1\n        true => 2\n        false => 3\n\n" +
        "fn main() -> () = ()\n"
    assertEquals(warnings(guarded), Nil)
    val falseGuard =
      "fn f(x: bool) -> u64 =\n    match x:\n        _ if false => 1\n        true => 2\n        false => 3\n\n" +
        "fn main() -> () = ()\n"
    assertEquals(warnings(falseGuard), Nil)
    val trueGuard =
      "fn f(x: bool, flag: bool) -> u64 =\n    match x:\n        _ if !false && (true || flag) && 1 == 1 => 1\n        true => 2\n" +
        "        false => 3\n\nfn main() -> () = ()\n"
    assertEquals(
      warnings(trueGuard).map(_.message).sorted,
      List(
        "unreachable match case false: subsumed by earlier case _",
        "unreachable match case true: subsumed by earlier case _"
      )
    )
    val guardedCurrent =
      "fn f(x: bool, flag: bool) -> u64 =\n    match x:\n        true if flag => 1\n        true => 2\n        false => 3\n\n" +
        "fn main() -> () = ()\n"
    assertEquals(warnings(guardedCurrent), Nil)

  test("Rule M7.1: recursive data terminates and warns a redundant wildcard once"):
    val src =
      "data Chain:\n    End\n    Next(rest: Chain)\n\n" +
        "fn f(x: Chain) -> u64 =\n    match x:\n        _ => 1\n        _ => 2\n\n" +
        "fn main() -> () = ()\n"
    val List(w) = warnings(src): @unchecked
    assertEquals(errors(src), Nil)
    assertEquals(w.message, "unreachable match case _: subsumed by earlier case _")
    assertEquals(w.span.start, src.indexOf("_ => 2"))

  test("Rule M7.1: explicit complete constructors on recursive data terminate and keep joint support"):
    val chain = "data Chain:\n    End\n    Next(rest: Chain)\n\n"
    val complete =
      chain + "fn f(x: Chain) -> u64 =\n    match x:\n        Chain.End => 1\n        Chain.Next(_) => 2\n" +
        "        _ => 3\n\nfn main() -> () = ()\n"
    val List(w1) = warnings(complete): @unchecked
    assertEquals(w1.message, "unreachable match case _: subsumed by earlier cases Chain.End, Chain.Next(_)")
    val joint =
      chain + "fn f(x: Chain) -> u64 =\n    match x:\n        Chain.Next(Chain.End) => 1\n" +
        "        Chain.Next(Chain.Next(_)) => 2\n        Chain.Next(_) => 3\n        Chain.End => 4\n\n" +
        "fn main() -> () = ()\n"
    val List(w2) = warnings(joint): @unchecked
    assertEquals(
      w2.message,
      "unreachable match case Chain.Next(_): subsumed by earlier cases Chain.Next(Chain.End), Chain.Next(Chain.Next(_))"
    )
    val partial =
      chain + "fn f(x: Chain) -> u64 =\n    match x:\n        Chain.End => 1\n        _ => 2\n\nfn main() -> () = ()\n"
    assertEquals(errors(partial), Nil)
    assertEquals(warnings(partial), Nil)

  test("Rule M7.1: mutually recursive data and guards stay finite and conservative"):
    val mutual =
      "data A:\n    AEnd\n    AStep(b: B)\n\ndata B:\n    BEnd\n    BBack(a: A)\n\n" +
        "rec fn f(a: A) -> u64 =\n    match a:\n        A.AEnd => 1\n        A.AStep(B.BEnd) => 2\n" +
        "        A.AStep(B.BBack(_)) => 3\n        _ => 4\n\nfn main() -> () = ()\n"
    val List(w) = warnings(mutual): @unchecked
    assertEquals(errors(mutual), Nil)
    assertEquals(
      w.message,
      "unreachable match case _: subsumed by earlier cases A.AEnd, A.AStep(B.BEnd), A.AStep(B.BBack(_))"
    )
    val chain = "data Chain:\n    End\n    Next(rest: Chain)\n\n"
    val guarded =
      chain + "fn f(x: Chain, flag: bool) -> u64 =\n    match x:\n        _ if flag => 1\n        Chain.End => 2\n" +
        "        Chain.Next(_) => 3\n\nfn main() -> () = ()\n"
    assertEquals(warnings(guarded), Nil)
    val trueGuard =
      chain + "fn f(x: Chain, flag: bool) -> u64 =\n    match x:\n        _ if !false && (true || flag) => 1\n" +
        "        Chain.End => 2\n        Chain.Next(_) => 3\n\nfn main() -> () = ()\n"
    assertEquals(
      warnings(trueGuard).map(_.message).sorted,
      List(
        "unreachable match case Chain.End: subsumed by earlier case _",
        "unreachable match case Chain.Next(_): subsumed by earlier case _"
      )
    )

  test("Rule M7.1: a redundant catch-all after a complete list match warns once"):
    val src =
      "fn f(xs: List of u64) -> u64 =\n    match xs:\n        List.Nil => 0\n        List.Cons(_, _) => 1\n" +
        "        _ => 2\n\nfn main() -> () = ()\n"
    val List(w) = warnings(src): @unchecked
    assertEquals(errors(src), Nil)
    assertEquals(w.message, "unreachable match case _: subsumed by earlier cases List.Nil, List.Cons(_, _)")
    assertEquals(w.span.start, src.indexOf("_ => 2"))
    val nested =
      "fn g(xs: List of u64) -> u64 =\n    match xs:\n        List.Nil => 0\n" +
        "        List.Cons(_, List.Nil) => 1\n        List.Cons(_, List.Cons(_, _)) => 2\n\n" +
        "fn main() -> () = ()\n"
    assertEquals(errors(nested), Nil)
    assertEquals(warnings(nested), Nil)

  test("Rule M7.1: wildcard products over wide bool fields do not expand exponentially"):
    val width = 16
    val fields = List.tabulate(width)(i => s"b$i: bool").mkString(", ")
    val rows = (0 until width).flatMap { i =>
      List("true", "false").map { value =>
        val pats = List.tabulate(width)(j => if j == i then value else "_").mkString(", ")
        s"        Wide.Wide($pats) => 1"
      }
    }.mkString("\n")
    val src =
      s"data Wide:\n    Wide($fields)\n\nfn f(w: Wide) -> u64 =\n    match w:\n$rows\n        _ => 2\n\n" +
        "fn main() -> () = ()\n"
    val ws = warnings(src)
    assertEquals(errors(src), Nil)
    assertEquals(ws.size, 2 * width - 1)
    assertEquals(
      ws.last.message,
      "unreachable match case _: subsumed by earlier cases Wide.Wide(true, _, " +
        List.fill(width - 2)("_").mkString(", ") + "), Wide.Wide(false, _, " +
        List.fill(width - 2)("_").mkString(", ") + ")"
    )
    val tuples =
      "fn f(p: ((bool, bool), (bool, bool))) -> u64 =\n    match p:\n        ((true, true), _) => 1\n" +
        "        ((true, false), _) => 2\n        ((true, _), _) => 3\n        _ => 4\n\nfn main() -> () = ()\n"
    assertEquals(errors(tuples), Nil)
    val List(wt) = warnings(tuples): @unchecked
    assertEquals(
      wt.message,
      "unreachable match case ((true, _), _): subsumed by earlier cases ((true, true), _), ((true, false), _)"
    )

  test("Rule M7.1: uninhabited types stay conservative and opaque types still warn"):
    val empty =
      "data Empty\n\nfn f(e: Empty) -> u64 =\n    match e:\n        _ => 1\n        _ => 2\n\nfn main() -> () = ()\n"
    assertEquals(errors(empty), Nil)
    assertEquals(warnings(empty), Nil)
    val nestedEmpty =
      "data Empty\n\ndata Holder:\n    Holder(e: Empty)\n\nfn f(h: Holder) -> u64 =\n    match h:\n" +
        "        _ => 1\n        _ => 2\n\nfn main() -> () = ()\n"
    assertEquals(errors(nestedEmpty), Nil)
    assertEquals(warnings(nestedEmpty), Nil)
    val opaque =
      "fn f(x: A) -> u64 =\n    match x:\n        _ => 1\n        _ => 2\n\nfn main() -> () = ()\n"
    assertEquals(errors(opaque), Nil)
    val List(wo) = warnings(opaque): @unchecked
    assertEquals(wo.message, "unreachable match case _: subsumed by earlier case _")
