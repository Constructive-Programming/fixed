package fixed.typer

import fixed.util.{DiagCode, Diagnostic, SourceFile}

/** Effect rows (`docs/plans/phase-3.2-effects.md`): declared-row checks, ambient pass-through,
  * handler subtraction, coverage and abortive `resume`.
  */
class EffectsSuite extends munit.FunSuite, TyperTestSupport:

  private val ask = "effect Ask:\n    fn ask(prompt: String) -> u64\n"

  /** Diagnostics of a whole unit after `TyperPhase`, errors and warnings alike, the namer's included. */
  private def diags(code: String): List[Diagnostic] =
    val tree = parsed(SourceFile.fromString("<unit>", code))
    val (table, namerDiags) = Namer.index(tree)
    TyperPhase.typeBodies(tree, table).report(namerDiags).diags

  private def codes(code: String): List[DiagCode] = diags(code).map(_.code)

  test("an operation performs its effect; the body must declare it"):
    assertEquals(codes(ask + "fn f() -> u64 with Ask = Ask.ask(\"q\")\n"), Nil)
    assertEquals(codes(ask + "fn f() -> u64 = Ask.ask(\"q\")\n"), List(DiagCode.E080))

  test("a declared effect never performed is a warning"):
    assertEquals(
      diags(ask + "fn f() -> u64 with Ask = 1\n").map(d => (d.code, d.isError)),
      List((DiagCode.W081, false))
    )

  test("a call performs the callee's declared row"):
    val decls = ask + "fn f() -> u64 with Ask = Ask.ask(\"q\")\n"
    assertEquals(codes(decls + "fn g() -> u64 with Ask = f()\n"), Nil)
    assertEquals(codes(decls + "fn g() -> u64 = f()\n"), List(DiagCode.E080))

  test("a callback for a parameter without `with` passes its row to the caller (Rule E5.5.a)"):
    val decls = ask + "fn apply(f: () -> u64) -> u64 = f()\n"
    assertEquals(codes(decls + "fn g() -> u64 with Ask = apply(() -> Ask.ask(\"q\"))\n"), Nil)
    assertEquals(codes(decls + "fn g() -> u64 = apply(() -> Ask.ask(\"q\"))\n"), List(DiagCode.E080))

  test("a callback for a parameter with `with` is bounded by it, and its row stays there"):
    val decls = ask + "effect Other:\n    fn other -> u64\n" +
      "fn run(f: () -> u64 with Ask) -> u64 =\n    handle f():\n        Ask.ask(p) => resume(1)\n"
    assertEquals(codes(decls + "fn g() -> u64 = run(() -> Ask.ask(\"q\"))\n"), Nil)
    val other = decls + "fn g() -> u64 = run(() -> Other.other)\n"
    assertEquals(
      diags(other).map(d => (d.code, d.span.start, d.message)),
      List((DiagCode.E080, other.indexOf("() -> Other"), "effect Other is not declared by the expected function type"))
    )

  test("Rule Q5.13.a.1: only effects whose operations abort enter a lane of a `par`"):
    val decls = ask + "effect Stop:\n    fn stop(n: u64) -> !\n\nfn two(a: u64, b: u64) -> u64 = a\n\n" +
      "fn asks() -> u64 with Ask = Ask.ask(\"q\")\n\nfn stops() -> u64 with Stop = Stop.stop(1)\n\n" +
      "fn spins() -> u64 with Diverge = spins()\n\n"
    val g = (row: String, lane: String) => codes(decls + s"fn g() -> u64$row = par two($lane, two(1, 2))\n")
    assertEquals(g(" with Stop", "stops()"), Nil)
    assertEquals(g(" with Ask", "asks()"), List(DiagCode.E113))
    assertEquals(g(" with Diverge", "spins()"), List(DiagCode.E113))
    assertEquals(g("", "asks()").toSet, Set(DiagCode.E080, DiagCode.E113))
    val inside = "fn told() -> u64 =\n    handle asks():\n        Ask.ask(p) => resume(1)\n\n"
    assertEquals(codes(decls + inside + "fn g() -> u64 = par two(told(), two(1, 2))\n"), Nil)
    val outside = decls + "fn g() -> u64 =\n    handle par two(asks(), two(1, 2)):\n        Ask.ask(p) => resume(1)\n"
    assertEquals(codes(outside), List(DiagCode.E113), "the handler is outside the lane")
    val filled = (step: String) =>
      codes(decls + s"fn g() -> Array of u64 with Stop + Ask = par Updating.tabulate(stops(), (i) -> $step)\n")
    assertEquals(filled("stops()").filter(_ == DiagCode.E113), Nil)
    assertEquals(filled("asks()"), List(DiagCode.E113), "Rule Q5.13.e.2: the steps are in the lanes")

  test("handle removes the effects its clauses name, and passes the rest"):
    val decls = ask + "effect Other:\n    fn other -> u64\n"
    val handled =
      "    handle (do:\n        Other.other\n        Ask.ask(\"q\")\n    ):\n        Ask.ask(p) => resume(1)\n"
    assertEquals(codes(decls + "fn g() -> u64 with Other =\n" + handled), Nil)
    assertEquals(codes(decls + "fn g() -> u64 =\n" + handled), List(DiagCode.E080))

  test("Rules E5.1 & E6.6: returning a function keeps its latent row out of the handle's row"):
    val keep =
      "fn keep(f: () -> u64 with Ask) -> (() -> u64 with Ask) =\n" +
        "    handle (do:\n        Ask.ask(\"q\")\n        f):\n        Ask.ask(p) => resume(0)\n" +
        "fn keepIdentity(f: () -> u64 with Ask) -> (() -> u64 with Ask) =\n" +
        "    handle (do:\n        Ask.ask(\"q\")\n        f):\n        Ask.ask(p) => resume(0)\n        return(v) => v\n"
    assertEquals(codes(ask + keep), Nil)
    val invoked = ask + keep + "fn run(f: () -> u64 with Ask) -> u64 with Ask = keep(f)()\n"
    assertEquals(codes(invoked), Nil)
    val bad = ask + keep + "fn run(f: () -> u64 with Ask) -> u64 = keepIdentity(f)()\n"
    assertEquals(
      diags(bad).map(d => (d.code, d.span.start, d.message)),
      List((DiagCode.E080, bad.indexOf("keepIdentity(f)()"), "effect Ask is not declared by run"))
    )

  test("Rules E5.1 & E6.6: a handle's row includes residual subject and clause effects"):
    val decls =
      "effect Handled:\n    fn op -> u64\n" +
        "effect SubjectRest:\n    fn op -> u64\n" +
        "effect OpClause:\n    fn op -> u64\n" +
        "effect ReturnClause:\n    fn op -> u64\n"
    def inner(row: String) =
      decls + s"fn inner() -> u64$row =\n" +
        "    handle (do:\n        SubjectRest.op\n        Handled.op):\n" +
        "        Handled.op() => resume(OpClause.op)\n" +
        "        return(_v) => ReturnClause.op\n"
    assertEquals(codes(inner(" with SubjectRest + OpClause + ReturnClause")), Nil)
    assertEquals(codes(inner(" with SubjectRest + OpClause")), List(DiagCode.E080))
    assertEquals(codes(inner(" with SubjectRest + ReturnClause")), List(DiagCode.E080))
    assertEquals(codes(inner(" with OpClause + ReturnClause")), List(DiagCode.E080))

  test("a handler covers every operation of each effect it names"):
    val two = "effect Two:\n    fn one -> u64\n    fn two -> u64\n"
    assertEquals(
      codes(two + "fn g() -> u64 =\n    handle Two.one:\n        Two.one() => resume(1)\n"),
      List(DiagCode.E093)
    )

  test("a second clause of one operation is W092, at that clause; clauses of two operations, or unknown, are not"):
    val two = "effect Two:\n    fn one -> u64\n    fn two -> u64\n"
    def handle(clauses: String*) = two + "fn g() -> u64 =\n    handle Two.one:\n" +
      clauses.map("        " + _ + "\n").mkString
    assertEquals(codes(handle("Two.one() => resume(1)", "Two.two() => resume(2)")), Nil)
    val dup = handle("Two.one() => resume(1)", "Two.two() => resume(2)", "Two.one() => resume(3)")
    assertEquals(
      diags(dup).map(d => (d.code, d.isError, d.span.start)),
      List((DiagCode.W092, false, dup.indexOf("Two.one() => resume(3)")))
    )
    val unknown = handle("Two.one() => resume(1)", "Two.two() => resume(2)", "Two.six() => 0", "Two.six() => 0")
    assertEquals(codes(unknown).filter(_ == DiagCode.W092), Nil)

  test("an abortive operation's clause cannot resume"):
    val body = "fn g() -> u64 =\n    handle Fail.fail(\"x\"):\n        Fail.fail(e) => resume(1)\n"
    assertEquals(codes(body), List(DiagCode.T019))

  test("a clause's parameters take the subject's effect arguments"):
    val decls = "fn inner() -> u64 with Fail of String = Fail.fail(\"x\")\nfn len(s: String) -> u64 = 0\n"
    assertEquals(codes(decls + "fn g() -> u64 =\n    handle inner():\n        Fail.fail(e) => len(e)\n"), Nil)
    val wrong = "fn inner() -> u64 with Fail of u64 = Fail.fail(1)\nfn len(s: String) -> u64 = 0\n"
    assertEquals(
      codes(wrong + "fn g() -> u64 =\n    handle inner():\n        Fail.fail(e) => len(e)\n"),
      List(DiagCode.T002)
    )

  test("main performs only effects the runtime handles (Rule E5.4)"):
    assertEquals(codes("use std.io.Console\nfn main() -> () with Console = Console.printLine(\"hi\")\n"), Nil)
    assertEquals(codes("fn main() -> () with Fail of String = Fail.fail(\"x\")\n"), List(DiagCode.T016))

  test("a name that std.io does not declare is one T001 at the `use`; an unknown module stays an opaque import"):
    val main = "fn main() -> () with Consle =\n    Consle.printLine(\"x\")\n"
    assertEquals(diags("use std.io.Consle\n" + main).map(d => (d.code, d.span.start)), List((DiagCode.T001, 0)))
    assertEquals(codes("use std.io.{Console, Consle}\nfn f() -> u64 = 0\n"), List(DiagCode.T001))
    assertEquals(
      diags("use acme.Consle\nfn f() -> () = Consle.printLine(\"x\")\n").map(d => (d.code, d.isError, d.message)),
      List((DiagCode.T005, false, "`Consle.printLine` is not supported by the typer yet"))
    )

  test("a row variable carries a callback's other effects to the receiver's row (Rule E8.2)"):
    val decls = ask + "effect Other:\n    fn other -> u64\n" +
      "fn run(f: () -> u64 with Ask + E) -> u64 with E =\n    handle f():\n        Ask.ask(p) => resume(1)\n"
    val both = "run(() -> Ask.ask(\"q\") + Other.other)\n"
    assertEquals(codes(decls + "fn g() -> u64 with Other + Overflow = " + both), Nil)
    assertEquals(codes(decls + "fn g() -> u64 with Overflow = " + both), List(DiagCode.E080))
    assertEquals(codes(decls + "fn g() -> u64 = run(() -> Ask.ask(\"q\"))\n"), Nil)

  test("inside its own body, a row variable is rigid"):
    val decls = ask + "fn each(f: () -> u64 with E) -> u64 with E = f()\n"
    assertEquals(codes(decls), Nil)
    assertEquals(codes(ask + "fn bad(f: () -> u64 with E) -> u64 = f()\n"), List(DiagCode.E080))
    assertEquals(
      codes(ask + "fn leak(f: () -> u64 with E) -> u64 with E = Ask.ask(\"q\")\n"),
      List(DiagCode.E080, DiagCode.W081)
    )

  test("Rules S3.7.c & E3.6.e.11: String.fromUtf8 performs no Decode on elements shown to be ascii()"):
    val refined = "Array of u8 is ascii()"
    val digit = "fn digit(n: u64) -> u8 is ascii() = 48 + (n % 10).toU8()\n"
    val shown = List(
      "fn f(n: u64) -> String = String.fromUtf8(Updating.tabulate(n, (i) -> if i % 2 == 0: 42 else: 45))\n",
      s"${digit}fn f() -> String = String.fromUtf8(Updating.tabulate(3, digit))\n",
      s"fn f(b: $refined) -> String = String.fromUtf8(b)\n",
      s"fn f(b: $refined, c: u8) -> $refined = if b.size() > 0 && c < 9: b.set(0, c) else: b\n" +
        "fn g() -> String =\n    let a = f(Updating.tabulate(3, (_i) -> 65), 1)\n    String.fromUtf8(a)\n",
      s"fn f(b: $refined) -> String with OutOfBounds =\n" +
        "    String.fromUtf8(Updating.tabulate(b.size(), (i) -> b.at(i)))\n",
      "fn f(t: String) -> String = String.fromUtf8(t.bytes())\n"
    )
    shown.foreach(src => assertEquals(codes(src), Nil, src))
    val open = List(
      "fn f(c: u8) -> String = String.fromUtf8(Updating.tabulate(3, (_i) -> c))\n",
      "fn f(b: Array of u8) -> String = String.fromUtf8(b)\n",
      s"fn f(b: $refined, c: u8) -> String = String.fromUtf8(if b.size() > 0: b.set(0, c) else: b)\n",
      "fn low() -> cap of u8 =\n    prop inside: Self < 129\n" +
        "fn f(b: Array of u8 is low()) -> String = String.fromUtf8(b)\n",
      """data Mine:
        |    Mine(n: u64)
        |Mine satisfies Indexed of (u64, u8):
        |    fn get(i: u64) = if i < self.n: Optional.some(200) else: Optional.none
        |Mine satisfies Sized of (u8, u64):
        |    fn size = self.n
        |Mine satisfies DenseIndexed of (u8, u64):
        |    assume prop validIndex
        |Mine satisfies Updating of (u8, u64):
        |    Self.fn tabulate(size: u64, f: u64 -> u8) = Mine.Mine(size)
        |    fn set(index: u64, value: u8) = self
        |    assume prop validIndex
        |fn f() -> String = String.fromUtf8(Updating.tabulate(3, (_i) -> 65))
        |""".stripMargin
    )
    open.foreach(src => assertEquals(codes(src), List(DiagCode.E080), src))
    val take = s"fn take(b: $refined) -> u64 = b.size()\n"
    val unproved = List(
      s"${take}fn f(b: Array of u8) -> u64 = take(b)\n",
      s"${take}fn f(c: u8) -> u64 = take(Updating.tabulate(3, (_i) -> c))\n",
      s"fn f() -> $refined = Updating.tabulate(3, (_i) -> 128)\n",
      s"fn f(g: ($refined) -> u64) -> u64 = 1\n",
      s"data D(b: $refined)\n"
    )
    unproved.foreach(src => assertEquals(codes(src), List(DiagCode.E107), src))
    assertEquals(
      codes("fn f() -> String with Decode = String.fromUtf8(Updating.tabulate(3, (_i) -> 65))\n"),
      List(DiagCode.W081)
    )

  test(
    "Rules S3.7.a & E5.4: Console.readLine and String.fromUtf8 require Decode; Console.readBytes does not; main may leave Decode"
  ):
    val readLineNoDecode = "use std.io.Console\nfn main() -> () with Console = Console.printLine(Console.readLine())\n"
    assertEquals(codes(readLineNoDecode), List(DiagCode.E080))
    val readLineOk =
      "use std.io.Console\nfn main() -> () with Console + Decode = Console.printLine(Console.readLine())\n"
    assertEquals(codes(readLineOk), Nil)
    val readBytesOk = "use std.io.Console\nfn f() -> Bytes with Console = Console.readBytes()\n"
    assertEquals(codes(readBytesOk), Nil)
    val fromUtf8NoDecode = "fn f(b: Bytes) -> String = String.fromUtf8(b)\n"
    assertEquals(codes(fromUtf8NoDecode), List(DiagCode.E080))
    val fromUtf8Ok = "fn f(b: Bytes) -> String with Decode = String.fromUtf8(b)\n"
    assertEquals(codes(fromUtf8Ok), Nil)
    val handled = "use std.io.Console\nfn f() -> String with Console =\n" +
      "    handle Console.readLine():\n        Decode.invalidUtf8(at) => at.show()\n"
    assertEquals(codes(handled), Nil)
    val noResume = "fn f(b: Bytes) -> String =\n    handle String.fromUtf8(b):\n" +
      "        Decode.invalidUtf8(_) => resume(\"x\")\n"
    assertEquals(codes(noResume), List(DiagCode.T019))
    val decodeHandlers = "use std.io.Console\nfn g() -> () with Console =\n" +
      "    let _a = decodeOrNone(() -> Console.readLine())\n" +
      "    let _b = decodeOrError(() -> Console.readLine())\n    ()\n"
    assertEquals(codes(decodeHandlers), Nil)

    /** Two values compared are of one type: `B is Bytes` names it (each bare `Bytes` is a bound of its own, Rule 5.8.a). */
    val bytesCaps =
      "fn checkSeq(b: B is Bytes, c: B) -> bool =\n" +
        "    let _n = b.size()\n    let _h = b.head()\n    let _t = b.tail()\n" +
        "    let _e = Bytes.empty()\n    let _k = Bytes.cons(65, b)\n" +
        "    b == c && b < c\n"
    assertEquals(codes(bytesCaps), Nil)

  test("Rule E8.2: a member that calls itself on a part, in a function it gives another, has its own row there"):
    val decls = "cap Walk:\n    fn walk(f: Part -> u64) -> u64\ndata In of A: In(a: A)\nIn satisfies Walk:\n" +
      "    fn walk(f: Part -> u64) = f(self.a)\ndata Out of A: Out(all: List of (In of A))\nOut satisfies Walk:\n"
    assertEquals(
      codes(decls + "    fn walk(f: Part -> u64) = self.all.fold(0, (n, x) -> n.wrappingAdd(Walk.walk(x, f)))\n"),
      Nil
    )
    val asks =
      "    fn walk(f: Part -> u64) = self.all.fold(0, (n, x) -> n.wrappingAdd(Walk.walk(x, (_) -> Ask.ask(\"q\"))))\n"
    assertEquals(codes(ask + decls + asks), List(DiagCode.E080))
