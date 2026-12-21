package fixed.backend

/** A wildcard that drops an owned part of a destructured value (`docs/plans/resource-ownership.md`, item 52), whose
  * release aborts: the siblings the pattern still owns there are cleaned, each once, last acquired first, and the first
  * failure is the one handled, later ones suppressed. Siblings are the parts bound before the wildcard (their binders),
  * the parts not yet bound (loaded first), and other wildcards that drop parts later, in `let` patterns, nested tuple and
  * data patterns, and `match` cases, guarded ones included: a guard binds its case without the drops, which run once,
  * when the case is taken. A recording `release` prints each attempt; every program runs in each build mode, the
  * row-by-row `match` lowering included, with no leak.
  */
class WildcardSiblingCleanupRunSuite extends munit.FunSuite, EmitHarness:

  private val prelude =
    """use std.io.Console
      |
      |data H:
      |    H(n: u64, fails: bool)
      |
      |H satisfies Resource of (Console + Fail of String):
      |    fn release =
      |        Console.printLine("release ".concat(self.n.show()))
      |        if self.fails: Fail.fail("fail ".concat(self.n.show())) else: ()
      |
      |data P:
      |    P(a: H, b: H, c: H)
      |
      |data O:
      |    Two(a: H, b: H)
      |    One(a: H)
      |
      |fn sink(consume h: H) -> () with Console + Fail of String =
      |    Console.printLine("sink ".concat(h.n.show()))
      |    ()
      |
      |""".stripMargin

  private def main(calls: String*): String =
    "fn main() -> () with Console =\n" + calls.map(c =>
      s"    handle $c:\n        Fail.fail(e) => Console.printLine(e)\n"
    ).mkString + "    Console.printLine(\"end\")\n"

  private val all = modes :+ Mode(budget = 0)

  test("a let pattern's dropped part that aborts cleans the siblings bound before it and those not yet bound"):
    val src = prelude +
      """fn later() -> () with Console + Fail of String =
        |    let (_, h) = (H.H(1, true), H.H(2, false))
        |    sink(h)
        |
        |fn between() -> () with Console + Fail of String =
        |    let P.P(a, _, c) = P.P(H.H(3, false), H.H(4, true), H.H(5, false))
        |    sink(a)
        |    sink(c)
        |
        |fn nested() -> () with Console + Fail of String =
        |    let ((a, _), c) = ((H.H(6, false), H.H(7, true)), H.H(8, false))
        |    sink(a)
        |    sink(c)
        |
        |fn inner() -> () with Console + Fail of String =
        |    let (_, (b, _)) = (H.H(9, true), (H.H(10, false), H.H(11, false)))
        |    sink(b)
        |
        |fn ok() -> () with Console + Fail of String =
        |    let P.P(a, _, c) = P.P(H.H(12, false), H.H(13, false), H.H(14, false))
        |    sink(c)
        |    sink(a)
        |
        |""".stripMargin + main("later()", "between()", "nested()", "inner()", "ok()")
    check(
      "wildsib_let",
      src,
      "release 1\nrelease 2\nfail 1\n" + "release 4\nrelease 5\nrelease 3\nfail 4\n" +
        "release 7\nrelease 8\nrelease 6\nfail 7\n" + "release 9\nrelease 11\nrelease 10\nfail 9\n" +
        "release 13\nsink 14\nrelease 14\nsink 12\nrelease 12\nend\n",
      in = all
    )

  test("a later dropped part is a sibling still owned, cleaned once; one already dropped is not cleaned again"):
    val src = prelude +
      """fn twoDrops() -> () with Console + Fail of String =
        |    let P.P(_, a, _) = P.P(H.H(1, true), H.H(2, false), H.H(3, true))
        |    sink(a)
        |
        |fn droppedFirst() -> () with Console + Fail of String =
        |    let ((_, a), _) = ((H.H(4, false), H.H(5, false)), H.H(6, true))
        |    sink(a)
        |
        |""".stripMargin + main("twoDrops()", "droppedFirst()")
    check(
      "wildsib_twodrops",
      src,
      "release 1\nrelease 3\nrelease 2\nfail 1\n" + "release 4\nrelease 6\nrelease 5\nfail 6\nend\n",
      in = all
    )

  test("a match case's dropped part is released once, its siblings protected, guards binding without drops"):
    val src = prelude +
      """fn pair(f: bool) -> () with Console + Fail of String =
        |    match (H.H(1, f), H.H(2, false)):
        |        (_, b) => sink(b)
        |
        |fn guarded(g: bool) -> () with Console + Fail of String =
        |    match (H.H(3, true), H.H(4, false)):
        |        (_, b) if g => sink(b)
        |        (a, _) => sink(a)
        |
        |fn variant() -> () with Console + Fail of String =
        |    match O.Two(H.H(5, true), H.H(6, false)):
        |        O.Two(_, b) => sink(b)
        |        O.One(a) => sink(a)
        |
        |fn nested(g: bool) -> () with Console + Fail of String =
        |    match ((H.H(7, false), H.H(8, true)), H.H(9, false)):
        |        ((a, _), c) if g =>
        |            sink(c)
        |            sink(a)
        |        (_, c) => sink(c)
        |
        |""".stripMargin + main(
        "pair(true)",
        "pair(false)",
        "guarded(true)",
        "guarded(false)",
        "variant()",
        "nested(true)",
        "nested(false)"
      )
    check(
      "wildsib_case",
      src,
      "release 1\nrelease 2\nfail 1\n" + "release 1\nsink 2\nrelease 2\n" + "release 3\nrelease 4\nfail 3\n" +
        "release 4\nsink 3\nrelease 3\nfail 3\n" + "release 5\nrelease 6\nfail 5\n" +
        "release 8\nrelease 9\nrelease 7\nfail 8\n" + "release 8\nrelease 7\nrelease 9\nfail 8\nend\n",
      in = all
    )
