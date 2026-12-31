package fixed.backend

/** `Fail.suppressed()` and its entries (`docs/plans/resource-ownership.md`, failure precedence and suppression): the
  * receiving `Fail.fail` clause reads the failures suppressed on the one it caught, in occurrence order, repeats
  * included, as an owned `List of SuppressedFailure`; `e.effectName()` names an entry's instance and `e.payload()`
  * at `Maybe of E` is `Just` only for an entry of exactly `Fail of E`. Two error types of one layout stay apart.
  * Payloads are built at run time; every program runs in each build mode and the plain build, with no leak.
  */
class SuppressedLookupRunSuite extends munit.FunSuite, EmitHarness:

  /** `IOError` and `DBError` have one layout (one `String` field each). */
  private val prelude =
    """use std.io.Console
      |
      |data IOError:
      |    IOError(message: String)
      |
      |data DBError:
      |    DBError(message: String)
      |
      |data File:
      |    File(n: u64)
      |
      |File satisfies Resource of (Console + Fail of IOError):
      |    fn release =
      |        Console.printLine("close ".concat(self.n.show()))
      |        if self.n > 1: Fail.fail(IOError.IOError("close ".concat(self.n.show()))) else: ()
      |
      |data Conn:
      |    Conn(n: u64)
      |
      |Conn satisfies Resource of (Console + Fail of DBError):
      |    fn release =
      |        Console.printLine("disconnect ".concat(self.n.show()))
      |        Fail.fail(DBError.DBError("disconnect ".concat(self.n.show())))
      |
      |fn asIO(e: SuppressedFailure) -> Maybe of IOError = e.payload()
      |fn asDB(e: SuppressedFailure) -> Maybe of DBError = e.payload()
      |
      |fn show(e: SuppressedFailure) -> String =
      |    match asIO(e):
      |        Just(io) => "io ".concat(io.message)
      |        Nothing =>
      |            match asDB(e):
      |                Just(db) => "db ".concat(db.message)
      |                Nothing => "other"
      |
      |rec fn describe(es: List of SuppressedFailure) -> () with Console =
      |    match es:
      |        Cons(e, rest) =>
      |            Console.printLine("  ".concat(e.effectName()).concat(": ").concat(show(e)))
      |            describe(rest)
      |        Nil => Console.printLine("  end")
      |
      |""".stripMargin

  test("no suppressed failure: an empty list, also where the primary is caught and on a plain abort"):
    val src = prelude +
      """fn plain(fail: bool) -> u64 with Fail of DBError =
        |    if fail: Fail.fail(DBError.DBError("plain ".concat("db"))) else: 3
        |
        |fn main() -> () with Console =
        |    let r = handle plain(true):
        |        Fail.fail(e) =>
        |            Console.printLine("caught ".concat(e.message))
        |            describe(Fail.suppressed())
        |            0
        |    Console.printLine(r.show())
        |    let s = handle plain(false):
        |        Fail.fail(e) =>
        |            describe(Fail.suppressed())
        |            0
        |    Console.printLine(s.show())
        |""".stripMargin
    check("lookup_empty", src, "caught plain db\n  end\n0\n3\n")

  test("same-layout instances: the primary's clause sees every later failure in close order, repeats included"):
    val src = prelude +
      """fn work(fail: bool) -> u64 with Console + Fail of DBError + Fail of IOError =
        |    let a = File.File(1)
        |    let b = File.File(2)
        |    let c = Conn.Conn(7)
        |    let d = File.File(3)
        |    if fail: Fail.fail(DBError.DBError("timeout ".concat("q"))) else: 9
        |
        |fn run(fail: bool) -> u64 with Console =
        |    handle work(fail):
        |        Fail.fail(e: DBError) =>
        |            Console.printLine("db caught ".concat(e.message))
        |            describe(Fail.suppressed())
        |            describe(Fail.suppressed())
        |            0
        |        Fail.fail(e: IOError) =>
        |            Console.printLine("io caught ".concat(e.message))
        |            describe(Fail.suppressed())
        |            1
        |
        |fn main() -> () with Console =
        |    Console.printLine(run(true).show())
        |    Console.printLine(run(false).show())
        |""".stripMargin
    val closes = "close 3\ndisconnect 7\nclose 2\nclose 1\n"
    val entries =
      "  Fail of IOError: io close 3\n  Fail of DBError: db disconnect 7\n  Fail of IOError: io close 2\n  end\n"
    val after = "  Fail of DBError: db disconnect 7\n  Fail of IOError: io close 2\n  end\n"
    check(
      "lookup_mixed",
      src,
      closes + "db caught timeout q\n" + entries + entries + "0\n" + closes + "io caught close 3\n" + after + "1\n"
    )

  test("a nested clause sees its own list; the outer list, kept past its clause, is unchanged and owned"):
    val src = prelude +
      """fn work(m: u64, n: u64) -> List of SuppressedFailure with Console + Fail of DBError + Fail of IOError =
        |    let a = File.File(m)
        |    let b = File.File(n)
        |    Fail.fail(DBError.DBError("work ".concat(m.show())))
        |
        |fn inner() -> () with Console =
        |    let l = handle work(10, 11):
        |        Fail.fail(e: DBError) =>
        |            Console.printLine("inner ".concat(e.message))
        |            describe(Fail.suppressed())
        |            List.Nil
        |        Fail.fail(e: IOError) => List.Nil
        |    describe(l)
        |
        |fn outer() -> List of SuppressedFailure with Console =
        |    handle work(2, 3):
        |        Fail.fail(e: DBError) =>
        |            let mine = Fail.suppressed()
        |            Console.printLine("outer ".concat(e.message))
        |            describe(mine)
        |            inner()
        |            describe(Fail.suppressed())
        |            mine
        |        Fail.fail(e: IOError) => List.Nil
        |
        |fn main() -> () with Console =
        |    let kept = outer()
        |    Console.printLine("after")
        |    describe(kept)
        |""".stripMargin
    val outer = "  Fail of IOError: io close 3\n  Fail of IOError: io close 2\n  end\n"
    val inner = "  Fail of IOError: io close 11\n  Fail of IOError: io close 10\n  end\n"
    check(
      "lookup_nested",
      src,
      "close 3\nclose 2\nouter work 2\n" + outer + "close 11\nclose 10\ninner work 10\n" + inner + "  end\n" + outer +
        "after\n" + outer
    )

  test("a clause that reads its list and fails again: the next handler gets the new failure, nothing leaks"):
    val src = prelude +
      """fn work() -> u64 with Console + Fail of DBError + Fail of IOError =
        |    let a = File.File(4)
        |    let b = File.File(5)
        |    Fail.fail(DBError.DBError("first".concat("")))
        |
        |fn again() -> u64 with Console + Fail of String =
        |    handle work():
        |        Fail.fail(e: DBError) =>
        |            let es = Fail.suppressed()
        |            describe(es)
        |            Fail.fail("again ".concat(e.message))
        |        Fail.fail(e: IOError) => 0
        |
        |fn main() -> () with Console =
        |    let n = handle again():
        |        Fail.fail(m) =>
        |            Console.printLine(m)
        |            describe(Fail.suppressed())
        |            7
        |    Console.printLine(n.show())
        |""".stripMargin
    check(
      "lookup_abort",
      src,
      "close 5\nclose 4\n  Fail of IOError: io close 5\n  Fail of IOError: io close 4\n  end\nagain first\n  end\n7\n"
    )

  test("immediate payloads and dynamic string payloads; a mismatched projection is Nothing"):
    val src =
      """use std.io.Console
        |
        |data Code:
        |    Code(n: u64)
        |
        |data Handle:
        |    Handle(n: u64)
        |
        |Handle satisfies Resource of (Fail of Code):
        |    fn release = Fail.fail(Code.Code(self.n))
        |
        |fn asCode(e: SuppressedFailure) -> Maybe of Code = e.payload()
        |fn asText(e: SuppressedFailure) -> Maybe of String = e.payload()
        |
        |fn code(e: SuppressedFailure) -> u64 =
        |    match asCode(e):
        |        Just(c) => c.n
        |        Nothing => 1000
        |
        |fn text(e: SuppressedFailure) -> u64 =
        |    match asText(e):
        |        Just(_) => 100
        |        Nothing => 0
        |
        |rec fn total(es: List of SuppressedFailure) -> u64 with Arithmetic =
        |    match es:
        |        Cons(e, rest) => code(e) + text(e) + total(rest)
        |        Nil => 0
        |
        |fn codes() -> u64 with Fail of Code + Fail of String =
        |    let a = Handle.Handle(1)
        |    let b = Handle.Handle(20)
        |    Fail.fail("dynamic ".concat("text"))
        |
        |fn main() -> () with Console + Arithmetic =
        |    let r = handle codes():
        |        Fail.fail(m: String) =>
        |            Console.printLine(m)
        |            total(Fail.suppressed())
        |        Fail.fail(c: Code) => c.n
        |    Console.printLine(r.show())
        |""".stripMargin
    check("lookup_immediate", src, "dynamic text\n21\n")

  test("a failure a generic function raises keeps its instance: the clone is mandatory, also with --no-specialise"):
    val src = prelude +
      """fn raise(x: T) -> () with Fail of T = Fail.fail(x)
        |
        |data Gen:
        |    Gen(n: u64)
        |
        |Gen satisfies Resource of (Fail of IOError):
        |    fn release = raise(IOError.IOError("generic ".concat(self.n.show())))
        |
        |fn work() -> u64 with Fail of DBError + Fail of IOError =
        |    let g = Gen.Gen(6)
        |    raise(DBError.DBError("primary".concat("")))
        |    0
        |
        |fn main() -> () with Console =
        |    let r = handle work():
        |        Fail.fail(e: DBError) =>
        |            Console.printLine(e.message)
        |            describe(Fail.suppressed())
        |            0
        |        Fail.fail(e: IOError) => 1
        |    Console.printLine(r.show())
        |""".stripMargin
    check("lookup_generic", src, "primary\n  Fail of IOError: io generic 6\n  end\n0\n")

  test("payload() at a resource type outside its receiving clause is E085: no live clause proves the borrow"):
    val resource = prelude +
      """fn asFile(e: SuppressedFailure) -> Maybe of File = e.payload()
        |
        |fn probe() -> u64 with Console + Fail of IOError =
        |    handle Fail.fail(DBError.DBError("x".concat(""))):
        |        Fail.fail(_e) =>
        |            match Fail.suppressed():
        |                Cons(s, _) =>
        |                    match asFile(s):
        |                        Just(_) => 1
        |                        Nothing => 2
        |                Nil => 0
        |
        |fn main() -> () with Console =
        |    let r = handle probe():
        |        Fail.fail(_e) => 3
        |    Console.printLine(r.show())
        |""".stripMargin
    val found = fixed.compileCode(resource).diagnostics.filter(_.isError)
    assert(
      found.exists(d =>
        d.code == fixed.diagnostics.DiagCode.E085 && d.message.contains("`payload()` at `Maybe of File`")
      ),
      found
    )

  test("payload() at a type parameter: each instance is lowered at its own type, in both build modes"):
    val src = prelude +
      """fn proj(e: SuppressedFailure) -> Maybe of T = e.payload()
        |
        |fn firstOr(es: List of SuppressedFailure, fallback: T) -> T =
        |    match es:
        |        Cons(e, _) =>
        |            match proj(e):
        |                Just(x) => x
        |                Nothing => fallback
        |        Nil => fallback
        |
        |fn work() -> u64 with Console + Fail of DBError + Fail of IOError =
        |    let f = File.File(5)
        |    Fail.fail(DBError.DBError("primary".concat("")))
        |
        |fn main() -> () with Console =
        |    let r = handle work():
        |        Fail.fail(e: DBError) =>
        |            let io = firstOr(Fail.suppressed(), IOError.IOError("none".concat("")))
        |            let db = firstOr(Fail.suppressed(), DBError.DBError("none".concat("")))
        |            Console.printLine(io.message.concat(" / ").concat(db.message))
        |            0
        |        Fail.fail(e: IOError) => 1
        |    Console.printLine(r.show())
        |""".stripMargin
    check("lookup_type_param", src, "close 5\nclose 5 / none\n0\n")

  test("a lambda inside the clause reads the clause's list"):
    val src = prelude +
      """fn apply(f: () -> List of SuppressedFailure) -> List of SuppressedFailure = f()
        |
        |fn work() -> u64 with Console + Fail of DBError + Fail of IOError =
        |    let a = File.File(2)
        |    Fail.fail(DBError.DBError("p".concat("")))
        |
        |fn main() -> () with Console =
        |    let r = handle work():
        |        Fail.fail(e: DBError) =>
        |            describe(apply(() -> Fail.suppressed()))
        |            0
        |        Fail.fail(e: IOError) => 1
        |    Console.printLine(r.show())
        |""".stripMargin
    check("lookup_lambda", src, "close 2\n  Fail of IOError: io close 2\n  end\n0\n")
