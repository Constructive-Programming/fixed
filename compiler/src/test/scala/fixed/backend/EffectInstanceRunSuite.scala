package fixed.backend

/** Distinct instances of one abortive effect at run time (`spec/effects.md` Rules E4.2, E6.1.a, E6.1.b): a failure
  * carries its instance's tag, so that a clause that picked an instance catches failures of that instance only, even
  * where two instances' types have one layout, through nested handlers and as a pending or a suppressed failure. Every
  * program runs in each build mode and the plain build, with no leak.
  */
class EffectInstanceRunSuite extends munit.FunSuite, EmitHarness:

  /** `DBError` and `IOError` have one layout: one `String` field each. */
  private val decls =
    """use std.io.Console
      |
      |data DBError:
      |    Timeout(message: String)
      |
      |data IOError:
      |    Closed(message: String)
      |
      |fn choose(db: bool) -> u64 with Fail of DBError + Fail of IOError =
      |    if db: Fail.fail(DBError.Timeout("database".concat(""))) else: Fail.fail(IOError.Closed("io".concat("")))
      |
      |""".stripMargin

  test("a typed clause per instance catches its own instance; the order of the clauses does not matter"):
    val src = decls +
      """fn report(db: bool) -> u64 with Console =
        |    handle choose(db):
        |        Fail.fail(err: DBError) =>
        |            Console.printLine("db")
        |            1
        |        Fail.fail(err: IOError) =>
        |            Console.printLine("io")
        |            2
        |
        |fn reversed(db: bool) -> u64 with Console =
        |    handle choose(db):
        |        Fail.fail(err: IOError) =>
        |            match err:
        |                IOError.Closed(m) => Console.printLine("io ".concat(m))
        |            2
        |        Fail.fail(err: DBError) =>
        |            match err:
        |                DBError.Timeout(m) => Console.printLine("db ".concat(m))
        |            1
        |
        |fn main() -> () with Console =
        |    Console.printLine(report(true).show())
        |    Console.printLine(report(false).show())
        |    Console.printLine(reversed(true).show())
        |    Console.printLine(reversed(false).show())
        |""".stripMargin
    check("instances_typed", src, "db\n1\nio\n2\ndb database\n1\nio io\n2\n")

  test("nested handlers: the inner one handles one instance, the other passes to an outer untyped clause"):
    val src = decls +
      """fn inner(db: bool) -> u64 with Console + Fail of IOError =
        |    handle choose(db):
        |        Fail.fail(err: DBError) =>
        |            Console.printLine("inner db")
        |            1
        |
        |fn outer(db: bool) -> u64 with Console =
        |    handle inner(db):
        |        Fail.fail(err) =>
        |            match err:
        |                IOError.Closed(m) => Console.printLine("outer ".concat(m))
        |            2
        |
        |fn main() -> () with Console =
        |    Console.printLine(outer(true).show())
        |    Console.printLine(outer(false).show())
        |""".stripMargin
    check("instances_nested", src, "inner db\n1\nouter io\n2\n")

  test("a failure of one instance suppresses one of the other: the primary's clause runs, the other is released"):
    val src = decls +
      """data Handle:
        |    Handle(n: u64)
        |
        |Handle satisfies Resource of (Console + Fail of IOError):
        |    fn release =
        |        Console.printLine("release ".concat(self.n.show()))
        |        Fail.fail(IOError.Closed("close ".concat(self.n.show())))
        |
        |fn work(db: bool) -> u64 with Console + Fail of DBError + Fail of IOError =
        |    let h = Handle.Handle(1)
        |    if db: Fail.fail(DBError.Timeout("body".concat(""))) else: 7
        |
        |fn run(db: bool) -> u64 with Console =
        |    handle work(db):
        |        Fail.fail(err: DBError) =>
        |            match err:
        |                DBError.Timeout(m) => Console.printLine("db ".concat(m))
        |            1
        |        Fail.fail(err: IOError) =>
        |            match err:
        |                IOError.Closed(m) => Console.printLine("io ".concat(m))
        |            2
        |
        |fn main() -> () with Console =
        |    Console.printLine(run(true).show())
        |    Console.printLine(run(false).show())
        |""".stripMargin
    check("instances_suppressed", src, "release 1\ndb body\n1\nrelease 1\nio close 1\n2\n")

  test("a generic perform site: its clone at the call's types is mandatory in every mode, so its failure is tagged"):
    val src = decls +
      """fn raise(x: T) -> u64 with Fail of T = Fail.fail(x)
        |
        |fn twice(x: T) -> u64 with Fail of T = raise(x)
        |
        |fn pick(db: bool) -> u64 with Fail of DBError + Fail of IOError =
        |    if db: raise(DBError.Timeout("generic".concat(""))) else: twice(IOError.Closed("generic".concat("")))
        |
        |fn main() -> () with Console =
        |    let r = handle pick(false):
        |        Fail.fail(err: DBError) => 1
        |        Fail.fail(err: IOError) => 2
        |    let s = handle pick(true):
        |        Fail.fail(err: IOError) => 2
        |        Fail.fail(err: DBError) => 1
        |    Console.printLine(r.show())
        |    Console.printLine(s.show())
        |""".stripMargin
    check("instances_generic", src, "2\n1\n")

  test("one instance in the row: an untyped clause catches a tagged failure, generic or not, in every mode"):
    val src =
      """use std.io.Console
        |
        |data Code:
        |    Code(n: u64)
        |
        |fn raise(x: T) -> u64 with Fail of T = Fail.fail(x)
        |
        |fn direct() -> u64 with Fail of Code = Fail.fail(Code.Code(3))
        |
        |fn main() -> () with Console =
        |    let a = handle direct():
        |        Fail.fail(c) => c.n
        |    let b = handle raise(Code.Code(4)):
        |        Fail.fail(c: Code) => c.n
        |    Console.printLine(a.show())
        |    Console.printLine(b.show())
        |""".stripMargin
    check("instances_single", src, "3\n4\n")
