package fixed.backend

/** Executable resource cleanup (`docs/plans/resource-ownership.md`, item 52): a recording `release` prints one line per
  * attempt, and each program runs in the default build and in `--no-specialise`, where generic code cleans a `T` only
  * through its `Cleanup of T` evidence. The output is the exact event sequence.
  */
class ResourceCleanupRunSuite extends munit.FunSuite, EmitHarness:

  private val handle =
    """use std.io.Console
      |
      |data Handle:
      |    Handle(n: u64)
      |
      |Handle satisfies Resource of Console:
      |    fn release = Console.printLine("release ".concat(self.n.show()))
      |
      |data Duo of (A, B):
      |    Duo(a: A, b: B)
      |
      |fn open(n: u64) -> Handle with Console =
      |    Console.printLine("open ".concat(n.show()))
      |    Handle.Handle(n)
      |
      |fn discard(consume x: T) -> () with Cleanup of T = ()
      |
      |""".stripMargin

  /** Run `src` in both modes and the plain build; expect `expected` on stdout, and no leak. */
  private def events(name: String, src: String, expected: String): Unit =
    val _ = check(name, src, expected)

  test(
    "a consuming generic discard runs the resource's release through its Cleanup evidence; explicit release runs once"
  ):
    val src = handle +
      """fn main() -> () with Console =
        |    discard(Handle.Handle(5))
        |    Handle.Handle(6).release()
        |    Console.printLine("end")
        |""".stripMargin
    events("cleanup_discard", src, "release 5\nrelease 6\nend\n")

  test("direct and mutual cleanup evidence cycles reuse the closure being built"):
    val src =
      """use std.io.Console
        |data G:
        |    G(n: u64)
        |data A:
        |    A(n: u64)
        |data B:
        |    B(n: u64)
        |G satisfies Resource of (Console + Cleanup of G):
        |    fn release = Console.printLine(self.n.show())
        |A satisfies Resource of (Console + Cleanup of B):
        |    fn release = Console.printLine(self.n.show())
        |B satisfies Resource of (Console + Cleanup of A):
        |    fn release = Console.printLine(self.n.show())
        |fn main() -> () with Console =
        |    let _g = G.G(1)
        |    let _a = A.A(2)
        |    let _b = B.B(3)
        |    ()
        |""".stripMargin
    events("cleanup_evidence_cycles", src, "3\n2\n1\n")

  test("structural cleanup of List and nested aggregates, last field and last element first"):
    val src = handle +
      """fn main() -> () with Console =
        |    discard([Handle.Handle(1), Handle.Handle(2), Handle.Handle(3)])
        |    discard(Duo.Duo(Handle.Handle(4), [Handle.Handle(5), Handle.Handle(6)]))
        |    discard(Duo.Duo(7, Duo.Duo(Handle.Handle(8), 9)))
        |    discard(Duo.Duo(3, 4))
        |    Console.printLine("end")
        |""".stripMargin
    events(
      "cleanup_structural",
      src,
      "release 3\nrelease 2\nrelease 1\nrelease 6\nrelease 5\nrelease 4\nrelease 8\nend\n"
    )

  test("transfers and borrows run no cleanup: identity, exchange, forwarding and an ignored borrowed input"):
    val src = handle +
      """fn identity(x: T) -> T = x
        |
        |fn exchange(a: A, b: B) -> (B, A) = (b, a)
        |
        |fn ignore(x: T) -> () = ()
        |
        |fn forward(consume x: T) -> () with Cleanup of T = discard(x)
        |
        |fn main() -> () with Console =
        |    discard(identity(Handle.Handle(1)))
        |    discard(exchange(Handle.Handle(2), 0))
        |    forward(Duo.Duo(0, Handle.Handle(3)))
        |    let h = Handle.Handle(4)
        |    ignore(h)
        |    Console.printLine("after ignore")
        |    discard(h)
        |    Console.printLine("end")
        |""".stripMargin
    events("cleanup_transfer", src, "release 1\nrelease 2\nrelease 3\nafter ignore\nrelease 4\nend\n")

  test("scope exit releases owned locals in reverse acquisition order; dropped values at once"):
    val src = handle +
      """fn scoped() -> () with Console =
        |    let a = open(10)
        |    let b = open(11)
        |    let _ = open(12)
        |    open(13)
        |    Console.printLine("body")
        |
        |fn main() -> () with Console =
        |    scoped()
        |    Console.printLine("end")
        |""".stripMargin
    events(
      "cleanup_scope",
      src,
      "open 10\nopen 11\nopen 12\nrelease 12\nopen 13\nrelease 13\nbody\nrelease 11\nrelease 10\nend\n"
    )

  test("an abort runs the cleanup of the owned values still live, and of an owned parameter"):
    val src = handle +
      """fn work(fail: bool) -> u64 with Console + Fail of String =
        |    let a = open(1)
        |    let b = open(2)
        |    if fail: Fail.fail("boom") else: 7
        |
        |fn take(consume h: T, fail: bool) -> u64 with Cleanup of T + Fail of String =
        |    if fail: Fail.fail("take") else: 3
        |
        |fn main() -> () with Console =
        |    let r = handle work(false):
        |        Fail.fail(e) => 0
        |    Console.printLine(r.show())
        |    let s = handle work(true):
        |        Fail.fail(e) =>
        |            Console.printLine("caught ".concat(e))
        |            0
        |    Console.printLine(s.show())
        |    let t = handle take(Handle.Handle(9), true):
        |        Fail.fail(e) =>
        |            Console.printLine("caught ".concat(e))
        |            0
        |    Console.printLine(t.show())
        |""".stripMargin
    events(
      "cleanup_abort",
      src,
      "open 1\nopen 2\nrelease 2\nrelease 1\n7\nopen 1\nopen 2\nrelease 2\nrelease 1\ncaught boom\n0\n" +
        "release 9\ncaught take\n0\n"
    )

  test("a failing release: every cleanup is attempted once and the first failure wins"):
    val src =
      """use std.io.Console
        |
        |data Handle:
        |    Handle(n: u64)
        |
        |Handle satisfies Resource of (Console + Fail of String):
        |    fn release =
        |        Console.printLine("release ".concat(self.n.show()))
        |        if self.n == 2 || self.n == 3: Fail.fail("close ".concat(self.n.show())) else: ()
        |
        |fn open(n: u64) -> Handle with Console =
        |    Console.printLine("open ".concat(n.show()))
        |    Handle.Handle(n)
        |
        |fn work(fail: bool) -> u64 with Console + Fail of String =
        |    let a = open(1)
        |    let b = open(2)
        |    let c = open(3)
        |    if fail: Fail.fail("boom") else: 7
        |
        |fn main() -> () with Console =
        |    let r = handle work(false):
        |        Fail.fail(e) =>
        |            Console.printLine("caught ".concat(e))
        |            0
        |    Console.printLine(r.show())
        |    let s = handle work(true):
        |        Fail.fail(e) =>
        |            Console.printLine("caught ".concat(e))
        |            0
        |    Console.printLine(s.show())
        |""".stripMargin
    val once = "open 1\nopen 2\nopen 3\nrelease 3\nrelease 2\nrelease 1\n"

    /** The later failure's payload is kept on the first and released with it (`SuppressedFailureRunSuite`). */
    check("cleanup_failing", src, once + "caught close 3\n0\n" + once + "caught boom\n0\n")

  test("inferred Cleanup rows and handler evidence: release runs under the handler of the scope that cleans"):
    val src =
      """use std.io.Console
        |
        |linear effect Tag:
        |    fn tag(id: u64) -> u64
        |
        |data Handle:
        |    Handle(n: u64)
        |
        |Handle satisfies Resource of (Console + Tag):
        |    fn release = Console.printLine("release ".concat(Tag.tag(self.n).show()))
        |
        |fn discard(consume x: T) -> () with Cleanup of T = ()
        |
        |fn dispose(consume x: T) -> () = ()
        |
        |fn wrap(consume x: T) -> () = dispose(x)
        |
        |fn run() -> () with Console + Tag =
        |    let a = Handle.Handle(1)
        |    let b = Handle.Handle(2)
        |    discard(Handle.Handle(3))
        |    dispose(Handle.Handle(4))
        |    wrap([Handle.Handle(5), Handle.Handle(6)])
        |    Handle.Handle(7).release()
        |
        |fn main() -> () with Console =
        |    let k = 100
        |    handle run():
        |        Tag.tag(i) => resume(i.wrappingAdd(k))
        |    let m = 200
        |    handle run():
        |        Tag.tag(i) => resume(i.wrappingAdd(m))
        |    Console.printLine("end")
        |""".stripMargin
    def once(base: Int) = List(3, 4, 6, 5, 7, 2, 1).map(n => s"release ${base + n}\n").mkString
    events("cleanup_inferred", src, once(100) + once(200) + "end\n")

  /** An explicit `release` on a type parameter goes through its `Resource of E` table: the entry takes the handler
    * evidence of `E`'s linear operations, so the call passes the caller's, in every build mode (without specialisation
    * the generic version and the table entry are the only code). Each handler installation passes its own evidence;
    * a generic data type's entry takes the same evidence as a plain one's.
    */
  test("release inherited by a capability table takes the handler evidence of its Resource ancestor"):
    val src =
      """use std.io.Console
        |linear effect Tag:
        |    fn tag(id: u64) -> u64
        |singular cap Closeable extends Resource of (Console + Tag):
        |    fn stamp -> u64
        |data H:
        |    H(n: u64)
        |H satisfies Resource of (Console + Tag):
        |    fn release = Console.printLine(Tag.tag(self.n).show())
        |H satisfies Closeable:
        |    fn stamp = self.n
        |fn close(x: T is Closeable) -> () with Console + Tag = x.release()
        |fn main() -> () with Console =
        |    handle close(H.H(42)):
        |        Tag.tag(i) => resume(i.wrappingAdd(100))
        |""".stripMargin
    events("cleanup_inherited_release", src, "142\n")

  test("explicit release through a Resource table passes the caller's linear handler evidence"):
    val src =
      """use std.io.Console
        |
        |linear effect Tag:
        |    fn tag(id: u64) -> u64
        |
        |data Handle:
        |    Handle(n: u64)
        |
        |Handle satisfies Resource of (Console + Tag):
        |    fn release = Console.printLine("release ".concat(Tag.tag(self.n).show()))
        |
        |data Tagged of A:
        |    Tagged(n: u64)
        |
        |Tagged satisfies Resource of (Console + Tag):
        |    fn release = Console.printLine("tagged ".concat(Tag.tag(self.n).show()))
        |
        |fn flag(n: u64) -> Tagged of bool = Tagged.Tagged(n)
        |
        |fn text(n: u64) -> Tagged of String = Tagged.Tagged(n)
        |
        |fn close(consume x: T is Resource of (Console + Tag)) -> () with Console + Tag = x.release()
        |
        |fn closeVia(consume x: T is Resource of (Console + Tag)) -> () with Console + Tag =
        |    Console.printLine("via")
        |    close(x)
        |
        |fn run(n: u64) -> () with Console + Tag =
        |    close(Handle.Handle(n))
        |    closeVia(Handle.Handle(n.wrappingAdd(1)))
        |    close(flag(n.wrappingAdd(2)))
        |    closeVia(text(n.wrappingAdd(3)))
        |
        |fn main() -> () with Console =
        |    let k = 100
        |    handle run(1):
        |        Tag.tag(i) => resume(i.wrappingAdd(k))
        |    let m = 200
        |    handle run(10):
        |        Tag.tag(i) => resume(i.wrappingAdd(m))
        |    handle close(Handle.Handle(7)):
        |        Tag.tag(i) => resume(i)
        |    Console.printLine("end")
        |""".stripMargin
    def run(n: Int) = List(s"release $n", "via", s"release ${n + 1}", s"tagged ${n + 2}", "via", s"tagged ${n + 3}")
    events("release_table_evidence", src, (run(101) ++ run(210) ++ List("release 7", "end")).map(_ + "\n").mkString)

  /** An explicit `release` on `T is Resource of E` with an open `E`: a row variable takes no evidence, so the
    * analysis infers `Cleanup of T` and the release runs that closure, built by the caller with its own handlers. The
    * baseline version and every clone take the same evidence: empty, `Console`, linear and abortive rows, a forwarder,
    * two type parameters, a row with a fixed effect and a variable, and two handler installations.
    */
  test("explicit release on an open Resource row runs the caller's Cleanup evidence in every mode"):
    val src =
      """use std.io.Console
        |
        |linear effect Tag:
        |    fn tag(id: u64) -> u64
        |
        |data Quiet:
        |    Quiet(n: u64)
        |
        |Quiet satisfies Resource of ():
        |    fn release = ()
        |
        |data Loud:
        |    Loud(n: u64)
        |
        |Loud satisfies Resource of Console:
        |    fn release = Console.printLine("loud ".concat(self.n.show()))
        |
        |data Tagged:
        |    Tagged(n: u64)
        |
        |Tagged satisfies Resource of (Console + Tag):
        |    fn release = Console.printLine("tagged ".concat(Tag.tag(self.n).show()))
        |
        |data Failing:
        |    Failing(n: u64)
        |
        |Failing satisfies Resource of (Console + Fail of String):
        |    fn release =
        |        Console.printLine("failing ".concat(self.n.show()))
        |        if self.n == 1: Fail.fail("close ".concat(self.n.show())) else: ()
        |
        |fn close(consume x: T is Resource of E) -> () with E = x.release()
        |
        |fn closeVia(consume x: T is Resource of E) -> () with E = close(x)
        |
        |fn twice(consume a: T is Resource of E, consume b: U is Resource of F) -> () with E + F =
        |    b.release()
        |    a.release()
        |
        |fn mixed(consume x: T is Resource of (Console + E)) -> () with Console + E =
        |    Console.printLine("mixed")
        |    x.release()
        |
        |fn forwardMixed(consume x: T is Resource of (E + Console)) -> () with E + Console = mixed(x)
        |
        |fn run(n: u64) -> () with Console + Tag =
        |    close(Tagged.Tagged(n))
        |    closeVia(Tagged.Tagged(n.wrappingAdd(1)))
        |    twice(Tagged.Tagged(n.wrappingAdd(2)), Loud.Loud(n))
        |    mixed(Tagged.Tagged(n.wrappingAdd(3)))
        |
        |fn main() -> () with Console =
        |    close(Quiet.Quiet(1))
        |    closeVia(Quiet.Quiet(2))
        |    close(Loud.Loud(3))
        |    closeVia(Loud.Loud(4))
        |    mixed(Loud.Loud(5))
        |    forwardMixed(Loud.Loud(6))
        |    handle forwardMixed(Failing.Failing(1)):
        |        Fail.fail(e) => Console.printLine("mixed caught ".concat(e))
        |    let k = 100
        |    handle run(1):
        |        Tag.tag(i) => resume(i.wrappingAdd(k))
        |    let m = 200
        |    handle run(10):
        |        Tag.tag(i) => resume(i.wrappingAdd(m))
        |    handle close(Failing.Failing(1)):
        |        Fail.fail(e) => Console.printLine("caught ".concat(e))
        |    handle closeVia(Failing.Failing(2)):
        |        Fail.fail(e) => Console.printLine("caught ".concat(e))
        |    Console.printLine("end")
        |""".stripMargin
    def run(n: Int) =
      List(s"tagged ${n}", s"tagged ${n + 1}", s"loud ${n - 100}", s"tagged ${n + 2}", "mixed", s"tagged ${n + 3}")
    val expected =
      List("loud 3", "loud 4", "mixed", "loud 5", "mixed", "loud 6", "mixed", "failing 1", "mixed caught close 1") ++
        run(101) ++ run(210).updated(2, "loud 10") ++
        List("failing 1", "caught close 1", "failing 2", "end")
    events("release_open_row", src, expected.map(_ + "\n").mkString)

  test("plain data keeps its code: no cleanup closure, no protected region, no abort test"):
    val src =
      """use std.io.Console
        |
        |fn keep(x: T) -> T = x
        |
        |fn main() -> () with Console =
        |    let n = keep(4)
        |    Console.printLine(n.show())
        |""".stripMargin
    modes.foreach { mode =>
      val code = ir("cleanup_plain", src, mode)
      assert(!code.contains("protect."), s"$mode: $code")
      assert(!code.contains(Cleanups.suspend), s"$mode: $code")
    }
    check("cleanup_plain", src, "4\n")

  /** A baseline version takes one `Cleanup` evidence per type parameter, even where a call has `A = B`: the call
    * passes the same closure twice, rather than one argument for two slots. The clone at `(Handle, Handle)` has one.
    */
  test("a call of a generic version at A = B passes the evidence of each of its own Cleanup slots"):
    val src = handle +
      """fn both(consume a: A, consume b: B) -> () = ()
        |
        |fn main() -> () with Console =
        |    both(Handle.Handle(1), Handle.Handle(2))
        |    both(Handle.Handle(3), 4)
        |    both(true, false)
        |    Console.printLine("end")
        |""".stripMargin
    val _ = check("cleanup_same_args", src, "release 2\nrelease 1\nrelease 3\nend\n", in = modes :+ Mode(budget = 0))

  test("a release row naming `Cleanup of T` cleans `T` at the actual type: plain, nested resources, recursive data"):
    val src =
      """use std.io.Console
        |
        |pub data H of T:
        |    H(n: u64, x: T)
        |
        |pub H satisfies Resource of (Console + Cleanup of T):
        |    fn release =
        |        Console.printLine(self.n.show())
        |        let _ = self.x
        |        ()
        |
        |data R:
        |    R(label: String)
        |
        |R satisfies Resource of Console:
        |    fn release = Console.printLine("r ".concat(self.label))
        |
        |data Node:
        |    Leaf
        |    More(h: H of Node)
        |
        |fn main() -> () with Console =
        |    let _s = H.H(0, "plain")
        |    let _a = H.H(1, R.R("a"))
        |    let _n = Node.More(H.H(2, Node.More(H.H(3, Node.Leaf))))
        |    H.H(4, H.H(5, R.R("b"))).release()
        |    H.H(6, "done").release()
        |""".stripMargin
    val _ = check("cleanup_of_param_row", src, "4\n5\nr b\n6\n2\n3\n1\nr a\n0\n", in = modes :+ Mode(budget = 0))
