package fixed.backend

/** Suppressed payloads that must be released (`spec/effects.md` Rule E3.3.a, `spec/quantities.md` Rule Q7.6.b): a
  * failure that escapes a cleanup while another is pending is suppressed on it, and the clause that receives the
  * pending one owns the suppressed payloads too, whether or not it reads them. It releases each once where it ends,
  * normally or by an abort, the last suppressed first, before its own parameter; a failure of one of those releases
  * goes on with the clause's outcome, its payload owned in turn by the clause that receives it. `payload()` only
  * borrows. Each payload holds a `String`, so a leak shows in the counters; every program runs in each build mode
  * and the plain build.
  */
class SuppressedPayloadRunSuite extends munit.FunSuite, EmitHarness:

  /** `R`'s release fails with an `H` of its label; `H`'s release prints it. */
  private val prelude =
    """use std.io.Console
      |
      |data H:
      |    H(n: u64, label: String)
      |
      |H satisfies Resource of Console:
      |    fn release = Console.printLine("release ".concat(self.label))
      |
      |data R:
      |    R(n: u64)
      |
      |R satisfies Resource of (Console + Fail of H):
      |    fn release =
      |        Console.printLine("close ".concat(self.n.show()))
      |        Fail.fail(H.H(self.n, "s".concat(self.n.show())))
      |
      |fn work() -> () with Console + Fail of H =
      |    let a = R.R(2)
      |    let b = R.R(3)
      |    Fail.fail(H.H(1, "p1"))
      |
      |""".stripMargin

  test("a clause that never reads the suppressed list releases those payloads at its end, the last first"):
    val src = prelude +
      """fn main() -> () with Console =
        |    handle work():
        |        Fail.fail(err) => Console.printLine("caught ".concat(err.label))
        |    handle work():
        |        Fail.fail(_) => Console.printLine("dropped")
        |""".stripMargin
    check(
      "suppressed_unread",
      src,
      "close 3\nclose 2\ncaught p1\nrelease s2\nrelease s3\nrelease p1\n" +
        "close 3\nclose 2\nrelease p1\ndropped\nrelease s2\nrelease s3\n"
    )

  test("payload() borrows: repeated, through aliases and a match, reads see the payloads the clause then releases"):
    val src = prelude +
      """fn main() -> () with Console =
        |    handle work():
        |        Fail.fail(err) =>
        |            let l = Fail.suppressed()
        |            let again = l
        |            match again:
        |                Cons(first, rest) =>
        |                    match (first.payload() is Maybe of H):
        |                        Just(h) => Console.printLine("first ".concat(h.label))
        |                        Nothing => Console.printLine("none")
        |                    let m = (first.payload() is Maybe of H)
        |                    let k = m
        |                    match k:
        |                        Just(h) => Console.printLine("again ".concat(h.n.show()))
        |                        Nothing => ()
        |                    match rest:
        |                        Cons(second, _) =>
        |                            match (second.payload() is Maybe of String):
        |                                Just(s) => Console.printLine(s)
        |                                Nothing => Console.printLine("not a String")
        |                        Nil => ()
        |                Nil => ()
        |""".stripMargin
    check(
      "suppressed_borrowed",
      src,
      "close 3\nclose 2\nfirst s3\nagain 3\nnot a String\nrelease s2\nrelease s3\nrelease p1\n"
    )

  test(
    "nested clauses own their own; an abort out of a clause releases them, and a failure of a cleanup there joins it"
  ):
    val src = prelude +
      """data G:
        |    G(n: u64)
        |
        |G satisfies Resource of (Console + Fail of H):
        |    fn release =
        |        Console.printLine("drop ".concat(self.n.show()))
        |        Fail.fail(H.H(self.n, "g".concat(self.n.show())))
        |
        |fn one(k: u64) -> () with Console + Fail of H =
        |    let r = R.R(k)
        |    Fail.fail(H.H(k, "q".concat(k.show())))
        |
        |fn inner() -> () with Console + Fail of H =
        |    handle one(1):
        |        Fail.fail(err) =>
        |            Console.printLine("inner ".concat(err.label))
        |            let g = G.G(7)
        |            handle one(5):
        |                Fail.fail(e2) => Console.printLine("nested ".concat(e2.label))
        |            Fail.fail(H.H(9, "early"))
        |
        |fn main() -> () with Console =
        |    handle inner():
        |        Fail.fail(err) =>
        |            Console.printLine("outer ".concat(err.label))
        |            match Fail.suppressed():
        |                Cons(first, _) =>
        |                    match (first.payload() is Maybe of H):
        |                        Just(h) => Console.printLine("outer first ".concat(h.label))
        |                        Nothing => ()
        |                Nil => ()
        |""".stripMargin
    check(
      "suppressed_nested",
      src,
      "close 1\ninner q1\nclose 5\nnested q5\nrelease s5\nrelease q5\ndrop 7\nrelease s1\nrelease q1\n" +
        "outer early\nouter first g7\nrelease g7\nrelease early\n"
    )

  test(
    "a release of a suppressed payload that fails: the failure leaves the clause, with the next one on it; the result is cleaned"
  ):
    val src =
      """use std.io.Console
        |
        |data H3:
        |    H3(label: String)
        |
        |H3 satisfies Resource of Console:
        |    fn release = Console.printLine("release ".concat(self.label))
        |
        |data H2:
        |    H2(label: String, next: String)
        |
        |H2 satisfies Resource of (Console + Fail of H3):
        |    fn release =
        |        Console.printLine("release ".concat(self.label))
        |        Fail.fail(H3.H3(self.next))
        |
        |data K:
        |    K(label: String)
        |
        |K satisfies Resource of Console:
        |    fn release = Console.printLine("release ".concat(self.label))
        |
        |data R:
        |    R(n: u64)
        |
        |R satisfies Resource of (Console + Fail of H2):
        |    fn release = Fail.fail(H2.H2("s".concat(self.n.show()), "t".concat(self.n.show())))
        |
        |fn work() -> K with Console + Fail of H2 =
        |    let r = R.R(2)
        |    Fail.fail(H2.H2("p", "tp"))
        |
        |fn inner() -> K with Console + Fail of H3 =
        |    handle work():
        |        Fail.fail(err) => K.K("result")
        |
        |fn main() -> () with Console =
        |    handle inner():
        |        Fail.fail(err) =>
        |            Console.printLine("outer ".concat(err.label))
        |            match Fail.suppressed():
        |                Cons(first, _) =>
        |                    match (first.payload() is Maybe of H3):
        |                        Just(h) => Console.printLine("then ".concat(h.label))
        |                        Nothing => ()
        |                Nil => ()
        |        return(k) => k.release()
        |""".stripMargin
    check(
      "suppressed_chain",
      src,
      "release s2\nrelease p\nrelease result\nouter t2\nthen tp\nrelease tp\nrelease t2\n"
    )

  test("ordinary suppressed payloads are unchanged: shared, read as before, freed with the record"):
    val src =
      """use std.io.Console
        |
        |data R:
        |    R(n: u64)
        |
        |R satisfies Resource of (Fail of String):
        |    fn release = Fail.fail("s".concat(self.n.show()))
        |
        |fn work() -> () with Fail of String =
        |    let r = R.R(2)
        |    Fail.fail("p")
        |
        |fn main() -> () with Console =
        |    handle work():
        |        Fail.fail(err) =>
        |            match Fail.suppressed():
        |                Cons(first, _) =>
        |                    match (first.payload() is Maybe of String):
        |                        Just(s) => Console.printLine(err.concat(" ").concat(s))
        |                        Nothing => ()
        |                Nil => ()
        |""".stripMargin
    check("suppressed_plain", src, "p s2\n")

  test(
    "a payload suppressed under a partial handler leaves with the uncaught failure, through helpers, and is released once"
  ):
    val src =
      """use std.io.Console
        |
        |data H:
        |    H(n: u64, label: String)
        |
        |H satisfies Resource of Console:
        |    fn release = Console.printLine("release ".concat(self.label))
        |
        |data R:
        |    R(n: u64)
        |
        |R satisfies Resource of (Console + Fail of H):
        |    fn release =
        |        Console.printLine("close ".concat(self.n.show()))
        |        Fail.fail(H.H(self.n, "s".concat(self.n.show())))
        |
        |fn work() -> () with Console + Fail of H + Fail of String =
        |    let r = R.R(2)
        |    Fail.fail("primary")
        |
        |fn inner() -> () with Console + Fail of String =
        |    handle work():
        |        Fail.fail(h: H) => Console.printLine("inner")
        |
        |rec fn fwd(n: u64) -> () with Console + Fail of String + Diverge =
        |    if n == 0:
        |        inner()
        |    else:
        |        back(n - 1)
        |
        |rec fn back(n: u64) -> () with Console + Fail of String + Diverge = fwd(n)
        |
        |fn main() -> () with Console + Diverge =
        |    handle inner():
        |        Fail.fail(s) => Console.printLine(s)
        |    handle fwd(3):
        |        Fail.fail(s) =>
        |            match Fail.suppressed():
        |                Cons(e, _) =>
        |                    match (e.payload() is Maybe of H):
        |                        Just(h) => Console.printLine("saw ".concat(h.label))
        |                        Nothing => ()
        |                Nil => ()
        |""".stripMargin
    check("suppressed_hidden", src, "close 2\nprimary\nrelease s2\nclose 2\nsaw s2\nrelease s2\n")

  test(
    "generic payloads: summaries at each call's types, generic partial handlers, receivers and closures, plain controls"
  ):
    val src =
      """use std.io.Console
        |
        |data H:
        |    H(n: u64, label: String)
        |
        |H satisfies Resource of Console:
        |    fn release = Console.printLine("release ".concat(self.label))
        |
        |data Holder of T:
        |    Holder(x: T)
        |
        |data RG of T:
        |    RG(n: u64, x: T)
        |
        |RG satisfies Resource of (Console + Fail of Holder of T):
        |    fn release =
        |        Console.printLine("close ".concat(self.n.show()))
        |        Fail.fail(Holder.Holder(self.x))
        |
        |fn workG(consume x: T) -> () with Console + Fail of Holder of T + Fail of String =
        |    let r = RG.RG(2, x)
        |    Fail.fail("primary")
        |
        |fn innerG(consume x: T) -> () with Console + Fail of String =
        |    handle workG(x):
        |        Fail.fail(h: Holder of T) => Console.printLine("inner")
        |
        |fn wrapG(consume x: T) -> () with Console + Fail of String = innerG(x)
        |
        |fn recvG(consume x: T) -> () with Console =
        |    handle workG(x):
        |        Fail.fail(s: String) => Console.printLine("recv ".concat(s))
        |        Fail.fail(h: Holder of T) => Console.printLine("holder")
        |
        |fn apply(f: () -> () with E) -> () with E = f()
        |
        |fn main() -> () with Console =
        |    handle wrapG(H.H(7, "a")):
        |        Fail.fail(s) => Console.printLine(s)
        |    handle wrapG(5):
        |        Fail.fail(s) => Console.printLine(s)
        |    recvG(H.H(8, "b"))
        |    recvG("plain")
        |    let f = () -> innerG(H.H(9, "c"))
        |    handle apply(f):
        |        Fail.fail(s) => Console.printLine(s)
        |""".stripMargin
    check(
      "suppressed_generic",
      src,
      "close 2\nprimary\nrelease a\nclose 2\nprimary\nclose 2\nrecv primary\nrelease b\nclose 2\nrecv primary\n" +
        "close 2\nprimary\nrelease c\n"
    )
