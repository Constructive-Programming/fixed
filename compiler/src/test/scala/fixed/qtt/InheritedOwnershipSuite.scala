package fixed.qtt

import fixed.compileCode
import fixed.diagnostics.DiagCode
import fixed.driver.CompilationUnit

/** Ownership of a data type whose `Resource` or `AffineResource` satisfaction is inherited through a capability that
  * extends it (item 52, Rule 8.4.e): the same moves, duplicate-use rejection, cleanup effects and inferred
  * `Cleanup of T` as a written satisfaction.
  */
class InheritedOwnershipSuite extends munit.FunSuite:

  private val prelude =
    "use std.io.Console\n" +
      "cap Closeable extends Resource of Console\n" +
      "data H:\n    H(n: u64)\n" +
      "H satisfies Closeable:\n    fn release = Console.printLine(\"r\")\n" +
      "cap Token extends AffineResource\n" +
      "data T:\n    T(n: u64)\n" +
      "T satisfies Token\n" +
      "fn discard(consume _x: A) -> () = ()\n"

  private def compile(code: String): CompilationUnit = compileCode(prelude + code)

  private def errors(code: String): List[DiagCode] = compile(code).diagnostics.filter(_.isError).map(_.code)

  test("duplicate use of an inherited mandatory or affine-only resource is E072"):
    assertEquals(errors("fn twice(h: H) -> (H, H) = (h, h)\n"), List(DiagCode.E072))
    assertEquals(errors("fn twice(t: T) -> (T, T) = (t, t)\n"), List(DiagCode.E072))
    assertEquals(errors("fn f(h: H) -> () with Console =\n    h.release()\n    h.release()\n"), List(DiagCode.E072))

  test("automatic cleanup of an inherited mandatory resource performs its row: omitting it is E080"):
    assertEquals(errors("fn drop() -> () =\n    let h = H.H(1)\n    ()\n"), List(DiagCode.E080))
    assertEquals(errors("fn drop() -> () with Console =\n    let h = H.H(1)\n    ()\n"), Nil)
    assertEquals(errors("fn drop() -> () = discard(H.H(1))\n"), List(DiagCode.E080))
    assertEquals(errors("fn drop() -> () with Console = discard(H.H(1))\n"), Nil)

  test("an inherited affine-only resource may be dropped without effects"):
    assertEquals(errors("fn drop() -> () =\n    let t = T.T(1)\n    discard(T.T(2))\n"), Nil)

  test("an inherited release is tracked: generic disposal infers Cleanup of A"):
    val u = compile("fn g(h: H) -> () with Console = discard(h)\n")
    assertEquals(u.diagnostics.filter(_.isError), Nil)
    val discard = OwnershipTable.of(u).summaryOf(u.symbols.scope("discard")).get
    assertEquals(discard.cleanupTypeParamNames(u.symbols), List("A"))
    assert(Ownership.ownershipTracked(u.symbols)(fixed.core.Type.TypeRef(u.symbols.scope("H"), Nil)))
    assert(Ownership.ownershipTracked(u.symbols)(fixed.core.Type.TypeRef(u.symbols.scope("T"), Nil)))

  test("a default body that hands on `self`, or a closure that reads it, takes no resource, also through a bound"):
    val late = "cap Late:\n    fn val -> u64\n    fn late -> (() -> u64) = () -> self.val\n" +
      "    fn me -> Self = self\n    fn same(o: Self) -> bool = (() -> self.val)() == o.val\n" +
      "    fn two(x: B) -> (B, B) = (x, x)\n    fn swap(consume o: Self) -> Self = o\n" +
      "u64 satisfies Late:\n    fn val = self\n"
    val through =
      "fn fine(x: A is Late) -> bool = x.same(x)\nfn go(x: A is Late) -> bool = (x.late)() == 3\nfn hop(x: A is Late) -> bool = go(x)\n" +
        "cap Runs:\n    fn runs(x: A is Late) -> bool = (x.late)() == 3\nu64 satisfies Runs\n"
    def run(own: String, result: String, body: String) = errors(
      late + through + s"H satisfies Late:\n    fn val = self.n\n$own" +
        s"fn run(n: u64) -> $result with Console =\n    let h = H.H(3)\n    $body\n"
    )
    List(
      "bool" -> "(h.late)() == 3",
      "bool" -> "h.me.val == 3",
      "bool" -> "go(h)",
      "bool" -> "hop(h)",
      "bool" -> "n.runs(h)"
    )
      .foreach((result, body) => assertEquals(run("", result, body), List(DiagCode.E072), body))
    List(
      "bool" -> "h.same(h)",
      "bool" -> "fine(h)",
      "(u64, u64)" -> "h.two(n)",
      "H" -> "h.swap(H.H(4))",
      "u64" -> "n.me.me",
      "bool" -> "go(n)"
    )
      .foreach((result, body) => assertEquals(run("", result, body), Nil, body))

    /** With bodies of its own for the two, a resource may go where the bound is. */
    val own = "    fn late = () -> 5\n    fn me = H.H(8)\n"
    List("h.me.val == 3", "hop(h)", "n.runs(h)").foreach(body => assertEquals(run(own, "bool", body), Nil, body))

  test("a generic function takes no resource where a member that it calls may hand on a part of what it borrows"):
    def run(row: String, params: String, result: String, body: String, call: String) = errors(
      "data Box of A:\n    Box(v: A)\ncap Me:\n    fn me -> Self\n    fn again -> Self = self.me\nBox satisfies Me:\n" +
        s"    fn me = self\nH satisfies Me:\n    fn me = H.H(9)\nfn rest($params) -> $result =\n" +
        body.linesIterator.map("    " + _).mkString("", "\n", "\n") + "fn hop(x: " +
        params.stripPrefix("x: ").stripPrefix("consume x: ") + s") -> $result = rest(x)\n" +
        s"fn run() -> () with Console =\n    let a = $call\n    let _ = $row(a)\n    ()\n"
    )
    val (hs, box) = ("[H.H(1), H.H(2)]", "Box.Box(H.H(1))")
    val refused = List(
      ("x: C is Sequencing of H", "C", "x.tail()", hs),
      ("x: C is Sequencing of E", "is Optional of E", "x.head", hs),
      ("x: C is Sequencing of H", "C", "let f = () -> x.tail()\nf()", hs),
      ("x: C is Sequencing of H", "C", "fn g() -> C = x.tail()\ng()", hs),
      ("x: C is Me", "C", "x.me", box),
      ("x: C is Me", "C", "x.again", box)
    )
    for (params, result, body, value) <- refused; f <- List("rest", "hop") do
      assertEquals(run(f, params, result, body, value), List(DiagCode.E072), s"$f: $body")

    /** The type is known but for its argument, which takes no resource then. */
    assertEquals(run("rest", "x: Box of A", "Box of A", "x.me", box), List(DiagCode.E085))
    val taken = List(
      ("x: C is Sequencing of u64", "C", "x.tail()", "[1, 2]"),
      ("x: C is Sized of (H, u64)", "u64", "x.size", hs),
      ("x: C is Me", "C", "x.me", "H.H(1)"),
      ("x: C is Me", "C", "x.again", "H.H(1)")
    )
    for (params, result, body, value) <- taken; f <- List("rest", "hop") do
      assertEquals(run(f, params, result, body, value), Nil, s"$f: $body")

  test("a default body that drops a value of type `Self` takes no resource"):
    def run(body: String, call: String, consume: String = "consume ") = errors(
      "cap Late:\n    Self.fn mk(n: u64) -> Self\n    fn val -> u64\n    Self.fn take(consume o: Self) -> u64 = 3\n" +
        s"    fn eat(${consume}o: Self) -> u64 =\n${body.linesIterator.map("        " + _).mkString("\n")}\n" +
        "H satisfies Late:\n    H as mk\n    fn val = self.n\n" +
        "data P:\n    P(n: u64)\nP satisfies Late:\n    P as mk\n    fn val = self.n\n" +
        s"fn run(h: H, p: P) -> u64 with Console = $call\n"
    )
    val dropped = List(
      "3",
      "let q = Maybe.Just(o)\n3",
      "let q = Optional.some(o)\n3",
      "Self.take(o)",
      "fn f(x: u64) -> u64 =\n    let q = o\n    x\nf(3)"
    )
    dropped.foreach { body =>
      assertEquals(run(body, "h.eat(H.H(2))"), List(DiagCode.E072), body)
      assertEquals(run(body, "p.eat(P.P(2))"), Nil, body)
    }
    val made = "let f = (x: u64) ->\n    let q = Self.mk(x)\n    x\nf(3)"
    assertEquals(run(made, "h.eat(h)", ""), List(DiagCode.E072))
    assertEquals(run("o.val", "h.eat(h)", ""), Nil)
    assertEquals(run("3", "H.take(H.H(2))"), List(DiagCode.E072))
    assertEquals(run("3", "P.take(P.P(2))"), Nil)

  test("a value that only a bound names is an owner, as the data type that stands for it is"):
    val some = "let a = Optional.some(H.H(1))"
    def run(row: String, result: String, body: String) =
      errors(s"cap Pt of A:\n    Self.fn mk(x: A) -> Self\nfn run() -> $result$row =\n    $some\n    $body\n")
    assertEquals(run(" with Console", "()", "()"), Nil)
    assertEquals(run("", "()", "()"), List(DiagCode.E080))
    assertEquals(run(" with Console", "(is Optional of H, is Optional of H)", "(a, a)"), List(DiagCode.E072))
    assertEquals(run(" with Console", "bool", "a.orElse(Optional.none).isDefined").distinct, List(DiagCode.E072))

    /** No data type stands for `Pt`, so nothing releases what a value of it holds. */
    val bare = "    let p = Pt.mk(x)\n    3\n"
    assertEquals(run(" with Console", "()", "let p = Pt.mk(H.H(2))\n    ()"), List(DiagCode.E085))
    assertEquals(run(" with Console", "()", "let p = Pt.mk(2)\n    ()"), Nil)
    def generic(x: String) =
      errors(
        s"cap Pt of A:\n    Self.fn mk(x: A) -> Self\nfn go(x: A) -> u64 =\n${bare}fn run() -> u64 with Console = go($x)\n"
      )
    assertEquals(generic("H.H(2)"), List(DiagCode.E085))
    assertEquals(generic("2"), Nil)
