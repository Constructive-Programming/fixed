package fixed.typer

import fixed.diagnostics.{DiagCode, Diagnostic}
import fixed.source.SourceFile

/** Typing of the resource-ownership surface (`docs/plans/resource-ownership.md`): `Resource of E` rows, `Cleanup of T`
  * rows and the coherence of singular capabilities. Ownership itself is checked after typing (`fixed.qtt`).
  */
class ResourceTypingSuite extends munit.FunSuite, TyperTestSupport:

  private def diags(code: String): List[Diagnostic] =
    val tree = parsed(SourceFile.fromString("<unit>", code))
    val (table, namerDiags) = Namer.index(tree)
    TyperPhase.typeBodies(tree, table).report(namerDiags).diags

  private def errors(code: String): List[DiagCode] = diags(code).filter(_.isError).map(_.code)

  private val log = "effect Log:\n    fn log(s: String) -> ()\neffect Audit:\n    fn audit() -> ()\n"
  private val handle = log + "data Handle:\n    Handle(n: u64)\nHandle satisfies Resource of Log:\n" +
    "    fn release = Log.log(self.n.show())\n"
  private val discard = "fn discard(consume x: T) -> () with Cleanup of T = ()\n"

  test("visibility resolves a public satisfaction in the data type's own parameter scope"):
    val src =
      """pub data Box of T:
        |    Box(value: T)
        |pub Box satisfies Resource of Cleanup of T:
        |    fn release =
        |        let _ = self.value
        |        ()
        |""".stripMargin
    assertEquals(errors(src), Nil)
    val hidden = "effect Hidden:\n    fn log() -> ()\n" + src.replace("of Cleanup of T", "of (Cleanup of T + Hidden)")
    assert(errors(hidden).contains(DiagCode.E063))

  test("a mixed bound infers the empty, singleton or multi-effect remainder before checking the call row"):
    val decl = log + "effect Trace:\n    fn trace() -> ()\n" +
      "fn close(consume x: T is Resource of (E + Log)) -> () with E + Log = x.release()\n"
    def run(provided: String, allowed: String) =
      errors(decl + s"data H:\n    H\nH satisfies Resource of $provided:\n    fn release = ()\n" +
        s"fn run() -> () with $allowed = close(H.H)\n")
    assertEquals(run("Log", "Log"), Nil)
    assertEquals(run("(Audit + Log)", "Log + Audit"), Nil)
    assertEquals(run("(Trace + Log + Audit)", "Log + Audit + Trace"), Nil)
    assertEquals(run("(Trace + Log + Audit)", "Log + Audit"), List(DiagCode.E080))
    assertEquals(run("Audit", "Audit + Log"), List(DiagCode.T010))
    assertEquals(run("()", "Log"), List(DiagCode.T010))

  test("a mixed bound matches the whole effect instance and leaves other instances in the remainder"):
    val decl =
      "fn close(consume x: T is Resource of (Fail of String + E)) -> () with Fail of String + E = x.release()\n"
    def run(provided: String, allowed: String) =
      errors(decl + s"data H:\n    H\nH satisfies Resource of $provided:\n    fn release = ()\n" +
        s"fn run() -> () with $allowed = close(H.H)\n")
    assertEquals(run("Fail of String", "Fail of String"), Nil)
    assertEquals(run("Fail of u64", "Fail of String + Fail of u64"), List(DiagCode.T010))
    assertEquals(run("(Fail of u64 + Fail of String)", "Fail of String"), List(DiagCode.E080))

  test("a release body is checked against the satisfaction's row"):
    assertEquals(errors(handle + "fn main() -> () = ()\n"), Nil)
    val wrong = log + "data H:\n    H(n: u64)\nH satisfies Resource of Audit:\n    fn release = Log.log(\"x\")\n"
    assertEquals(errors(wrong), List(DiagCode.E080))

  test("an explicit release performs the concrete row"):
    assertEquals(errors(handle + "fn f() -> () with Log = Handle.Handle(1).release()\n"), Nil)
    assertEquals(errors(handle + "fn f() -> () = Handle.Handle(1).release()\n"), List(DiagCode.E080))

  test("a row of several effects is one `of` argument"):
    val two = log + "data H:\n    H(n: u64)\nH satisfies Resource of (Log + Audit):\n" +
      "    fn release =\n        Log.log(\"x\")\n        Audit.audit()\n"
    assertEquals(errors(two + "fn f() -> () with Log + Audit = H.H(1).release()\n"), Nil)
    assertEquals(errors(two + "fn f() -> () with Log = H.H(1).release()\n"), List(DiagCode.E080))

  test("`Cleanup of X` expands to the cleanup effects of a concrete X, structurally"):
    val box = "data Box of A:\n    Box(v: A)\n"
    assertEquals(errors(handle + discard + "fn f() -> () with Log = discard(Handle.Handle(1))\n"), Nil)
    assertEquals(errors(handle + discard + "fn f() -> () = discard(Handle.Handle(1))\n"), List(DiagCode.E080))
    assertEquals(
      errors(handle + box + discard + "fn f() -> () = discard(Box.Box(Handle.Handle(1)))\n"),
      List(DiagCode.E080)
    )
    assertEquals(errors(handle + box + discard + "fn f() -> () with Log = discard(Box.Box(Handle.Handle(1)))\n"), Nil)
    assertEquals(errors(discard + "fn f() -> () = discard(5)\n"), Nil)

  test("a declared `Cleanup of T` is not an unused effect"):
    assertEquals(diags(discard).map(_.code).filter(_ == DiagCode.W081), Nil)

  test("`Cleanup of T` for a type parameter is forwarded when written, inferred when not"):
    assertEquals(errors(discard + "fn g(consume x: A) -> () with Cleanup of A = discard(x)\n"), Nil)
    assertEquals(errors(discard + "fn g(consume x: A) -> () = discard(x)\n"), Nil)

  test("an affine bound does not weaken cleanup: a mandatory resource keeps its row"):
    val sink = "fn sink(consume x: T is AffineResource) -> () with Cleanup of T = ()\n"
    assertEquals(errors(handle + sink + "fn f() -> () with Log = sink(Handle.Handle(1))\n"), Nil)
    assertEquals(errors(handle + sink + "fn f() -> () = sink(Handle.Handle(1))\n"), List(DiagCode.E080))
    val affine = "data Token:\n    Token\nToken satisfies AffineResource\n"
    assertEquals(errors(affine + sink + "fn f() -> () = sink(Token.Token)\n"), Nil)

  test("a singular capability has one satisfaction per type, whatever its arguments"):
    val again = handle + "Handle satisfies Resource of Audit:\n    fn release = Audit.audit()\n"
    assertEquals(errors(again), List(DiagCode.E066))

  test("only the declaration of a type may satisfy a singular capability"):
    assertEquals(errors("String satisfies AffineResource\n"), List(DiagCode.E066))
    assertEquals(errors("singular cap Mine\nString satisfies Mine\n"), List(DiagCode.E066))

  test("ordinary capabilities keep several satisfactions"):
    val code = "cap Tag of X\ndata D:\n    D\nD satisfies Tag of u64\nD satisfies Tag of String\n"
    assertEquals(errors(code), Nil)

  private def sat(row: String, body: String = "()") =
    log + s"data H:\n    H(n: u64)\nH satisfies Resource of $row:\n    fn release = $body\n"

  test("Rule E8.4.a: a satisfaction's row argument must be an effect row"):
    assertEquals(errors(sat("u64")), List(DiagCode.T010))
    assertEquals(errors(sat("String")), List(DiagCode.T010))
    assertEquals(errors("data D:\n    D\n" + sat("D")), List(DiagCode.T010))
    assertEquals(errors(sat("(Log + String)", "Log.log(\"x\")")), List(DiagCode.T010))
    assertEquals(errors("data D:\n    D\n" + sat("(Log + D)", "Log.log(\"x\")")), List(DiagCode.T010))
    assertEquals(errors(sat("Lgo")), List(DiagCode.T001))
    assertEquals(errors(sat("(Log + Lgo)", "Log.log(\"x\")")), List(DiagCode.T001))

    /** controls */
    assertEquals(errors(sat("Log", "Log.log(\"x\")")), Nil)
    assertEquals(errors(sat("(Log + Audit)", "do:\n        Log.log(\"x\")\n        Audit.audit()")), Nil)

  test("Rule E8.4.a: an empty row and parameterized effects are rows"):
    val empty = sat("()")
    assertEquals(errors(empty + discard + "fn f() -> () = discard(H.H(1))\n"), Nil)
    assertEquals(errors(empty + "fn f() -> () = H.H(1).release()\n"), Nil)
    val state = "effect State of S:\n    fn get -> S\n"
    val one = state + sat("(State of u64)", "do:\n        let _s = State.get()\n        ()")
    assertEquals(errors(one + "fn f() -> () with State of u64 = H.H(1).release()\n"), Nil)
    assertEquals(errors(one + "fn f() -> () = H.H(1).release()\n"), List(DiagCode.E080))
    val mixed = state + sat("(Log + State of u64)", "do:\n        let _s = State.get()\n        Log.log(\"x\")")
    assertEquals(errors(mixed + discard + "fn f() -> () with Log + State of u64 = discard(H.H(1))\n"), Nil)
    assertEquals(errors(mixed + discard + "fn f() -> () with Log = discard(H.H(1))\n"), List(DiagCode.E080))

  test("Rule E8.4.a: an effect alias as the row argument is its effects"):
    val alias = "type IOs = Log + Audit\n"
    val h = alias + sat("IOs", "do:\n        Log.log(\"x\")\n        Audit.audit()")
    assertEquals(errors(h + "fn f() -> () with Log + Audit = H.H(1).release()\n"), Nil)
    assertEquals(errors(h + "fn f() -> () with Log = H.H(1).release()\n"), List(DiagCode.E080))
    assertEquals(errors("type N = u64\n" + sat("N")), List(DiagCode.T010))

  test("Rule E8.4.a: a bound's row argument must be an effect row"):
    assertEquals(errors("fn f(x: T is Resource of u64) -> () = ()\n"), List(DiagCode.T010))
    assertEquals(errors(log + "data D:\n    D\nfn f(x: T is Resource of (Log + D)) -> () = ()\n"), List(DiagCode.T010))

    /** controls */
    assertEquals(errors(log + "fn f(x: T is Resource of Log) -> () = ()\n"), Nil)
    assertEquals(errors("fn f(x: T is Resource of E) -> () = ()\n"), Nil)
    assertEquals(errors("fn f(x: T is Resource of ()) -> () = ()\n"), Nil)

  test("Rule E8.4.a: an explicit release on a bound's open row performs the function's own row variable"):
    val open = "fn close(consume x: T is Resource of E) -> () with E = x.release()\n"
    assertEquals(errors(handle + open + "fn f() -> () with Log = close(Handle.Handle(1))\n"), Nil)
    val mixed = "fn note(consume x: T is Resource of (Log + E)) -> () with Log + E = x.release()\n"
    assertEquals(errors(log + mixed), Nil)
    assertEquals(errors(log + "fn g(consume x: T is Resource of E) -> () = x.release()\n"), List(DiagCode.E080))

  test("Rule E8.4.a: a data type's parameter may be its release row"):
    val g = log + "data G of E:\n    G(n: u64)\nG satisfies Resource of E:\n    fn release = ()\n"
    assertEquals(errors(g), Nil)

  test("Rule E8.4.b: nested repeated data keeps the inner resource's cleanup"):
    val box = "data Box of A:\n    Box(v: A)\n"
    val nested = handle + box + discard
    assertEquals(errors(nested + "fn f() -> () = discard(Box.Box(Box.Box(Handle.Handle(1))))\n"), List(DiagCode.E080))
    assertEquals(errors(nested + "fn f() -> () with Log = discard(Box.Box(Box.Box(Handle.Handle(1))))\n"), Nil)
    assertEquals(errors(nested + "fn f() -> () = discard(Box.Box(Box.Box(5)))\n"), Nil)

  test("Rule E8.4.b: recursive generic shapes with swapped or growing arguments terminate soundly"):
    val swapped = handle + discard + "data L of (A, B):\n    Done\n    More(a: A, rest: L of (B, A))\n"
    assertEquals(errors(swapped + "fn f(consume x: L of (u64, Handle)) -> () = discard(x)\n"), List(DiagCode.E080))
    assertEquals(errors(swapped + "fn f(consume x: L of (u64, Handle)) -> () with Log = discard(x)\n"), Nil)
    assertEquals(errors(swapped + "fn f(consume x: L of (u64, String)) -> () = discard(x)\n"), Nil)
    val growing = handle + discard + "data Box of A:\n    Box(v: A)\n" +
      "data G of A:\n    Stop\n    Grow(next: G of (Box of A))\n    Hold(v: A)\n"
    assertEquals(errors(growing + "fn f(consume x: G of Handle) -> () = discard(x)\n"), List(DiagCode.E080))
    assertEquals(errors(growing + "fn f(consume x: G of Handle) -> () with Log = discard(x)\n"), Nil)
    assertEquals(errors(growing + "fn f(consume x: G of u64) -> () = discard(x)\n"), Nil)
    assertEquals(errors(growing + "fn f(consume x: G of A) -> () with Cleanup of A = discard(x)\n"), Nil)

  test("Rule E8.4.b: a cleanup row that never settles stays `Cleanup of X`, declared only as written"):
    val tagged = discard + "effect Tag of X:\n    fn tag -> ()\ndata W of A:\n    W(n: u64)\n" +
      "W satisfies Resource of (Tag of A):\n    fn release = ()\ndata Box of A:\n    Box(v: A)\n" +
      "data G of A:\n    Stop\n    More(w: W of A, next: G of (Box of A))\n"
    assertEquals(errors(tagged + "fn f(consume x: G of u64) -> () with Tag of u64 = discard(x)\n"), List(DiagCode.E080))
    assertEquals(errors(tagged + "fn f(consume x: G of u64) -> () with Cleanup of (G of u64) = discard(x)\n"), Nil)
    val doubling = tagged.replace("G of (Box of A)", "G of (Tuple of (A, A))")
    assertEquals(
      errors(doubling + "fn f(consume x: G of u64) -> () with Tag of u64 = discard(x)\n"),
      List(DiagCode.E080)
    )
