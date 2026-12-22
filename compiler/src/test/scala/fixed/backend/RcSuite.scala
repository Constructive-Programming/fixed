package fixed.backend

import fixed.backend.Atom.Var
import fixed.backend.Expr.{Dup, Let, Ret}

/** The cases [[Rc]] keeps apart that few programs reach, or none. The last three are on Core built by hand: no pass
  * makes such Core today. [[Demands]] never picks for reuse a cell that is live after the branch that would reuse it,
  * [[Versions]] gives every reuse of one cell the same test, and a builder always uses the cell whose hole it takes.
  */
class RcSuite extends munit.FunSuite, EmitHarness:

  /** `l` is read before the `if` that consumes it, and `p` ends after. `main` still holds `p`, so `l` moved out with no
    * count of its own would be freed in the `if` while `p` points to it.
    */
  test("a field consumed in a branch before its cell ends keeps its dup"):
    val src = header + "data L:\n    E\n    C(h: u64, t: L)\n\ndata Two:\n    Two(l: L, r: L)\n\n" +
      "fn sum(xs: L) -> u64 with Overflow =\n    match xs:\n        L.C(h, t) => h + sum(t)\n        L.E => 0\n\n" +
      "fn late(p: Two, c: bool) -> u64 with Overflow =\n    let l = p.l\n" +
      "    let a = if c: sum(L.C(5, l)) else: 0\n    let r = p.r\n    a + sum(L.C(7, r))\n\n" +
      "fn main() -> () with Console + Overflow =\n    let p = Two.Two(L.C(1, L.C(2, L.E)), L.C(3, L.E))\n" +
      "    Console.printLine(late(p, true).show())\n    Console.printLine(late(p, false).show())\n" +
      "    Console.printLine(late(p, true).show())\n"
    val _ = check("late_field", src, "18\n10\n18\n", in = modes ++ cellModes)

  /** `redo` borrows `p`, which `main` uses again, and rebuilds the `Maybe` it reads out of it: in the baseline version
    * that `Maybe`'s layout is open, and the reuse tests a count that `p` still holds.
    */
  test("a field of a borrowed value is owned where a constructor may reuse its cell"):
    val src = header + "data Maybe of A:\n    None\n    Some(a: A)\n\ndata Wrap of A:\n    Wrap(m: Maybe of A)\n\n" +
      "fn redo(p: Wrap of A, f: A -> A) -> Maybe of A =\n    match p:\n        Wrap.Wrap(m) => match m:\n" +
      "            Maybe.Some(a) => Maybe.Some(f(a))\n            Maybe.None => Maybe.None\n\n" +
      "fn text(m: Maybe of String) -> String =\n    match m:\n        Maybe.Some(s) => s\n" +
      "        Maybe.None => \"none\"\n\n" +
      "fn main() -> () with Console =\n    let p = Wrap.Wrap(Maybe.Some(\"a\".concat(\"b\")))\n" +
      "    Console.printLine(text(redo(p, (s) -> s.concat(\"c\"))))\n    match p:\n" +
      "        Wrap.Wrap(m) => Console.printLine(text(m))\n"
    val _ = check("lent_reuse", src, "abc\nab\n", in = modes ++ cellModes)

  private def v(name: String, t: CType = CType.Boxed): Var = Var(name, t)
  private val (x, y, z, c, h) = (v("x"), v("y"), v("z"), v("c", CType.Bool), v("h", CType.Hole))
  private val one = List(Atom.StrC("s"))
  private def counted(body: Expr, params: Var*): Expr = Rc(Fn("f", params.toList, CType.Boxed, body)).body
  private def reuse(unconditional: Boolean): Expr = Let(z, Rhs.Reuse(x, 1, one, unconditional), Ret(z))

  /** The runtime functions `e` calls, branches included, in order. */
  private def calls(e: Expr): List[String] = Core.lets(e).collect { case (_, Rhs.Call(f, _, true)) => f }

  test("a cell reused in a branch and live after it is duplicated for the branch, not lent to it"):
    val read = Let(v("n", CType.Bool), Rhs.Field(x, 0), reuse(unconditional = false))
    val body = Let(y, Rhs.If(c, read, Ret(Atom.StrC("t"))), Let(z, Rhs.Con(1, List(x, y)), Ret(z)))
    counted(body, x, c) match
      case Dup(`x`, e @ Let(`y`, Rhs.If(_, taken, _), _)) =>
        assertEquals(calls(taken), List("fx_reuse"))
        assertEquals(Core.lets(e).collect { case (_, Rhs.Reuse(t: Var, _, _, _)) => Rc.token(t) }, List(true))
      case other => fail(s"no dup for the branch: $other")

  test("a cell some branch reuses only after a test gives a tested token"):
    val either = (a: Boolean, b: Boolean) => counted(Let(y, Rhs.If(c, reuse(a), reuse(b)), Ret(y)), x, c)
    val tokens = List((true, false), (false, true), (true, true)).map((a, b) => calls(either(a, b)).distinct)
    assertEquals(tokens, List(List("fx_reuse"), List("fx_reuse"), List("fx_reuse_excl")))

  test("a cell is held until its hole is taken"):
    counted(Let(y, Rhs.Con(1, one), Let(h, Rhs.Hole(y, 0), Ret(Atom.UnitC)))) match
      case Let(`y`, _, Let(`h`, _, Expr.Drop(`y`, _))) => ()
      case other                                       => fail(s"dropped before its hole is taken: $other")
