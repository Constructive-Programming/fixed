package fixed.backend

import fixed.backend.Expr.{Let, Ret}

/** That [[CopyNeeds]] finds a copy that does more than its original. The corpora are checked by [[CountedCore]]. */
class CopyNeedsSuite extends munit.FunSuite:

  private lazy val analysed = Backend.analyse(
    Native.compiled(
      "needs.fixed",
      Native.list + "fn main() -> () with Console + Overflow =\n" +
        "    let xs = L.C(1, L.C(2, L.E))\n    Console.printLine((first(xs) + first(bump(xs))).show())\n"
    ),
    scalar = false,
    fusion = false,
    flat = false
  ).fold(ds => fail(s"$ds"), identity)

  private def report(a: Analysed) = CopyNeeds(a, Lending(a, frames = true, Backend.rc).built)

  /** `first` with other code, as a copy of it. */
  private def excess(code: Atom.Var => Expr): List[(Int, String)] =
    val f = analysed.fns.find(_.name.startsWith("first")).getOrElse(fail("no `first`"))
    val copy = f.copy(name = s"${f.name}#copy", body = code(f.params.head), version = Some(Version(f.instance, false)))
    CopyNeeds(analysed.copy(fns = copy :: analysed.fns), Lending(analysed, frames = true, Backend.rc).built).excess
      .filter(_.fn == copy.name).map(e => (e.param, e.said))

  private val part: Atom.Var = Atom.Var("part", CType.Boxed)
  private val made: Atom.Var = Atom.Var("made", CType.Boxed)
  private def write(a: Atom) = Rhs.Call(Arrays.Own, List(a, Atom.UnitC), runtime = true)

  test("the copies the compiler makes ask no more than their originals"):
    val r = report(analysed)
    assertEquals(r.excess, Nil)
    assert(r.params > 0 && r.copies > 0, r)

  test("a copy that returns, stores or writes a parameter that its original only reads is found"):
    assertEquals(excess(p => Ret(p)), List((0, "only read")))
    assertEquals(excess(p => Let(made, Rhs.Con(1, List(p)), Ret(Atom.UnitC))), List((0, "only read")))
    assertEquals(excess(p => Let(made, write(p), Ret(Atom.UnitC))), List((0, "only read")))

  test("so is one that writes a part of it, but not one that keeps a part"):
    val read = (p: Atom.Var) => Rhs.Field(p, 1)
    assertEquals(excess(p => Let(part, read(p), Let(made, write(part), Ret(Atom.UnitC)))), List((0, "only read")))
    assertEquals(excess(p => Let(part, read(p), Ret(part))), Nil)
