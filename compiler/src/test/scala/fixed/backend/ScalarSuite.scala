package fixed.backend

import java.nio.file.{Files, Path}

/** Rule MM3.4 ([[ScalarReplace]]) on `scalar_gone` and `scalar_kept` of `modes`: cells, inlining. With a record a cell,
  * but where noted: a flat value has none ([[FlatValues]]).
  */
class ScalarSuite extends munit.FunSuite, EmitHarness:

  private def source(name: String, ext: String): String =
    Files.readString(Path.of("compiler", "src", "test", "fixed", "modes", s"$name.$ext"))

  private def cells(counts: Map[String, Long]): Long = counts("allocs") + counts("frame_allocs")

  /** Cells, heap and frame, by default and with `--no-specialise`: `scalar_gone` its 4 strings;
    * `scalar_kept` 13 strings, 2 failures and 19 other cells. The known closure becomes a direct call. Both read-only
    * `Two`s disappear by default. With
    * `--no-specialise` the `Two` passed to the baseline `fstOf` stays.
    */
  private val celled = modes.map(_.copy(flat = false))
  private val built = Map("scalar_gone" -> (4L, 4L), "scalar_kept" -> (15L + 19, 15L + 19 + 1))

  /** Cells with the pass off: `scalar_kept` its two `Two`s more; `scalar_gone` 8 records a step
    * of its 1,000, `label`'s `Tag`, the matched `Rect` and the 100 `Box3`s of its `map`.
    */
  private val without = Map("scalar_gone" -> (4L + 1000 * 8 + 2 + 100), "scalar_kept" -> (15L + 19 + 2))

  /** Cells where records are flat: the strings, and the lists and failures of `scalar_kept`. */
  private val flat = Map("scalar_gone" -> 4L, "scalar_kept" -> 19L)

  built.foreach { case (name, (default, plain)) =>
    test(s"$name: the records only read are not built, the others are (Rule MM3.4)"):
      val counts = check(name, source(name, "fixed"), source(name, "expected"), in = modes ++ celled ++ cellModes)
      assertEquals(cells(counts(celled(0))), default, "default")
      assertEquals(cells(counts(celled(1))), plain, "--no-specialise")
      modes.foreach(m => assertEquals(cells(counts(m)), flat(name), m))
      cellModes.foreach(m => assertEquals(cells(counts(m)), without(name), m))
  }

  /** `pair` keeps `viaReader`'s record, `viaResult`'s is passed on, `local` takes and returns none. */
  test("a reader is inlined only where that removes a cell (Rule MM3.4)"):
    val calls = (name: String, in: String, f: String) =>
      val defs = Native.definitions(ir(name, source(name, "fixed"), celled(0)))
      val bodies = defs.collect { case (n, (_, b)) if n.startsWith(s"@\"fx_u_$in") => b }
      assert(bodies.nonEmpty, s"no function $in in $name")
      bodies.exists(s"""call \\S+ @"fx_u_$f[!#"]""".r.findFirstIn(_).nonEmpty)

    assert(calls("scalar_kept", "viaReader", "pair") && calls("scalar_kept", "viaReader", "sum"))
    assert(calls("scalar_kept", "main", "viaResult") && calls("scalar_gone", "fused", "local"))
    List("make", "volume", "area").foreach(f => assert(!calls("scalar_gone", "fused", f), s"`$f` is inlined"))

  /** The cell `c` with a hole (`Rhs.Hole`, §7.1) is read only by field otherwise; the hole is a use
    * that is no read, so the cell stays, and the program runs clean in the checked build.
    */
  test("a cell with a hole is built even where every other use reads it (Rule MM3.4)"):
    val List(c, h, u, x, o) =
      List(
        "c" -> CType.Boxed,
        "h" -> CType.Hole,
        "u" -> CType.Unit,
        "x" -> CType.Boxed,
        "o" -> CType.Boxed
      )
        .map[Atom.Var](Atom.Var(_, _))
    val read = Expr.Let(x, Rhs.Field(c, 0), Expr.Ret(Atom.UnitC))
    def fn(holed: Boolean) =
      val cell = (field: Atom) => (body: Expr) => Expr.Let(c, Rhs.Con(1, List(field)), body)
      val body =
        if !holed then cell(Atom.StrC("s"))(read)
        else
          val fill = Expr.Let(h, Rhs.Hole(c, 0), Expr.Let(u, Rhs.Fill(h, Atom.StrC("s")), read))
          Expr.Let(o, Rhs.Call("fx_hole", Nil, runtime = true), cell(o)(fill))
      Fn(if holed then "holed" else "plain", Nil, CType.Unit, body)
    val lower = Lower(Native.compiled("holes.fixed", "fn main() -> () = ()\n"))
    val calls = List("plain", "holed").foldRight(Expr.Ret(Atom.UnitC): Expr)((f, e) =>
      Expr.Let(Atom.Var(s"r.$f", CType.Unit), Rhs.Call(f, Nil, runtime = false), e)
    )
    lower.fns.clear()
    List(Fn("main", Nil, CType.Unit, calls), fn(holed = false), fn(holed = true)).foreach(f => lower.fns(f.name) = f)
    lower.scalarReplace()
    val built = (f: String) => Core.lets(lower.fns(f).body).exists { case (_, _: Rhs.Con) => true; case _ => false }
    assert(!built("plain") && built("holed"), lower.fns.values.toList)
    val ir = Backend.emit(Backend.analyseCore(lower.functions)).fold(ds => fail(s"$ds"), identity)
    val exe = Backend.ship(ir, dir.resolve("holes"), checks = true, stats = true).fold(d => fail(d.message), identity)
    val (code, _, err) = Native.run(exe, "")
    assertEquals(code, 0, err)
    assertEquals(Native.counters(err).get("frame_allocs"), Some(1L), err)
