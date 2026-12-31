package fixed.backend

import java.nio.file.{Files, Path}

import fixed.diagnostics.DiagCode

/** `clone` honoured as written (`spec/memory_management.md` Rule MM5.5.a) on `clone_heap` of
  * `modes`: a heap cell for every `clone`, none on a frame; the class the memory analysis gives the
  * receiver; the checked runtime's stop on a frame cell; and the notice `W111`.
  */
class CloneSuite extends munit.FunSuite, EmitHarness:

  private val source = Files.readString(Path.of("compiler", "src", "test", "fixed", "modes", "clone_heap.fixed"))

  /** The build modes in which a record is a cell. */
  private val celled = modes.map(_.copy(flat = false))

  /** Heap cells built, fresh or by reuse. */
  private def heapCells(counts: Map[String, Long]): Long =
    counts("allocs") + counts("reuse_excl") + counts("reuse_test_pass")

  /** One string, the ten cells the ten `clone`s make, and `written`'s receiver, whose cell the body
    * reuses for its result; with every cell built, also the `H`s of `field` and `wrapped`, which hold
    * a cloned value. Not one frame cell: without the rule, scalar replacement removes the cells only
    * read and frame placement takes the others. A flat value has no cell, so its `clone` copies its
    * words (Rule CM3.9): only the string is left.
    */
  test("every clone makes a heap cell and none is on a frame (Rule MM5.5.a)"):
    val counts = unshown(check("clone_heap", source, "65\n", in = modes ++ celled ++ cellModes), 2)
    modes.foreach(m => assertEquals(heapCells(counts(m)), 1L, m))
    celled.foreach(m => assertEquals(heapCells(counts(m)), 12L, m))
    cellModes.foreach(m => assertEquals(heapCells(counts(m)), 14L, m))
    counts.foreach((m, c) => assertEquals(c("frame_allocs"), 0L, m))

  /** `local` builds its receiver; `param` takes it, so the caller's `P.P(1, 3)` in `main` is cloned too. */
  test("the receiver of a clone has class Heap, for the reason that it is cloned (Rule MM5.5.a)"):
    val a =
      Backend.analyse(Native.compiled("clone_heap.fixed", source), Mode.Default.budget, scalar = false, flat = false)
        .fold(ds => fail(s"$ds"), identity)
    val local = a.memory.allocations("local")
    assertEquals(local.map(_.cls), List(LifetimeClass.Heap))
    assert(local.head.reasons.exists(_.startsWith("cloned, at ")), local)
    assertEquals(a.memory.escapes("param").map(_.toString), List("Unbounded"))

  test("a checked build stops on a clone of a frame cell"):
    val ir =
      """|@fx_frame_a = external thread_local(localexec) global { ptr, ptr, ptr }
         |declare ptr @fx_frame_alloc(ptr, i32, i32, i64)
         |declare ptr @fx_clone(ptr)
         |
         |define i8 @"fx_u_main"() {
         |entry:
         |  %c = call ptr @fx_frame_alloc(ptr @fx_frame_a, i32 7, i32 0, i64 16)
         |  %d = call ptr @fx_clone(ptr %c)
         |  ret i8 0
         |}
         |""".stripMargin
    val exe = Backend.ship(ir, dir.resolve("clone-frame"), true, stats = true).fold(d => fail(d.message), identity)
    val (code, _, err) = Native.run(exe)
    assertEquals(code, 103, err)
    assert(err.contains("clone of a frame cell"), err)

  /** `local` and `direct` only read what they clone; `written`'s `clone` has a body; the other
    * seven pass it on, return it or store it, where the cell is needed.
    */
  test("W111: a clone whose result is only read, with what to write instead"):
    val notices = Native.compiled("clone_heap.fixed", source).diagnostics.filter(_.code == DiagCode.W111)
    assertEquals(
      notices.flatMap(_.suggestion).map(_.takeWhile(_ != ':')),
      List("write `let q = p`", "write `P.P(i, 10)`")
    )
    assert(notices.forall(!_.isError), notices)

  /** Only `pattern` reads its clone and nothing else: `lambda` reads it in a closure, `shadowed`
    * names another value `q`, `whole` binds it whole in a `match`, `unused` never uses it, and `swap`'s
    * written `clone` returns another value.
    */
  test("W111: no notice where the clone may be needed or is not the receiver"):
    val src =
      """|data P:
         |    P(x: u64, y: u64)
         |
         |P satisfies Clone
         |
         |data S:
         |    S(x: u64, y: u64)
         |
         |S satisfies Clone:
         |    fn clone = S.S(self.y, self.x)
         |
         |fn pattern(p: P) -> u64 =
         |    let q = p.clone()
         |    match q:
         |        P.P(a, _) => a
         |
         |fn lambda(p: P) -> u64 =
         |    let q = p.clone()
         |    let f = (n: u64) -> q.x
         |    f(1)
         |
         |fn shadowed(p: P) -> P =
         |    let q = p.clone()
         |    let r = q.x
         |    let q = P.P(r, r)
         |    q
         |
         |fn whole(p: P) -> P =
         |    let q = p.clone()
         |    match q:
         |        w => w
         |
         |fn unused(p: P) -> u64 =
         |    let _q = p.clone()
         |    p.x
         |
         |fn swap(s: S) -> u64 = s.clone().x
         |""".stripMargin
    val unit = fixed.compileCode(src)
    val notices = unit.diagnostics.filter(_.code == DiagCode.W111)
    assertEquals(notices.map(d => unit.source.lineColumn(d.span.start)._1), List(13), unit.diagnostics)
