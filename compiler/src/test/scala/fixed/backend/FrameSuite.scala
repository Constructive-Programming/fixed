package fixed.backend

import java.nio.file.{Files, Path}

/** Frame cells: the data stack (`spec/memory_management.md` Rules MM6.1, MM6.2) in the runtime,
  * driven by hand-written LLVM IR (bump allocation over several chunks, a mark and a reset, the
  * counters, the checked build's poison), and what [[Frames]] places on it, in both build modes,
  * with every cell built ([[ScalarReplace]] off, which would remove the cells only read).
  */
class FrameSuite extends munit.FunSuite:

  private val dir = Path.of("target", "frame-tests")

  private val modes = Path.of("compiler", "src", "test", "fixed", "modes")

  /** `fx_u_main` allocating `n` frame cells of three slots after a mark, each `dup`ed, dropped twice
    * and `dup`ed again, its count then checked to be the sentinel still; resetting to the mark, and
    * then `after`.
    */
  private def program(n: Int, after: String) =
    s"""|@fx_frame_a = external global { ptr, ptr, ptr }
        |declare ptr @fx_frame_alloc(ptr, i32, i32, i64)
        |declare void @fx_frame_reset(ptr, ptr)
        |declare void @fx_drop(ptr)
        |declare void @fx_dup(ptr)
        |declare void @abort()
        |
        |define i8 @"fx_u_main"() {
        |entry:
        |  %m = load ptr, ptr @fx_frame_a
        |  br label %loop
        |loop:
        |  %i = phi i64 [ 0, %entry ], [ %n, %next ]
        |  %c = call ptr @fx_frame_alloc(ptr @fx_frame_a, i32 7, i32 0, i64 24)
        |  call void @fx_dup(ptr %c)
        |  call void @fx_drop(ptr %c)
        |  call void @fx_drop(ptr %c)
        |  call void @fx_dup(ptr %c)
        |  %rc = load i64, ptr %c
        |  %not.sentinel = icmp ne i64 %rc, -1
        |  br i1 %not.sentinel, label %sentinel.lost, label %next
        |sentinel.lost:
        |  call void @abort()
        |  unreachable
        |next:
        |  %n = add i64 %i, 1
        |  %done = icmp eq i64 %n, $n
        |  br i1 %done, label %out, label %loop
        |out:
        |  call void @fx_frame_reset(ptr @fx_frame_a, ptr %m)
        |$after
        |  ret i8 0
        |}
        |""".stripMargin

  private def run(name: String, ir: String, checks: Boolean, stdin: String = ""): (Int, String, String) =
    val exe = Backend.ship(ir, dir.resolve(s"$name-$checks"), checks, stats = true).fold(d => fail(d.message), identity)
    Native.run(exe, stdin)

  /** A second activation after the first one's reset, as large again in bigger cells: it reuses
    * the chunks the first one grew, and allocates past them.
    */
  private val again =
    """|  %m2 = load ptr, ptr @fx_frame_a
       |  br label %again
       |again:
       |  %j = phi i64 [ 0, %out ], [ %k, %again ]
       |  %d = call ptr @fx_frame_alloc(ptr @fx_frame_a, i32 7, i32 0, i64 40)
       |  %k = add i64 %j, 1
       |  %fin = icmp eq i64 %k, 100000
       |  br i1 %fin, label %end, label %again
       |end:
       |  call void @fx_frame_reset(ptr @fx_frame_a, ptr %m2)""".stripMargin

  test("frame cells span chunks, ignore dup and drop, and are all released by the reset"):
    List(false, true).foreach { checks =>
      val (code, _, err) = run("chunks", program(100000, again), checks)
      assertEquals(code, 0, err)
      val counts = Native.counters(err)
      assertEquals(counts.get("frame_allocs"), Some(200000L), err)
      assertEquals(counts.get("frame_frees"), Some(200000L), err)
      assertEquals(counts.get("allocs"), Some(0L), err)
    }

  test("a loop that resets to its mark at every step, around a nested scope, walks each cell once"):
    val ir =
      """|@fx_frame_a = external global { ptr, ptr, ptr }
         |declare ptr @fx_frame_alloc(ptr, i32, i32, i64)
         |declare void @fx_frame_reset(ptr, ptr)
         |
         |define i8 @"fx_u_main"() {
         |entry:
         |  %m = load ptr, ptr @fx_frame_a
         |  br label %loop
         |loop:
         |  %i = phi i64 [ 0, %entry ], [ %n, %loop ]
         |  %a = call ptr @fx_frame_alloc(ptr @fx_frame_a, i32 7, i32 0, i64 8)
         |  %inner = load ptr, ptr @fx_frame_a
         |  %b = call ptr @fx_frame_alloc(ptr @fx_frame_a, i32 7, i32 0, i64 16)
         |  %c = call ptr @fx_frame_alloc(ptr @fx_frame_a, i32 7, i32 0, i64 8)
         |  call void @fx_frame_reset(ptr @fx_frame_a, ptr %inner)
         |  %d = call ptr @fx_frame_alloc(ptr @fx_frame_a, i32 7, i32 0, i64 8)
         |  call void @fx_frame_reset(ptr @fx_frame_a, ptr %m)
         |  %n = add i64 %i, 1
         |  %done = icmp eq i64 %n, 200000
         |  br i1 %done, label %out, label %loop
         |out:
         |  ret i8 0
         |}
         |""".stripMargin
    List(false, true).foreach { checks =>
      val (code, _, err) = run("steps", ir, checks)
      assertEquals(code, 0, err)
      assertEquals(Native.counters(err).get("frame_frees"), Some(800000L), err)
    }

  test("an unchecked build that leaves a cell above the bottom does not count it released"):
    val (code, _, err) =
      run("unreset", program(10, "  %e = call ptr @fx_frame_alloc(ptr @fx_frame_a, i32 7, i32 0, i64 8)"), false)
    assertEquals(code, 0, err)
    assertEquals(Native.counters(err).get("frame_frees"), Some(0L), err)

  test("a checked build stops on a frame cell dropped after its scope was reset"):
    val (code, _, err) = run("dangling", program(10, "  call void @fx_drop(ptr %c)"), true)
    assertEquals(code, 103, err)
    assert(err.contains("frame cell used after its scope ended"), err)

  test("a checked build poisons the payload of a released frame cell"):
    val read =
      """|  %p = getelementptr inbounds i8, ptr %c, i64 16
         |  %v = load i64, ptr %p
         |  %bad = icmp ne i64 %v, -6510615555426900571
         |  br i1 %bad, label %fail, label %ok
         |fail:
         |  call void @abort()
         |  unreachable
         |ok:""".stripMargin
    val (code, _, err) = run("poison", program(3, read), true)
    assertEquals(code, 0, err)

  /** A bare cell (`fx_frame_alloc_bare`, 24 bytes of payload) and a cell with a count word; the bare
    * cell's tag is read at offset 0 and 42 stored and read back at offset 8, its first field; then
    * `between`, then the reset.
    */
  private def bare(between: String) =
    s"""|@fx_frame_a = external global { ptr, ptr, ptr }
        |declare ptr @fx_frame_alloc(ptr, i32, i32, i64)
        |declare ptr @fx_frame_alloc_bare(ptr, i32, i32, i64)
        |declare void @fx_frame_reset(ptr, ptr)
        |declare void @fx_drop(ptr)
        |declare void @abort()
        |
        |define i8 @"fx_u_main"() {
        |entry:
        |  %m = load ptr, ptr @fx_frame_a
        |  %b = call ptr @fx_frame_alloc_bare(ptr @fx_frame_a, i32 7, i32 0, i64 24)
        |  %c = call ptr @fx_frame_alloc(ptr @fx_frame_a, i32 7, i32 0, i64 24)
        |  %p = getelementptr inbounds i8, ptr %b, i64 8
        |  store i64 42, ptr %p
        |  %t = load i16, ptr %b
        |  %v = load i64, ptr %p
        |  %tag = icmp ne i16 %t, 7
        |  %val = icmp ne i64 %v, 42
        |  %bad = or i1 %tag, %val
        |  br i1 %bad, label %fail, label %ok
        |fail:
        |  call void @abort()
        |  unreachable
        |ok:
        |$between
        |  call void @fx_frame_reset(ptr @fx_frame_a, ptr %m)
        |  ret i8 0
        |}
        |""".stripMargin

  test("a bare frame cell is its descriptor and payload, 8 bytes less, and no count operation may reach it"):
    List(false, true).foreach { checks =>
      val (code, _, err) = run("bare", bare(""), checks)
      assertEquals(code, 0, err)
      assertEquals(Native.counters(err).get("frame_bytes"), Some(32L + 40L), err)
    }
    val (code, _, err) = run("counted", bare("  call void @fx_drop(ptr %b)"), true)
    assertEquals(code, 103, err)
    assert(err.contains("a count operation on a frame cell without a count word"), err)

  /** Output, runtime counters and LLVM IR of the test program `name` built in `mode`, checked or not. */
  private def ran(name: String, mode: Mode, checks: Boolean, dir: String = "compiler/src/test/fixed/modes") =
    val ir =
      Backend.compile(unit(Path.of(dir, s"$name.fixed")), mode.copy(scalar = false)).fold(ds => fail(s"$ds"), identity)
    val input = Path.of(dir, s"$name.input")
    val (code, out, err) = run(s"$name-$mode", ir, checks, if Files.exists(input) then Files.readString(input) else "")
    assertEquals(code, 0, err)
    (out, Native.counters(err), ir)

  List(Mode.Default, Mode.NoSpecialise).foreach { mode =>
    test(s"frame cells that only code compiled for them reaches have no count word ($mode)"):
      /** Every cell that `frame_bare` builds in its own function's area is bare: 8 bytes of descriptor
        * and 8 per field, 8 bytes less than with the count word. The 1,003 boxes that `make` builds in
        * its caller's area have the count word: 6,015 cells, 136,424 bytes. By default the 1,000 layers of
        * `steps`'s `unfold`, which the direct copy of its step builds in the loop's area ([[Steps]]), are frame
        * cells too: 32 bytes each.
        */
      val layers = if mode == Mode.Default then 1000L else 0L
      List(false, true).foreach { checks =>
        val (out, counts, ir) = ran("frame_bare", mode, checks)
        assertEquals(out, Files.readString(modes.resolve("frame_bare.expected")))
        assertEquals((counts("frame_allocs"), counts("frame_bytes")), (6015L + layers, 136424L + 32 * layers), checks)
        assert(!ir.contains("call ptr @fx_frame_alloc("), "a cell of its function's own area has a count word")
      }

      /** `temps`'s 2,000,000 boxes, built by `make` in the loop's area: 40 bytes each; also the `Parsed` of its
        * one size, 24 bytes.
        */
      val parsed = 1L
      val (_, temps, _) = ran("temps", mode, checks = false, dir = "bench/runtime")
      assertEquals((temps("frame_allocs"), temps("frame_bytes")), (2000000L + parsed, 80000000L + 24 * parsed))

    test(s"frame cells that code not compiled for them may count keep their count word ($mode)"):
      /** 24 cells with the count word, 16 bytes of header and 8 per field each, and one bare cell, `grow`'s argument,
        * read only by `grow#bare0`: 880 + 24 bytes.
        */
      val (out, counts, ir) = ran("frame_counted", mode, checks = true)
      assertEquals(out, Files.readString(modes.resolve("frame_counted.expected")))
      assertEquals((counts("frame_allocs"), counts("frame_bytes")), (25L, 904L))
      assertEquals("call ptr @fx_frame_alloc_bare\\(".r.findAllIn(ir).size, 1, ir)
  }

  /** The placement of the test program `name` in build mode `mode`. */
  private def placed(name: String, mode: Mode): Frames =
    val a = Backend.analyse(
      unit(modes.resolve(s"$name.fixed")),
      mode.budget,
      scalar = false
    )
      .fold(ds => fail(s"$ds"), identity)
    Frames(Consume(a)._1, a.memory)

  /** `f`, or its version for what a call of it proves ([[ReadVersions]]), whose cells are the same. */
  private def version(p: Frames, f: String): String =
    p.fns.map(_.name).find(n => n.replaceFirst("![0-9,]+", "") == f && n != f).getOrElse(f)

  /** Whether `f` builds anything in a frame area: a cell, or a call's result. */
  private def places(p: Frames, f: String): Boolean = p.areas.get(version(p, f)).exists(_.nonEmpty)

  List(Mode.Default, Mode.NoSpecialise).foreach { mode =>
    test(s"values that leave their scope are not placed on its frame ($mode)"):
      val escapes = placed("frame_escapes", mode)
      List("viaResult", "viaField", "viaClosure", "viaAbort", "collect", "pick").foreach(f =>
        assert(!places(escapes, f), f)
      )

      /** Its result is a cell in `main`'s area or the payload of an abort, on the heap: counted. */
      val caught = Core.lets(escapes.fns.find(_.name == "main").get.body).collect {
        case (x, Rhs.Call("caught", _, _)) => x.name
      }
      assertEquals(caught.map(escapes.area("main", _)), List.fill(2)(Some(Frames.Area.Own)))
      assert(!caught.exists(escapes.frame("main")), escapes.frame("main"))
      val more = placed("frame_more", mode)
      List("viaTable", "viaPart", "viaNested", "viaFold", "viaPara", "wrapSum").foreach(f =>
        assert(!places(more, f), f)
      )

      /** Its result only: the box that `inner` builds where `m` has none. */
      assertEquals(more.areas(version(more, "viaSatisfies")).values.toList, List(Frames.Area.Dest))
      val adv = placed("frame_adv", mode)
      assert(adv.clones.isEmpty, adv.areas)
      List("viaCall", "useClos", "usePair").foreach(f => assert(!places(adv, f), f))

    test(s"temporaries that stay in their scope are placed on its frame ($mode)"):
      assert(places(placed("frame_escapes", mode), "main"))
      val more = placed("frame_more", mode)
      List("local", "spin", "main").foreach(f => assert(places(more, f) && more.scoped(version(more, f)), f))
      val imm = placed("frame_imm", mode)
      assert(imm.scoped(version(imm, "extract")) && imm.takes(version(imm, "mkBig")), imm.areas)
  }

  /** Of each function of `frame_calls`, the cells and calls it places: how many in its own area, and how many in its
    * caller's. The program says why where there are none.
    */
  private val calls = Map(
    "make" -> (0, 1),
    "build" -> (1, 3),
    "viaBuild" -> (2, 0),
    "search" -> (0, 0),
    "best" -> (0, 1),
    "orOwn" -> (0, 0),
    "viaOrOwn" -> (0, 0),
    "wrap" -> (0, 0),
    "viaWrap" -> (0, 0),
    "both" -> (0, 0),
    "ping" -> (1, 0),
    "pong" -> (1, 0),
    "hither" -> (0, 0),
    "thither" -> (0, 0),
    "upTo" -> (1, 3),
    "count" -> (1, 0),
    "guarded" -> (1, 0),
    "added" -> (0, 0),
    "turns" -> (1, 0),
    "jump" -> (0, 0),
    "six" -> (0, 0),
    "five" -> (0, 2),
    "viaFive" -> (1, 0),
    "later" -> (1, 3),
    "levels" -> (1, 0),
    "main" -> (0, 0)
  )

  List(Mode.Default, Mode.NoSpecialise).foreach { mode =>
    test(s"a call builds its result in the area its caller gives, where the whole result fits there ($mode)"):
      val p = placed("frame_calls", mode)
      val of = (f: String) =>
        val g = version(p, f)
        val in = p.areas(g).values
        (in.count(_ == Frames.Area.Own), in.count(_ == Frames.Area.Dest))
      assertEquals(calls.map((f, _) => f -> of(f)), calls)
  }

  /** Without scalar replacement, so that every cell is built. The recursions are millions of calls deep, and fit the
    * native stack only if the area is reset before the call. An abort leaves part of a result in the caller's area.
    */
  test("results in the caller's area: output, balance and stack"):
    val (out, counts, _) = ran("frame_calls", Mode.Default, checks = true)
    assertEquals(out, Files.readString(modes.resolve("frame_calls.expected")))
    assertEquals(counts("allocs"), counts("frees"))
    assertEquals(counts("frame_allocs"), counts("frame_frees"))

  /** A cell a function only reads goes on its frame; the same cell with a hole (`Rhs.Hole`,
    * `spec/memory_management.md` §7.1) stays on the heap: a frame cell holds no reference it would
    * owe a drop, and a hole may be filled with one. So does what is filled in, though it lives no longer
    * ([[Memory]]).
    */
  test("a cell with a hole is never a frame cell"):
    val List(c, v, h, u, x, r, o) =
      List(
        "c" -> CType.Boxed,
        "v" -> CType.Boxed,
        "h" -> CType.Hole,
        "u" -> CType.Unit,
        "x" -> CType.Boxed,
        "r" -> CType.Unit,
        "o" -> CType.Boxed
      )
        .map[Atom.Var](Atom.Var(_, _))
    val read = Expr.Let(x, Rhs.Field(c, 0), Expr.Ret(Atom.UnitC))
    val names = Map(false -> "plain", true -> "holed")
    def fn(holed: Boolean) =
      val cell = (field: Atom) => (body: Expr) => Expr.Let(c, Rhs.Con(1, List(field)), body)
      val body =
        if !holed then cell(Atom.StrC("s"))(read)
        else
          val fill = Expr.Let(h, Rhs.Hole(c, 0), Expr.Let(u, Rhs.Fill(h, v), read))
          val value = Expr.Let(v, Rhs.Con(1, List(Atom.StrC("s"))), fill)
          Expr.Let(o, Rhs.Call("fx_hole", Nil, runtime = true), cell(o)(value))
      Fn(names(holed), Nil, CType.Unit, body)
    val calls =
      names.values.foldRight(Expr.Ret(Atom.UnitC): Expr)((f, e) => Expr.Let(r, Rhs.Call(f, Nil, runtime = false), e))
    val a = Backend.analyseCore(List(Fn("main", Nil, CType.Unit, calls), fn(holed = false), fn(holed = true)))
    val p = Frames(Consume(a)._1, a.memory)
    assert(places(p, "plain") && !places(p, "holed"), p.areas)

  /** The checked unit of the program at `path`. */
  private def unit(path: Path) = Native.compiled(path.getFileName.toString, Files.readString(path))

  test("--no-frames keeps every cell on the heap"):
    val (mode, rest) = fixed.Main.modeOf(List("ship", "--no-frames", "x.fixed"))
    assertEquals((mode.frames, rest), (false, List("ship", "x.fixed")))
    val temps = unit(Path.of("bench", "runtime", "temps.fixed"))
    val ir = (m: Mode) => Backend.compile(temps, m.copy(scalar = false)).fold(ds => fail(s"$ds"), identity)
    assert(ir(Mode.Default).contains("call ptr @fx_dest_alloc"))
    val off = ir(Mode.Default.copy(frames = false))
    assert("call \\S+ @fx_(dest_alloc|frame_)".r.findFirstIn(off).isEmpty, off)

  test(
    "the memory report gives where the code places each allocation, and the calls that build their result in the frame"
  ):
    val more = unit(modes.resolve("frame_more.fixed"))
    val a = Backend.analyse(more, scalar = false).fold(ds => fail(s"$ds"), identity)
    val report = MemoryReport.text(more, a).replaceAll("![0-9,]+", "")
    assert(report.contains("placed: Frame(local)"), report)
    assert(report.contains("placed: Dest(result): the area the caller gives, or the heap"), report)
    assert(report.contains("call: make\n"), report)
    val bare = unit(modes.resolve("frame_bare.fixed"))
    val bareReport = MemoryReport.text(bare, Backend.analyse(bare, scalar = false).fold(ds => fail(s"$ds"), identity))
      .replaceAll("![0-9,]+", "")
    assert(bareReport.contains("placed: Frame(local), no count word"), bareReport)
    assert(!MemoryReport.text(more, a, frames = false).contains("placed: Frame("))
