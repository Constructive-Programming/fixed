package fixed.backend

import java.nio.file.{Files, Path}

import fixed.cli.Commands

/** Frame cells: the data stack (`spec/memory_management.md` Rules MM6.1, MM6.2) in the runtime,
  * driven by hand-written LLVM IR (bump allocation over several chunks, a mark and a reset, the
  * counters, the checked build's poison), and what [[Frames]] places on it, in both build modes,
  * with every cell built ([[ScalarReplace]] off, which would remove the cells only read).
  */
class FrameSuite extends fixed.SlowTests:

  private val dir = Path.of("target", "frame-tests")

  private val modes = Path.of("compiler", "src", "test", "fixed", "modes")

  /** `fx_u_main` allocating `n` frame cells of three slots after a mark, each `dup`ed, dropped twice
    * and `dup`ed again, its count then checked to be the sentinel still; resetting to the mark, and
    * then `after`.
    */
  private def program(n: Int, after: String) =
    s"""|@fx_frame_a = external thread_local(localexec) global { ptr, ptr, ptr }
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
      """|@fx_frame_a = external thread_local(localexec) global { ptr, ptr, ptr }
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
    s"""|@fx_frame_a = external thread_local(localexec) global { ptr, ptr, ptr }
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
      Backend.compile(
        unit(Path.of(dir, s"$name.fixed")),
        mode.copy(scalar = false, flat = false)
      ).fold(ds => fail(s"$ds"), identity)
    val input = Path.of(dir, s"$name.input")
    val (code, out, err) = run(s"$name-$mode", ir, checks, if Files.exists(input) then Files.readString(input) else "")
    assertEquals(code, 0, err)
    (out, Native.counters(err), ir)

  List(Mode.Default, Mode.NoSpecialise).foreach { mode =>
    test(s"frame cells that only code compiled for them reaches have no count word ($mode)"):
      /** Every cell that `frame_bare` builds in its own function's area is bare: 8 bytes of descriptor
        * and 8 per field, 8 bytes less than with the count word. The 1,003 boxes that `make` builds in
        * its caller's area have the count word. No list is built for `steps`: its `unfold` performs no effect.
        */
      List(false, true).foreach { checks =>
        val (out, counts, ir) = ran("frame_bare", mode, checks)
        assertEquals(out, Files.readString(modes.resolve("frame_bare.expected")))
        assertEquals((counts("frame_allocs"), counts("frame_bytes")), (6015L, 136424L), checks)
        assert(!ir.contains("call ptr @fx_frame_alloc("), "a cell of its function's own area has a count word")
      }

      /** `temps`'s 2,000,000 matrices, built by `make` in the loop's area: 88 bytes each; also the `Parsed` of its
        * one size, 24 bytes.
        */
      val parsed = 1L
      val (_, temps, _) = ran("temps", mode, checks = false, dir = "bench/programs/placement")
      assertEquals((temps("frame_allocs"), temps("frame_bytes")), (2000000L + parsed, 176000000L + 24 * parsed))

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
      scalar = false,
      flat = false
    )
      .fold(ds => fail(s"$ds"), identity)
    Frames(Consume(a)._1, a.memory)

  /** Rule PR8.2.c, on `frame_lent`: `borrowed` as the build has it. */
  List(Mode.Default, Mode.NoSpecialise).foreach { mode =>
    test(s"a function that only reads a value borrows it where every call gives it one on a frame ($mode)"):
      val a = Backend.analyse(unit(modes.resolve("frame_lent.fixed")), mode.budget, scalar = false, flat = false)
        .fold(ds => fail(s"$ds"), identity)
      def lent(frames: Boolean) =
        val p = Lending(a, frames)
        p.placed.fns.filter(f => p.lent(f.name).exists(f.params(_).ctype.counted))
          .map(_.name.replaceFirst("[!#].*", "")).filterNot(_.startsWith("handle.")).toSet
      assertEquals(lent(frames = true), Set("check", "last", "sole"))
      assertEquals(lent(frames = false), Set("check"), "`again` keeps its tree")
  }

  /** `frame_lent` as a test build has it, where the compiler takes the parameters `also`, too, to get a frame's value. */
  private def claimed(also: String*): String =
    val a = Backend.analyse(unit(modes.resolve("frame_lent.fixed")), scalar = false, flat = false)
      .fold(ds => fail(s"$ds"), identity)
    val p = Lending(a, frames = true)
    val more = p.placed.fns.filter(f => also.contains(f.name.replaceFirst("[!#].*", ""))).map(_.name -> 0)
    assert(more.sizeIs >= also.size, s"$also")
    EmitLLVM(p.placed.copy(framed = p.placed.framed ++ more), internal = false, a.arithmetic).program(p.counted)

  test("a checked build stops where a parameter said to get a value on a frame gets one on the heap"):
    val right = claimed()
    assert(right.contains("call void @fx_framed(ptr"), right)
    assertEquals(run("framed", right, checks = true)._1, 0)
    List("both", "texts").foreach { f =>
      val (code, _, err) = run(s"framed-$f", claimed(f), checks = true)
      assertEquals((f, code), (f, 103), err)
      assert(err.contains("a value on the heap where every call gives one on a frame"), err)
    }

  /** A value on a frame, with a count word and without, a static one and null; then one on the heap and a released one. */
  test("fx_framed takes a cell of a frame, a static cell and null, and no other"):
    def ir(cell: String) =
      s"""|@fx_frame_a = external thread_local(localexec) global { ptr, ptr, ptr }
          |@static = global { i64, i16, i16, i32 } { i64 -1, i16 0, i16 0, i32 0 }
          |declare ptr @fx_alloc(i32, i32, i64)
          |declare void @fx_drop(ptr)
          |declare ptr @fx_frame_alloc(ptr, i32, i32, i64)
          |declare ptr @fx_frame_alloc_bare(ptr, i32, i32, i64)
          |declare void @fx_frame_reset(ptr, ptr)
          |declare void @fx_framed(ptr)
          |
          |define i8 @"fx_u_main"() {
          |entry:
          |  %m = load ptr, ptr @fx_frame_a
          |$cell
          |  call void @fx_frame_reset(ptr @fx_frame_a, ptr %m)
          |  ret i8 0
          |}
          |""".stripMargin
    val (heap, frame) = (
      "  %h = call ptr @fx_alloc(i32 1, i32 0, i64 8)\n  call void @fx_framed(ptr %h)\n  call void @fx_drop(ptr %h)",
      "  %c = call ptr @fx_frame_alloc(ptr @fx_frame_a, i32 1, i32 0, i64 8)\n"
    )
    val good = frame + "  %b = call ptr @fx_frame_alloc_bare(ptr @fx_frame_a, i32 1, i32 0, i64 8)\n" +
      List("%c", "%b", "@static", "null").map(v => s"  call void @fx_framed(ptr $v)").mkString("\n")
    val released = frame + "  call void @fx_frame_reset(ptr @fx_frame_a, ptr %m)\n  call void @fx_framed(ptr %c)"
    val runs = List(good -> true, heap -> true, released -> true, heap -> false).zipWithIndex
      .map { case ((cell, checks), i) => run(s"framed-cell$i", ir(cell), checks) }
    assertEquals(runs.map(_._1), List(0, 103, 103, 0), runs)
    assert(runs(2)._3.contains("a frame cell used after its scope ended"), runs(2))

  /** `f`, or its version for what a call of it proves ([[ReadVersions]]), whose cells are the same. */
  private def version(p: Frames, f: String): String =
    p.fns.map(_.name).find(n => n.replaceFirst("![0-9,]+", "") == f && n != f).getOrElse(f)

  /** Whether `f` builds anything in a frame area: a cell, or a call's result. */
  private def places(p: Frames, f: String): Boolean = p.areas.get(version(p, f)).exists(_.nonEmpty)

  List(Mode.Default, Mode.NoSpecialise).foreach { mode =>
    test(s"values that leave their scope are not placed on its frame ($mode)"):
      val escapes = placed("frame_escapes", mode)
      List("viaResult", "viaField", "viaAbort", "collect", "pick").foreach(f => assert(!places(escapes, f), f))

      /** A closure is a cell of its captures: `viaClosure` builds it, and what it holds, in its caller's area. */
      val held = escapes.areas(version(escapes, "viaClosure"))
      assert(held.nonEmpty && held.values.forall(_ == Frames.Area.Dest), held)

      /** Its result is a cell in `main`'s area or the payload of an abort, on the heap: counted. */
      val caught = Core.lets(escapes.fns.find(_.name == "main").get.body).collect {
        case (x, Rhs.Call("caught", _, _)) => x.name
      }
      assertEquals(caught.map(escapes.area("main", _)), List.fill(2)(Some(Frames.Area.Own)))
      assert(!caught.exists(escapes.frame("main")), escapes.frame("main"))
      val more = placed("frame_more", mode)
      List("viaTable", "viaPart", "viaNested", "viaFold", "wrapSum").foreach(f => assert(!places(more, f), f))

      /** Their results only: the box that `inner` builds where `m` has none, and that of the last callback called. */
      List("viaSatisfies", "viaPara").foreach(f =>
        assertEquals(more.areas(version(more, f)).values.toList, List(Frames.Area.Dest), f)
      )
      val adv = placed("frame_adv", mode)
      assert(!places(adv, "viaCall"), adv.areas)

      /** A closure kept in a cell that is only read: both on the frame. */
      assert(adv.scoped(version(adv, "usePair")), adv.areas)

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
    "orOwn" -> (0, 1),
    "viaOrOwn" -> (4, 0),
    "wrap" -> (0, 2),
    "viaWrap" -> (2, 0),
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
    "jump" -> (1, 0),
    "six" -> (0, 0),
    "five" -> (0, 2),
    "viaFive" -> (1, 0),
    "later" -> (1, 3),
    "levels" -> (1, 0),
    "main" -> (0, 0)
  )

  /** The cells and calls that `f` places in its own area, and in its caller's. */
  private def count(p: Frames, f: String): (Int, Int) =
    val in = p.areas(version(p, f)).values
    (in.count(_ == Frames.Area.Own), in.count(_ == Frames.Area.Dest))

  List(Mode.Default, Mode.NoSpecialise).foreach { mode =>
    test(s"a call builds its result in the area its caller gives, where the whole result fits there ($mode)"):
      val p = placed("frame_calls", mode)
      assertEquals(calls.map((f, _) => f -> count(p, f)), calls)
      assert(
        !p.areas.get("jump").exists(_.nonEmpty),
        "the version that the closure leads back to, not the first call's"
      )
  }

  /** As `calls`, for `frame_holes`, whose first lines say why. */
  private val holed = Map(
    "List of u64 satisfies FoldingSequence: Self.indices" -> (0, 1),
    "numbers" -> (1, 0),
    "nodes" -> (1, 0),
    "mapped" -> (2, 0),
    "inTurn" -> (4, 0),
    "chained" -> (3, 0),
    "atOnce" -> (3, 0),
    "onto" -> (0, 2),
    "counted" -> (2, 0),
    "cutAt" -> (2, 0),
    "cutNodes" -> (2, 0),
    "boxes" -> (0, 0),
    "rebuilt" -> (1, 0),
    "shared" -> (1, 0),
    "leaves" -> (0, 0),
    "chosen" -> (1, 0),
    "wrapped" -> (1, 2),
    "unwrapped" -> (1, 0),
    "turns" -> (1, 0),
    "newest" -> (0, 0),
    "latest" -> (0, 0),
    "behind" -> (0, 0),
    "deeper" -> (0, 0),
    "mixed" -> (0, 0)
  )

  test("a list or a tree built from its first cell on is on the frame of a caller that only reads it, or on the heap"):
    val p = placed("frame_holes", Mode.Default)
    assertEquals(holed.map((f, _) => f -> count(p, f)), holed)

    /** Between two lists of which the first is dead, in a branch too, and once no list is read any more; not where
      * `around` and `either` read theirs later, nor in `smalls` between two cells. `chained` resets before its last
      * list, as the one before is on the heap.
      */
    val resets = (f: String) => p.scope(p.fns.find(_.name == version(p, f)).get).fold(0)(_.resets.size)
    assertEquals(
      List("inTurn", "inBranch", "around", "either", "mapped", "numbers", "smalls", "chained", "atOnce").map(resets),
      List(4, 3, 1, 1, 1, 1, 0, 2, 1)
    )

  test("a path that builds nothing on the frame does not reset it"):
    val folders = unit(Path.of("bench/programs/placement/folders.fixed"))
    val code = Backend.compile(folders).fold(ds => fail(s"$ds"), identity)
    val walk = Native.definitions(code).collectFirst {
      case (n, d) if n.contains("fx_u_taken#") && d._2.contains("@fx_frame_alloc") => d._2
    }.getOrElse(fail("no walk builds its trail on the frame"))
    assertEquals("call void @fx_frame_reset\\(".r.findAllIn(walk).size, 1, walk)

  /** The builds with frames are `ModesSuite`'s. */
  test("lists and trees with holes, every cell on the heap: output and balance"):
    val (out, counts, _) = ran("frame_holes", Mode.Default.copy(frames = false), checks = true)
    assertEquals(out, Files.readString(modes.resolve("frame_holes.expected")))
    assertEquals(counts("allocs"), counts("frees"))
    assertEquals(counts("frame_allocs"), 0L)

  /** Without scalar replacement, so that every cell is built. The recursions are millions of calls deep, and fit the
    * native stack only if the area is reset before the call. An abort leaves part of a result in the caller's area.
    */
  test("results in the caller's area: output, balance and stack"):
    val (out, counts, _) = ran("frame_calls", Mode.Default, checks = true)
    assertEquals(out, Files.readString(modes.resolve("frame_calls.expected")))
    assertEquals(counts("allocs"), counts("frees"))
    assertEquals(counts("frame_allocs"), counts("frame_frees"))

  test(
    "a list that is only taken apart and rebuilt in place is on the frame, with all that it is linked to, or on the heap"
  ):
    val (out, counts, _) = ran("frame_reuse", Mode.Default, checks = true)
    assertEquals(out, Files.readString(modes.resolve("frame_reuse.expected")))
    assertEquals(counts("allocs"), counts("frees"))
    assertEquals(counts("reuse_test_pass") + counts("reuse_test_fail"), 0L)
    assertEquals(counts("frame_allocs"), 800L)
    val (same, off, _) = ran("frame_reuse", Mode.Default.copy(frameReuse = false), checks = true)
    assertEquals(same, out)
    assertEquals(off("allocs"), off("frees"))
    assert(off("frame_allocs") < 800L && off("allocs") > counts("allocs"), "--no-frame-reuse")

  test("a checked build rebuilds a frame cell without a test, and stops on a static one"):
    def rebuild(cell: String) =
      s"""|@fx_frame_a = external thread_local(localexec) global { ptr, ptr, ptr }
          |@static = private global { i64, i16, i16, i32, i64 } { i64 -1, i16 1, i16 0, i32 0, i64 0 }
          |declare ptr @fx_frame_alloc(ptr, i32, i32, i64)
          |declare void @fx_frame_reset(ptr, ptr)
          |declare ptr @fx_reuse_excl(ptr)
          |declare ptr @fx_alloc_at(ptr, i32, i32, i64)
          |declare void @fx_drop(ptr)
          |
          |define i8 @"fx_u_main"() {
          |  %m = load ptr, ptr @fx_frame_a
          |  %f = call ptr @fx_frame_alloc(ptr @fx_frame_a, i32 1, i32 0, i64 8)
          |  %t = call ptr @fx_reuse_excl(ptr $cell)
          |  %c = call ptr @fx_alloc_at(ptr %t, i32 2, i32 0, i64 8)
          |  call void @fx_drop(ptr %c)
          |  call void @fx_frame_reset(ptr @fx_frame_a, ptr %m)
          |  ret i8 0
          |}
          |""".stripMargin
    val (code, _, err) = run("rebuild-frame", rebuild("%f"), checks = true)
    assertEquals(code, 0, err)
    assertEquals(Native.counters(err).get("allocs"), Some(0L), err)
    assertEquals(run("rebuild-static", rebuild("@static"), checks = true)._1, 103)

  private def v(name: String, t: CType = CType.Boxed): Atom.Var = Atom.Var(name, t)

  private def bind(lets: (Atom.Var, Rhs)*)(e: Expr): Expr = lets.foldRight(e) { case ((x, rhs), b) =>
    Expr.Let(x, rhs, b)
  }

  /** A cell `c` with a hole at slot 0, whose address is `h`, and `more`. */
  private def withHole(more: Atom*) = List(
    v("o") -> Rhs.Call("fx_hole", Nil, runtime = true),
    v("c") -> Rhs.Con(1, v("o") :: more.toList),
    v("h", CType.Hole) -> Rhs.Hole(v("c"), 0)
  )
  private val cell = v("v") -> Rhs.Con(1, List(Atom.StrC("s")))
  private val fill = v("u", CType.Unit) -> Rhs.Fill(v("h", CType.Hole), v("v"))
  private val unit = Expr.Ret(Atom.UnitC)

  /** The placement of `fns`, each called by `main` with static cells for its parameters, and `callees`. */
  private def placedCore(fns: Fn*)(callees: Fn*): Frames =
    val calls = fns.zipWithIndex.map((f, i) =>
      val nil = v(s"nil$i") -> Rhs.Con(0, Nil)
      List(nil, v(s"r$i", f.ret) -> Rhs.Call(f.name, f.params.map(_ => nil._1), runtime = false))
    ).toList.flatten
    val a = Backend.analyseCore(Fn("main", Nil, CType.Unit, bind(calls*)(unit)) :: fns.toList ++ callees)
    Frames(Consume(a)._1, a.memory)

  /** What is filled in is held as a field is (`spec/memory_management.md` §7.1, "Holes"): a frame cell owes no drop. */
  test("a cell with a hole is a frame cell where what fills the hole is one"):
    val p = v("p")
    val read = v("x") -> Rhs.Field(v("c"), 0)
    val fresh = Fn("fresh", Nil, CType.Unit, bind(withHole() ++ List(cell, fill, read)*)(unit))
    val lent = Fn(
      "given",
      List(p),
      CType.Unit,
      bind(withHole() ++ List(fill._1 -> Rhs.Fill(v("h", CType.Hole), p), read)*)(unit)
    )
    val placed = placedCore(fresh, lent)()
    assertEquals(placed.areas("fresh"), Map("c" -> Frames.Area.Own, "v" -> Frames.Area.Own))
    assertEquals(placed.areas("given"), Map.empty)

  /** The cell is read no more, but its hole is written: a reset before that would give its room away. */
  test("the frame is not reset while a hole in one of its cells is to be filled"):
    val static = v("v") -> Rhs.Con(0, Nil)
    val body = bind(withHole() ++ List(v("x") -> Rhs.Field(v("c"), 0), static, fill)*)(unit)
    val p = placedCore(Fn("late", Nil, CType.Unit, body))()
    assertEquals(p.areas("late"), Map("c" -> Frames.Area.Own))
    val closes = p.scope(p.fns.find(_.name == "late").get).get.closes
    assertEquals(List(Expr.Let(fill._1, fill._2, unit), unit).map(closes), List(false, true))

  /** `link` fills the hole it is given and returns the cell it is in. What it fills in may lie in the area of its caller
    * only if the cell does at every call, as a heap cell would hold a cell that a reset frees, and only if the cell is in
    * the result, as a step of a loop would leave the value behind.
    */
  test("a value filled into a caller's cell lies where every caller's cell does"):
    val (head, hole, y) = (v("head"), v("h", CType.Hole), v("y"))
    def link(result: Expr) = Fn("link", List(head, hole), CType.Boxed, bind(cell, fill)(result))
    val linked = link(Expr.Ret(head))
    val call = List(y -> Rhs.Call("link", List(v("c"), hole), runtime = false), v("x") -> Rhs.Field(y, 0))
    val own = Fn("own", Nil, CType.Unit, bind(withHole() ++ call*)(unit))
    val heap = Fn("heap", List(v("p")), CType.Unit, bind(withHole(v("p")) ++ call*)(unit))
    val alone = placedCore(own)(linked)
    assertEquals((alone.areas("own").keySet, alone.areas("link")), (Set("c", "y"), Map("v" -> Frames.Area.Dest)))
    assertEquals(placedCore(own, heap)(linked).areas("link"), Map.empty)
    val empty = bind(v("e") -> Rhs.Con(0, Nil))(Expr.Ret(v("e")))
    val chosen = v("z") -> Rhs.If(Atom.BoolC(true), Expr.Ret(head), empty)
    val lost = placedCore(own)(link(bind(chosen)(Expr.Ret(v("z")))))
    assertEquals((lost.area("own", "c"), lost.areas("link")), (None, Map.empty))

    /** A function that only fills the hole builds the value on the heap, so the cell is there too. */
    val sets = Fn("sets", List(hole), CType.Unit, bind(cell, fill)(unit))
    val read = v("x") -> Rhs.Field(v("c"), 0)
    val filled = List(v("s", CType.Unit) -> Rhs.Call("sets", List(hole), runtime = false), read)
    assertEquals(
      placedCore(Fn("owner", Nil, CType.Unit, bind(withHole() ++ filled*)(unit)))(sets).areas("owner"),
      Map.empty
    )

  /** A value with a field of a type the code does not know may be built in a fresh heap cell, not in the one it reuses. */
  test("a frame cell rebuilt in place is given no cell that may be a fresh one"):
    def placed(field: CType) =
      val (p, q, w, f) = (v("p"), v("q"), v("w", CType.Witness), v("f", field))
      val inner = v("x") -> Rhs.Reuse(q, 1, List(f), unconditional = true)
      val outer = v("y") -> Rhs.Reuse(p, 1, List(inner._1), unconditional = true)
      val g = Fn("g", List(p, q, w, f), CType.Unit, bind(inner, outer)(unit))
      val cells = List("a", "b").map(x => v(x) -> Rhs.Con(1, List(Atom.StrC("s"))))
      val call = v("r", CType.Unit) -> Rhs.Call("g", List(v("a"), v("b"), Atom.UnitC, Atom.UnitC), runtime = false)
      placedCore(Fn("own", Nil, CType.Unit, bind(cells :+ call*)(unit)))(g).areas("own").keySet
    assertEquals(placed(CType.Boxed), Set("a", "b"))
    assertEquals(placed(CType.Slot("w")), Set.empty)

  test("a static result of a function without a destination may be a field of a frame cell"):
    val empty = Fn("empty", Nil, CType.Boxed, bind(v("e") -> Rhs.Con(0, Nil))(Expr.Ret(v("e"))))
    val lets = List(
      v("y") -> Rhs.Call("empty", Nil, runtime = false),
      v("c") -> Rhs.Con(1, List(v("y"))),
      v("x") -> Rhs.Field(v("c"), 0)
    )
    val p = placedCore(Fn("holds", Nil, CType.Unit, bind(lets*)(unit)))(empty)
    assertEquals(p.areas("holds"), Map("c" -> Frames.Area.Own))

  /** The checked unit of the program at `path`. */
  private def unit(path: Path) = Native.compiled(path.getFileName.toString, Files.readString(path))

  test("--no-frames keeps every cell on the heap"):
    val (mode, rest) = Commands.modeOf(List("ship", "--no-frames", "x.fixed"))
    assertEquals((mode.frames, rest), (false, List("ship", "x.fixed")))
    val temps = unit(Path.of("bench/programs/placement/temps.fixed"))
    val ir =
      (m: Mode) => Backend.compile(temps, m.copy(scalar = false, flat = false)).fold(ds => fail(s"$ds"), identity)
    assert(ir(Mode.Default).contains("call ptr @fx_dest_alloc"))
    val off = ir(Mode.Default.copy(frames = false))
    assert("call \\S+ @fx_(dest_alloc|frame_)".r.findFirstIn(off).isEmpty, off)

  test(
    "the memory report gives where the code places each allocation, and the calls that build their result in the frame"
  ):
    val more = unit(modes.resolve("frame_more.fixed"))
    val a = Backend.analyse(more, scalar = false, flat = false).fold(ds => fail(s"$ds"), identity)
    val report = MemoryReport.text(more, a).replaceAll("![0-9,]+", "")
    assert(report.contains("placed: Frame(local)"), report)
    assert(report.contains("placed: Dest(result): the area the caller gives, or the heap"), report)
    assert(report.contains("call: make\n"), report)
    val bare = unit(modes.resolve("frame_bare.fixed"))
    val bareReport =
      MemoryReport.text(bare, Backend.analyse(bare, scalar = false, flat = false).fold(ds => fail(s"$ds"), identity))
        .replaceAll("![0-9,]+", "")
    assert(bareReport.contains("placed: Frame(local), no count word"), bareReport)
    assert(!MemoryReport.text(more, a, Mode.Default.copy(frames = false)).contains("placed: Frame("))
