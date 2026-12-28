package fixed.backend

import java.nio.file.Path

/** The runtime primitives for multi-shot yield-bubbling (`fixed_rt.c` and `fixed_rt_gpu.cpp`): prompt ids,
  * the yield state machine, and lazy snapshots of the current handlers (Rule E7.8).
  */
class YieldRuntimeSuite extends munit.FunSuite:

  private val dir = Path.of("target", "runtime-tests", "YieldRuntimeSuite")

  private val decls =
    """|declare ptr @fx_alloc(i32, i32, i64)
       |declare void @fx_dup(ptr)
       |declare void @fx_drop(ptr)
       |declare void @fx_drop_moved(ptr, i32)
       |declare i64 @fx_prompt_next()
       |declare void @fx_yield_start(i64, ptr)
       |declare i1 @fx_yielding()
       |declare i1 @fx_unwinding()
       |declare ptr @fx_yield_take()
       |declare void @fx_yield_put(ptr)
       |declare i1 @fx_yield_catch(i64)
       |declare ptr @fx_yield_clause()
       |declare i64 @fx_ev_depth()
       |declare i64 @fx_ev_now()
       |declare i64 @fx_ev_enter(i64)
       |declare void @fx_ev_put(i64, i64, ptr, i64)
       |declare void @fx_ev_leave(i64)
       |declare ptr @fx_ev_get(i64, i64)
       |declare i64 @fx_ev_rest(i64, i64, i64)
       |declare ptr @fx_ev_snapshot(i64)
       |declare i64 @fx_ev_restore(ptr)
       |declare void @abort()
       |""".stripMargin

  private def program(body: String): String =
    s"""|$decls
        |define i8 @"fx_u_main"() {
        |entry:
        |$body
        |  ret i8 0
        |}
        |""".stripMargin

  private def run(name: String, ir: String, checks: Boolean, stats: Boolean): (Int, String, String) =
    val exe = Backend.ship(ir, dir.resolve(name), checks, stats).fold(d => fail(d.message), identity)
    Native.run(exe)

  private def check(n: Int, cond: String, negate: Boolean = false): String =
    s"""|  ${if negate then s"%not.$n = xor i1 $cond, true" else ""}
        |  br i1 ${if negate then s"%not.$n" else cond}, label %ok.$n, label %bad.$n
        |bad.$n:
        |  call void @abort()
        |  unreachable
        |ok.$n:
        |""".stripMargin

  test("fx_prompt_next returns strictly increasing nonzero prompt ids"):
    val ir = program(
      """|  %a = call i64 @fx_prompt_next()
         |  %b = call i64 @fx_prompt_next()
         |  %pos = icmp sgt i64 %a, 0
         |  %grow = icmp sgt i64 %b, %a""".stripMargin + "\n" + check(1, "%pos") + check(2, "%grow")
    )
    val (code, _, err) = run("prompts", ir, checks = true, stats = true)
    assertEquals(code, 0, err)

  test("a full yield lifecycle builds and drops the continuation chain with no leaks"):
    val ir = program(
      """|  %clause = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  %p = call i64 @fx_prompt_next()
         |  %other = add i64 %p, 1
         |  call void @fx_yield_start(i64 %p, ptr %clause)
         |  %y0 = call i1 @fx_yielding()
         |  %u0 = call i1 @fx_unwinding()
         |  %hit = call i1 @fx_yield_catch(i64 %p)
         |  %miss = call i1 @fx_yield_catch(i64 %other)
         |  %k0 = call ptr @fx_yield_take()
         |  %null0 = icmp eq ptr %k0, null
         |  %leaf = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_yield_put(ptr %leaf)
         |  %k1 = call ptr @fx_yield_take()
         |  %same1 = icmp eq ptr %k1, %leaf
         |  %node1 = call ptr @fx_alloc(i32 0, i32 1, i64 8)
         |  %node1.s = getelementptr inbounds i8, ptr %node1, i64 16
         |  store ptr %k1, ptr %node1.s
         |  call void @fx_yield_put(ptr %node1)
         |  %k2 = call ptr @fx_yield_take()
         |  %same2 = icmp eq ptr %k2, %node1
         |  %node2 = call ptr @fx_alloc(i32 0, i32 1, i64 8)
         |  %node2.s = getelementptr inbounds i8, ptr %node2, i64 16
         |  store ptr %k2, ptr %node2.s
         |  call void @fx_yield_put(ptr %node2)
         |  %hit2 = call i1 @fx_yield_catch(i64 %p)
         |  %miss0 = call i1 @fx_yield_catch(i64 0)
         |  %k = call ptr @fx_yield_take()
         |  %samek = icmp eq ptr %k, %node2
         |  %cl = call ptr @fx_yield_clause()
         |  %samecl = icmp eq ptr %cl, %clause
         |  %y1 = call i1 @fx_yielding()
         |  %u1 = call i1 @fx_unwinding()
         |  %after = call i1 @fx_yield_catch(i64 %p)
         |  call void @fx_dup(ptr %k)
         |  call void @fx_drop_moved(ptr %k, i32 0)
         |  call void @fx_drop_moved(ptr %k, i32 0)
         |  call void @fx_drop(ptr %cl)""".stripMargin + "\n" +
        check(1, "%y0") + check(2, "%u0") + check(3, "%hit") + check(4, "%miss", negate = true) +
        check(5, "%null0") + check(6, "%same1") + check(7, "%same2") + check(8, "%hit2") +
        check(9, "%miss0", negate = true) + check(10, "%samek") + check(11, "%samecl") +
        check(12, "%y1", negate = true) + check(13, "%u1", negate = true) + check(14, "%after", negate = true)
    )
    val (code, _, err) = run("lifecycle", ir, checks = true, stats = true)
    assertEquals(code, 0, err)
    val counts = Native.counters(err)
    assertEquals((counts.get("allocs"), counts.get("frees")), (Some(4L), Some(4L)), err)
    assert(counts.get("dups").exists(_ > 0), err)
    assert(counts.get("drops").exists(_ > 0), err)

  private def negative(name: String, body: String, why: String): Unit =
    val ir = program(body)
    val (code, _, err) = run(name, ir, checks = true, stats = true)
    assertEquals(code, 103, err)
    assert(err.contains(why), err)

  List(
    (
      "start-twice",
      """|  %p = call i64 @fx_prompt_next()
         |  %c1 = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  %c2 = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_yield_start(i64 %p, ptr %c1)
         |  call void @fx_yield_start(i64 %p, ptr %c2)""".stripMargin,
      "a yield is already underway"
    ),
    (
      "start-zero",
      """|  %c = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_yield_start(i64 0, ptr %c)""".stripMargin,
      "a yield prompt is zero"
    ),
    (
      "start-null",
      """|  %p = call i64 @fx_prompt_next()
         |  call void @fx_yield_start(i64 %p, ptr null)""".stripMargin,
      "a yield clause is null"
    ),
    (
      "take-not-yielding",
      "  %k = call ptr @fx_yield_take()",
      "a yield continuation was taken while not yielding"
    ),
    (
      "put-not-yielding",
      """|  %f = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_yield_put(ptr %f)""".stripMargin,
      "a yield continuation was put while not yielding"
    ),
    (
      "put-twice",
      """|  %p = call i64 @fx_prompt_next()
         |  %c = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_yield_start(i64 %p, ptr %c)
         |  %f1 = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  %f2 = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_yield_put(ptr %f1)
         |  call void @fx_yield_put(ptr %f2)""".stripMargin,
      "a yield continuation was put twice"
    ),
    (
      "put-null",
      """|  %p = call i64 @fx_prompt_next()
         |  %c = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_yield_start(i64 %p, ptr %c)
         |  call void @fx_yield_put(ptr null)""".stripMargin,
      "a yield continuation frame is null"
    ),
    (
      "clause-not-yielding",
      "  %c = call ptr @fx_yield_clause()",
      "a yield clause was taken while not yielding"
    ),
    (
      "clause-with-k",
      """|  %p = call i64 @fx_prompt_next()
         |  %c = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_yield_start(i64 %p, ptr %c)
         |  %f = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_yield_put(ptr %f)
         |  %cl = call ptr @fx_yield_clause()""".stripMargin,
      "a yield clause was taken while continuation cells remain"
    ),
    (
      "clause-null",
      """|  %p = call i64 @fx_prompt_next()
         |  call void @fx_yield_start(i64 %p, ptr null)
         |  %k = call ptr @fx_yield_take()
         |  %cl = call ptr @fx_yield_clause()""".stripMargin,
      "a yield clause is null"
    )
  ).foreach { (name, body, why) =>
    test(s"a checked build stops on $why"):
      negative(name, body, why)
  }

  test("fx_ev_snapshot is NULL with no entries and fx_ev_restore(NULL) leaves the depth as it is"):
    val ir = program(
      """|  %saved = call i64 @fx_ev_depth()
         |  %snap = call ptr @fx_ev_snapshot(i64 %saved)
         |  %empty = icmp eq ptr %snap, null
         |  %restored = call i64 @fx_ev_restore(ptr %snap)
         |  %depth = call i64 @fx_ev_depth()
         |  %same = icmp eq i64 %restored, %depth""".stripMargin + "\n" + check(1, "%empty") + check(2, "%same")
    )
    val (code, _, err) = run("ev-empty", ir, checks = true, stats = true)
    assertEquals(code, 0, err)
    assertEquals((Native.counters(err).get("allocs"), Native.counters(err).get("frees")), (Some(0L), Some(0L)), err)

  /** An `fx_ev_enter` inside the subject narrowed the current handlers without adding an entry; the snapshot
    * must still restore that narrowing after the outer entries and a new base are reached.
    */
  test("a snapshot preserves a narrowed current handler when no entry was added"):
    val ir = program(
      """|  %a = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_ev_put(i64 10, i64 1, ptr %a, i64 0)
         |  %x = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_ev_put(i64 10, i64 1, ptr %x, i64 1)
         |  %saved = call i64 @fx_ev_enter(i64 2)
         |  %inner = call i64 @fx_ev_enter(i64 1)
         |  %snap = call ptr @fx_ev_snapshot(i64 %saved)
         |  %nonnull = icmp ne ptr %snap, null
         |  call void @fx_ev_leave(i64 %saved)
         |  %d = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_ev_put(i64 40, i64 4, ptr %d, i64 2)
         |  %s1 = call i64 @fx_ev_restore(ptr %snap)
         |  %g = call ptr @fx_ev_get(i64 10, i64 1)
         |  %g.ok = icmp eq ptr %g, %a
         |  call void @fx_drop(ptr %g)
         |  call void @fx_ev_leave(i64 %s1)
         |  call void @fx_drop(ptr %snap)
         |  call void @fx_ev_leave(i64 0)""".stripMargin + "\n" +
        check(1, "%nonnull") + check(2, "%g.ok")
    )
    val (code, _, err) = run("ev-narrowed", ir, checks = true, stats = true)
    assertEquals(code, 0, err)
    val counts = Native.counters(err)
    assertEquals((counts.get("allocs"), counts.get("frees")), (Some(4L), Some(4L)), err)

  /** An inner handler entry's next and rest links name an outer entry before the skipped current one; the
    * snapshot must carry that outer entry so restoring sees it and not the skipped handler.
    */
  test("a snapshot includes outer entries its links name instead of a skipped handler"):
    val ir = program(
      """|  %a = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_ev_put(i64 10, i64 1, ptr %a, i64 0)
         |  %x = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_ev_put(i64 10, i64 1, ptr %x, i64 1)
         |  %saved = call i64 @fx_ev_enter(i64 1)
         |  %b = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_ev_put(i64 20, i64 2, ptr %b, i64 1)
         |  %snap = call ptr @fx_ev_snapshot(i64 %saved)
         |  %nonnull = icmp ne ptr %snap, null
         |  call void @fx_ev_leave(i64 %saved)
         |  %d = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_ev_put(i64 40, i64 4, ptr %d, i64 2)
         |  %s1 = call i64 @fx_ev_restore(ptr %snap)
         |  %ga = call ptr @fx_ev_get(i64 10, i64 1)
         |  %ga.ok = icmp eq ptr %ga, %a
         |  call void @fx_drop(ptr %ga)
         |  %gb = call ptr @fx_ev_get(i64 20, i64 2)
         |  %gb.ok = icmp eq ptr %gb, %b
         |  call void @fx_drop(ptr %gb)
         |  %rb = call i64 @fx_ev_rest(i64 100, i64 20, i64 2)
         |  %rb.ok = icmp eq i64 %rb, 4
         |  call void @fx_ev_leave(i64 %s1)
         |  call void @fx_drop(ptr %snap)
         |  call void @fx_ev_leave(i64 0)""".stripMargin + "\n" +
        check(1, "%nonnull") + check(2, "%ga.ok") + check(3, "%gb.ok") + check(4, "%rb.ok")
    )
    val (code, _, err) = run("ev-outer-links", ir, checks = true, stats = true)
    assertEquals(code, 0, err)
    val counts = Native.counters(err)
    assertEquals((counts.get("allocs"), counts.get("frees")), (Some(6L), Some(6L)), err)

  /** An outer handler A, then the subject's B and C, snapshotted at a depth with base 1; after leaving the
    * subject the outer handler D moves the base to 2. Restoring twice must rebuild B and C with their next
    * and rest links shifted, B's outer links pointing at D, and C's inner link pointing at B, with no leaks.
    */
  test("a handler snapshot restores repeatedly at a moved base with the same clauses, links and no leaks"):
    val ir = program(
      """|  %a = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_ev_put(i64 10, i64 1, ptr %a, i64 0)
         |  %saved = call i64 @fx_ev_enter(i64 1)
         |  %b = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_ev_put(i64 20, i64 2, ptr %b, i64 1)
         |  %c = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_ev_put(i64 30, i64 3, ptr %c, i64 2)
         |  %snap = call ptr @fx_ev_snapshot(i64 %saved)
         |  %nonnull = icmp ne ptr %snap, null
         |  call void @fx_dup(ptr %snap)
         |  call void @fx_ev_leave(i64 %saved)
         |  %d = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_ev_put(i64 40, i64 4, ptr %d, i64 1)
         |  %s1 = call i64 @fx_ev_restore(ptr %snap)
         |  %now1 = call i64 @fx_ev_now()
         |  %now1.ok = icmp eq i64 %now1, 4
         |  %gb = call ptr @fx_ev_get(i64 20, i64 2)
         |  %gb.ok = icmp eq ptr %gb, %b
         |  call void @fx_drop(ptr %gb)
         |  %rb = call i64 @fx_ev_rest(i64 100, i64 20, i64 2)
         |  %rb.ok = icmp eq i64 %rb, 2
         |  %gc = call ptr @fx_ev_get(i64 30, i64 3)
         |  %gc.ok = icmp eq ptr %gc, %c
         |  call void @fx_drop(ptr %gc)
         |  %rc = call i64 @fx_ev_rest(i64 100, i64 30, i64 3)
         |  %rc.ok = icmp eq i64 %rc, 3
         |  %clamp = call i64 @fx_ev_rest(i64 1, i64 30, i64 3)
         |  %clamp.ok = icmp eq i64 %clamp, 1
         |  %gd = call ptr @fx_ev_get(i64 40, i64 4)
         |  %gd.ok = icmp eq ptr %gd, %d
         |  call void @fx_drop(ptr %gd)
         |  call void @fx_ev_leave(i64 %s1)
         |  %nowback = call i64 @fx_ev_now()
         |  %nowback.ok = icmp eq i64 %nowback, 2
         |  %s2 = call i64 @fx_ev_restore(ptr %snap)
         |  %gb2 = call ptr @fx_ev_get(i64 20, i64 2)
         |  %gb2.ok = icmp eq ptr %gb2, %b
         |  call void @fx_drop(ptr %gb2)
         |  %gc2 = call ptr @fx_ev_get(i64 30, i64 3)
         |  %gc2.ok = icmp eq ptr %gc2, %c
         |  call void @fx_drop(ptr %gc2)
         |  %rc2 = call i64 @fx_ev_rest(i64 100, i64 30, i64 3)
         |  %rc2.ok = icmp eq i64 %rc2, 3
         |  call void @fx_ev_leave(i64 %s2)
         |  call void @fx_drop(ptr %snap)
         |  call void @fx_drop(ptr %snap)
         |  call void @fx_ev_leave(i64 0)""".stripMargin + "\n" +
        check(1, "%nonnull") + check(2, "%now1.ok") + check(3, "%gb.ok") + check(4, "%rb.ok") +
        check(5, "%gc.ok") + check(6, "%rc.ok") + check(7, "%clamp.ok") + check(8, "%gd.ok") +
        check(9, "%nowback.ok") + check(10, "%gb2.ok") + check(11, "%gc2.ok") + check(12, "%rc2.ok")
    )
    val (code, _, err) = run("ev-snapshot", ir, checks = true, stats = true)
    assertEquals(code, 0, err)
    val counts = Native.counters(err)
    assertEquals((counts.get("allocs"), counts.get("frees")), (Some(6L), Some(6L)), err)
    assert(counts.get("dups").exists(_ > 0), err)
    assert(counts.get("drops").exists(_ > 0), err)
