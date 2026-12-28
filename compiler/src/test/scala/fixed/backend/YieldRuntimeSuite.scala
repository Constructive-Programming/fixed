package fixed.backend

import java.nio.file.Path

/** The runtime primitives for multi-shot yield-bubbling (`fixed_rt.c` and `fixed_rt_gpu.cpp`): prompt ids,
  * the yield state machine, and persistent snapshots of the current handlers (Rule E7.8).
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
       |declare ptr @fx_yield_take()
       |declare void @fx_yield_put(ptr)
       |declare i1 @fx_yield_catch(i64)
       |declare ptr @fx_yield_clause()
       |declare ptr @fx_ev_now()
       |declare ptr @fx_ev_enter(ptr)
       |declare void @fx_ev_put(i64, i64, ptr, ptr)
       |declare void @fx_ev_leave(ptr)
       |declare ptr @fx_ev_get(i64, i64)
       |declare ptr @fx_ev_rest(ptr, i64, i64)
       |declare ptr @fx_ev_snapshot()
       |declare ptr @fx_ev_restore(ptr)
       |declare ptr @fx_kframe_mark()
       |declare ptr @fx_kframe_alloc(i32, i32, i64)
       |declare void @fx_kframe_reset(ptr)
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

  private def run(name: String, ir: String): (Int, String, String) =
    val exe = Backend.ship(ir, dir.resolve(name), checks = true, stats = true).fold(d => fail(d.message), identity)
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
    val (code, _, err) = run("prompts", ir)
    assertEquals(code, 0, err)

  test("a stats-only run does not report an unreset fx_kframe as freed"):
    val ir = program(
      """|  %mark = call ptr @fx_kframe_mark()
         |  %frame = call ptr @fx_kframe_alloc(i32 1, i32 0, i64 8)
         |  %ok.null = icmp ne ptr %frame, null""".stripMargin + "\n" + check(1, "%ok.null")
    )
    val exe = Backend
      .ship(ir, dir.resolve("kframe-leak-stats"), checks = false, stats = true)
      .fold(d => fail(d.message), identity)
    val (code, _, err) = Native.run(exe)
    assertEquals(code, 0, err)
    val counts = Native.counters(err)
    assertEquals(counts.get("frame_allocs"), Some(1L), err)
    assertEquals(counts.get("frame_frees"), Some(0L), err)

  test("a full yield lifecycle builds and drops the continuation chain with no leaks"):
    val ir = program(
      """|  %clause = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  %p = call i64 @fx_prompt_next()
         |  %other = add i64 %p, 1
         |  call void @fx_yield_start(i64 %p, ptr %clause)
         |  %y0 = call i1 @fx_yielding()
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
         |  %after = call i1 @fx_yield_catch(i64 %p)
         |  call void @fx_dup(ptr %k)
         |  call void @fx_drop_moved(ptr %k, i32 0)
         |  call void @fx_drop_moved(ptr %k, i32 0)
         |  call void @fx_drop(ptr %cl)""".stripMargin + "\n" +
        check(1, "%y0") + check(2, "%hit") + check(3, "%miss", negate = true) +
        check(4, "%null0") + check(5, "%same1") + check(6, "%same2") + check(7, "%hit2") +
        check(8, "%miss0", negate = true) + check(9, "%samek") + check(10, "%samecl") +
        check(11, "%y1", negate = true) + check(12, "%after", negate = true)
    )
    val (code, _, err) = run("lifecycle", ir)
    assertEquals(code, 0, err)
    val counts = Native.counters(err)
    assertEquals((counts.get("allocs"), counts.get("frees")), (Some(4L), Some(4L)), err)
    assert(counts.get("dups").exists(_ > 0), err)
    assert(counts.get("drops").exists(_ > 0), err)

  private def negative(name: String, body: String, why: String): Unit =
    val ir = program(body)
    val (code, _, err) = run(name, ir)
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

  test("fx_ev_snapshot is NULL with no entries and fx_ev_restore(NULL) leaves the handlers empty"):
    val ir = program(
      """|  %snap = call ptr @fx_ev_snapshot()
         |  %empty = icmp eq ptr %snap, null
         |  %saved = call ptr @fx_ev_restore(ptr %snap)
         |  %saved0 = icmp eq ptr %saved, null
         |  %now = call ptr @fx_ev_now()
         |  %now0 = icmp eq ptr %now, null""".stripMargin + "\n" +
        check(1, "%empty") + check(2, "%saved0") + check(3, "%now0")
    )
    val (code, _, err) = run("ev-empty", ir)
    assertEquals(code, 0, err)
    assertEquals((Native.counters(err).get("allocs"), Native.counters(err).get("frees")), (Some(0L), Some(0L)), err)

  test("a persistent snapshot restores the same handler chain repeatedly with no leaks"):
    val ir = program(
      """|  %a = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_ev_put(i64 10, i64 1, ptr %a, ptr null)
         |  %snap = call ptr @fx_ev_snapshot()
         |  %nonnull = icmp ne ptr %snap, null
         |  %d = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_ev_put(i64 40, i64 4, ptr %d, ptr null)
         |  %saved1 = call ptr @fx_ev_restore(ptr %snap)
         |  %ga = call ptr @fx_ev_get(i64 10, i64 1)
         |  %ga.ok = icmp eq ptr %ga, %a
         |  call void @fx_drop(ptr %ga)
         |  call void @fx_ev_leave(ptr %saved1)
         |  %saved2 = call ptr @fx_ev_restore(ptr %snap)
         |  %ga2 = call ptr @fx_ev_get(i64 10, i64 1)
         |  %ga2.ok = icmp eq ptr %ga2, %a
         |  call void @fx_drop(ptr %ga2)
         |  call void @fx_ev_leave(ptr %saved2)
         |  call void @fx_drop(ptr %snap)
         |  call void @fx_ev_leave(ptr null)""".stripMargin + "\n" +
        check(1, "%nonnull") + check(2, "%ga.ok") + check(3, "%ga2.ok")
    )
    val (code, _, err) = run("ev-snapshot", ir)
    assertEquals(code, 0, err)
    val counts = Native.counters(err)
    assertEquals((counts.get("allocs"), counts.get("frees")), (Some(4L), Some(4L)), err)
    assert(counts.get("dups").exists(_ > 0), err)
    assert(counts.get("drops").exists(_ > 0), err)

  test("fx_ev_rest returns the older of the known handlers and the rest link"):
    val ir = program(
      """|  %a = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_ev_put(i64 10, i64 1, ptr %a, ptr null)
         |  %base = call ptr @fx_ev_now()
         |  %b = call ptr @fx_alloc(i32 0, i32 0, i64 8)
         |  call void @fx_ev_put(i64 20, i64 2, ptr %b, ptr %base)
         |  %now = call ptr @fx_ev_now()
         |  %rest = call ptr @fx_ev_rest(ptr %now, i64 20, i64 2)
         |  %rest.ok = icmp eq ptr %rest, %base
         |  call void @fx_drop(ptr %rest)
         |  %known = call ptr @fx_ev_rest(ptr %base, i64 20, i64 2)
         |  %known.ok = icmp eq ptr %known, %base
         |  call void @fx_drop(ptr %known)
         |  call void @fx_drop(ptr %now)
         |  call void @fx_drop(ptr %base)
         |  call void @fx_ev_leave(ptr null)""".stripMargin + "\n" +
        check(1, "%rest.ok") + check(2, "%known.ok")
    )
    val (code, _, err) = run("ev-rest", ir)
    assertEquals(code, 0, err)
    val counts = Native.counters(err)
    assertEquals((counts.get("allocs"), counts.get("frees")), (Some(4L), Some(4L)), err)
