package fixed.backend

import java.nio.file.Path

/** The runtime's effect instance tags (`spec/effects.md` Rule E4.2; `Handlers.instanceId`), driven by hand-written
  * LLVM IR: an effect id holds the effect's symbol in its low 32 bits and the instance's tag in the high 32. An
  * untagged catch takes every instance of its effect; a tagged catch takes its own instance only, and ends the program
  * (status 104) on an untagged failure of its effect; a suppressed failure keeps its tag.
  */
class EffectInstanceRuntimeSuite extends munit.FunSuite:

  private val dir = Path.of("target", "runtime-tests", "EffectInstanceRuntimeSuite")

  private val declarations =
    """|declare ptr @fx_alloc(i32, i32, i64)
       |declare void @fx_drop(ptr)
       |declare void @fx_abort(i64, i64, ptr)
       |declare i1 @fx_aborting()
       |declare ptr @fx_abort_suspend()
       |declare void @fx_abort_resume(ptr)
       |declare i1 @fx_abort_catch(i64)
       |declare void @fx_abort_caught_end()
       |declare ptr @fx_abort_suppressed()
       |declare i64 @fx_suppressed_effect(ptr)
       |@fx_w_ref = external constant { i64, ptr, ptr, ptr, i64, ptr }
       |declare void @abort()
       |
       |define internal void @check(i1 %ok) {
       |  br i1 %ok, label %fine, label %bad
       |bad:
       |  call void @abort()
       |  unreachable
       |fine:
       |  ret void
       |}
       |""".stripMargin

  private def program(body: String) =
    s"""|$declarations
        |define i8 @"fx_u_main"() {
        |entry:
        |$body
        |  %pending = call i1 @fx_aborting()
        |  %none = xor i1 %pending, true
        |  call void @check(i1 %none)
        |  ret i8 0
        |}
        |""".stripMargin

  /** Exit code and standard error of `body` in the checked and the plain build; with exit 0, no leak. */
  private def run(name: String, body: String, code: Int = 0): Unit =
    List(false, true).foreach { checks =>
      val exe = Backend.ship(program(body), dir.resolve(s"$name-$checks"), checks, stats = true)
        .fold(d => fail(d.message), identity)
      val (got, _, err) = Native.run(exe)
      assertEquals(got, code, s"checks=$checks: $err")
      if code == 0 then
        val counts = Native.counters(err)
        assertEquals(counts.get("allocs"), counts.get("frees"), s"checks=$checks: leak: $err")
      else assert(err.contains("effect instance is not known"), err)
    }

  /** Effect 5 at tag 1 and at tag 2. */
  private val (tag1, tag2) = ((1L << 32) | 5, (2L << 32) | 5)

  private def abort(x: String, effect: Long) =
    s"  %$x = call ptr @fx_alloc(i32 1, i32 0, i64 8)\n" +
      s"  %$x.i = ptrtoint ptr %$x to i64\n  call void @fx_abort(i64 $effect, i64 %$x.i, ptr @fx_w_ref)\n"
  private def catches(n: String, effect: Long, yes: Boolean) =
    s"  %$n = call i1 @fx_abort_catch(i64 $effect)\n" +
      (if yes then s"  call void @check(i1 %$n)\n" else s"  %$n.no = xor i1 %$n, true\n  call void @check(i1 %$n.no)\n")
  private val end = "  call void @fx_abort_caught_end()\n"

  test(
    "a tagged catch skips another instance and another effect; an untagged one takes any instance; suppressed keep the tag"
  ):
    val body =
      abort("a", tag1) +
        "  %kept = call ptr @fx_abort_suspend()\n" + abort("b", tag2) + "  call void @fx_abort_resume(ptr %kept)\n" +
        catches("c1", tag2, yes = false) + catches("c2", (1L << 32) | 6, yes = false) +
        catches("c3", tag1, yes = true) +
        "  %s = call ptr @fx_abort_suppressed()\n  %e = call i64 @fx_suppressed_effect(ptr %s)\n" +
        s"  %e2 = icmp eq i64 %e, $tag2\n  call void @check(i1 %e2)\n  call void @fx_drop(ptr %s)\n" + end +
        abort("f", tag2) + catches("c4", 5, yes = true) + end
    run("instance_tags", body)

  test("a tagged catch ends the program on an untagged failure of its effect (104), not on another effect's"):
    run("instance_other", abort("a", 6) + catches("c1", tag1, yes = false) + catches("c2", 6, yes = true) + end)
    run("instance_unknown", abort("a", 5) + catches("c1", tag1, yes = false), 104)
