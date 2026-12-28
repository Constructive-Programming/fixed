package fixed.backend

import java.nio.file.Path

/** Programs in hand-written LLVM IR that drive the runtime's failures, built with and without the runtime's checks. */
trait FailureRuntime extends munit.FunSuite:

  private val dir = Path.of("target", "runtime-tests", getClass.getSimpleName)

  private val declarations =
    """|declare ptr @fx_alloc(i32, i32, i64)
       |declare void @fx_drop(ptr)
       |declare void @fx_abort(i64, i64, ptr)
       |declare void @fx_abort_arith(i64, i32, ptr)
       |declare void @fx_abort_decode(i64, i64)
       |declare i1 @fx_aborting()
       |declare ptr @fx_abort_suspend()
       |declare void @fx_abort_resume(ptr)
       |declare i1 @fx_abort_catch(i64)
       |declare void @fx_abort_caught_end()
       |declare i64 @fx_abort_payload()
       |declare ptr @fx_abort_suppressed()
       |declare i1 @fx_suppressed_any(ptr)
       |declare ptr @fx_suppressed_next(ptr)
       |declare i64 @fx_suppressed_effect(ptr)
       |declare i64 @fx_suppressed_payload(ptr)
       |@fx_w_ref = external constant { i64, ptr, ptr, ptr, i64, ptr }
       |@fx_w_imm8 = external constant { i64, ptr, ptr, ptr, i64, ptr }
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
       |
       |define internal void @expect(i64 %got, i64 %want) {
       |  %ok = icmp eq i64 %got, %want
       |  call void @check(i1 %ok)
       |  ret void
       |}
       |""".stripMargin

  /** `fx_u_main` running `body`, then checking that no abort is pending. */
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

  /** `body` exits with `code` in the checked and the plain build and says `says` on standard error; with exit 0 it frees
    * what it allocates. A failed check is exit 134 (`abort`).
    */
  protected def run(name: String, body: String, code: Int = 0, says: String = ""): Unit =
    List(false, true).foreach { checks =>
      val exe = Backend.ship(program(body), dir.resolve(s"$name-$checks"), checks, stats = true)
        .fold(d => fail(d.message), identity)
      val (got, _, err) = Native.run(exe)
      assertEquals(got, code, s"checks=$checks: $err")
      if code == 0 then
        val counts = Native.counters(err)
        assert(counts.get("allocs").exists(_ > 0), err)
        assertEquals(counts.get("allocs"), counts.get("frees"), s"checks=$checks: leak: $err")
      assert(err.contains(says), err)
    }

  /** Whether the runtime catches `effect` is `want`; `%c` names the answer. */
  protected def caught(c: String, effect: Long, want: Boolean): String =
    s"  %$c = call i1 @fx_abort_catch(i64 $effect)\n  %$c.ok = icmp eq i1 %$c, $want\n  call void @check(i1 %$c.ok)\n"

  protected val end = "  call void @fx_abort_caught_end()\n"
