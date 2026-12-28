package fixed.backend

import java.nio.file.Path

/** The runtime's suppressed failures (`docs/plans/resource-ownership.md`, failure precedence and suppression), driven by
  * hand-written LLVM IR, in the checked and the plain build: the first failure wins, every later failure a cleanup lets
  * escape is kept on it in occurrence order (nested cleanups too), and a clause reads those of the failure it caught,
  * the last first; ending the failure releases what the clause did not take: a heap payload, never immediate bits, a
  * `Decode` offset or the position of an arithmetic failure.
  */
class SuppressedFailureRuntimeSuite extends munit.FunSuite:

  private val dir = Path.of("target", "runtime-tests", "SuppressedFailureRuntimeSuite")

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

  /** Exit code and counters of `body` in the checked or the plain build; a failed check is exit 134 (`abort`). */
  private def run(name: String, body: String): Unit =
    List(false, true).foreach { checks =>
      val exe = Backend.ship(program(body), dir.resolve(s"$name-$checks"), checks, stats = true)
        .fold(d => fail(d.message), identity)
      val (code, _, err) = Native.run(exe)
      assertEquals(code, 0, s"checks=$checks: $err")
      val counts = Native.counters(err)
      assert(counts.get("allocs").exists(_ > 0), err)
      assertEquals(counts.get("allocs"), counts.get("frees"), s"checks=$checks: leak: $err")
    }

  /** Cell `%x.p`, and its address as the bits `%x`. */
  private def cell(x: String) =
    s"  %$x.p = call ptr @fx_alloc(i32 1, i32 0, i64 8)\n  %$x = ptrtoint ptr %$x.p to i64\n"
  private def abort(effect: Int, payload: String, witness: String = "@fx_w_ref") =
    s"  call void @fx_abort(i64 $effect, i64 $payload, ptr $witness)\n"
  private val ids = Iterator.from(1)
  private def cleanup(raise: String) =
    val kept = s"kept.${ids.next()}"
    s"  %$kept = call ptr @fx_abort_suspend()\n$raise  call void @fx_abort_resume(ptr %$kept)\n"
  private def check(value: String, want: Boolean = true) =
    val ok = s"ok.${ids.next()}"
    s"  %$ok = icmp eq i1 $value, $want\n  call void @check(i1 %$ok)\n"
  private def catches(effect: Int, want: Boolean = true) =
    val c = s"catch.${ids.next()}"
    s"  %$c = call i1 @fx_abort_catch(i64 $effect)\n" + check(s"%$c", want)
  private val end = "  call void @fx_abort_caught_end()\n"

  /** Check that the failures suppressed on the caught one, taken from it, have the effects `want`, the last first, with
    * the payloads `payload` gives, and release them.
    */
  private def suppressed(want: List[Int], payload: Map[Int, String] = Map.empty) =
    val n = ids.next()
    val steps = want.zipWithIndex.map { (effect, i) =>
      val f = s"%f.$n.$i"
      s"  %any.$n.$i = call i1 @fx_suppressed_any(ptr $f)\n" + check(s"%any.$n.$i") +
        s"  %e.$n.$i = call i64 @fx_suppressed_effect(ptr $f)\n  call void @expect(i64 %e.$n.$i, i64 $effect)\n" +
        payload.get(effect).fold("") { p =>
          s"  %p.$n.$i = call i64 @fx_suppressed_payload(ptr $f)\n  %same.$n.$i = icmp eq i64 %p.$n.$i, $p\n" +
            check(s"%same.$n.$i") + (if p.startsWith("%") then s"  call void @fx_drop(ptr $p.p)\n" else "")
        } +
        s"  %f.$n.${i + 1} = call ptr @fx_suppressed_next(ptr $f)\n  call void @fx_drop(ptr $f)\n"
    }
    val last = want.size
    s"  %f.$n.0 = call ptr @fx_abort_suppressed()\n" + steps.mkString +
      s"  %any.$n.$last = call i1 @fx_suppressed_any(ptr %f.$n.$last)\n" + check(s"%any.$n.$last", want = false)

  /** Immediate bits that would crash if released as a reference. */
  private val bits = "4919"

  test("later cleanup failures stay on the pending one in occurrence order, nested ones included, and are released"):
    val body =
      cell("a") + abort(1, "%a") +
        cleanup(cell("b") + abort(2, "%b")) +
        cleanup(abort(3, bits, "@fx_w_imm8")) +
        cleanup("  call void @fx_abort_decode(i64 4, i64 7)\n") +
        cleanup(cell("c") + abort(5, "%c") + cleanup(cell("d") + abort(6, "%d"))) +
        cleanup("  call void @fx_abort_arith(i64 7, i32 0, ptr null)\n") +
        cleanup("") +
        catches(9, want = false) + catches(1) +
        suppressed(List(7, 6, 5, 4, 3, 2), Map(2 -> "%b", 3 -> bits, 4 -> "7", 6 -> "%d")) +
        "  %pa = call i64 @fx_abort_payload()\n  %isa = icmp eq i64 %pa, %a\n" + check("%isa") + end +
        "  call void @fx_drop(ptr %a.p)\n"
    run("suppressed_order", body)

  test("with nothing pending a cleanup failure becomes primary; ending it releases what the clause did not take"):
    val raised = cleanup(cell("f") + abort(8, "%f")) + cleanup(cell("g") + abort(9, "%g")) + catches(8)
    run("suppressed_primary", raised + end)
    run("suppressed_taken", raised + suppressed(List(9)) + end)

  test("immediate bits that nobody takes are not released as a reference"):
    run(
      "suppressed_bits",
      cell("h") + "  call void @fx_drop(ptr %h.p)\n" + abort(13, bits, "@fx_w_imm8") + catches(13) + end
    )
