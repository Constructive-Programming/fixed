package fixed.backend

import java.nio.file.Path

/** The runtime's suppressed failures (`docs/plans/resource-ownership.md`, failure precedence and suppression), driven by
  * hand-written LLVM IR, in the checked and the plain build: the first failure wins, every later failure a cleanup lets
  * escape is kept on it in occurrence order (nested cleanups too), a caught failure's suppressed ones are read
  * through the clause's access path and released at the clause's end or at the next catch below a clause an abort
  * left; a heap payload is released through its witness, immediate bits, a `Decode` offset and an arithmetic
  * failure never are.
  */
class SuppressedFailureRuntimeSuite extends munit.FunSuite:

  private val dir = Path.of("target", "runtime-tests", "SuppressedFailureRuntimeSuite")

  private val declarations =
    """|declare ptr @fx_alloc(i32, i32, i64)
       |declare void @fx_drop(ptr)
       |declare void @fx_abort(i64, ptr, ptr)
       |declare void @fx_abort_arith(i64, i32, ptr)
       |declare void @fx_abort_decode(i64, i64)
       |declare i1 @fx_aborting()
       |declare void @fx_abort_suspend()
       |declare void @fx_abort_resume()
       |declare i64 @fx_abort_caught_depth()
       |declare i1 @fx_abort_catch(i64, i64)
       |declare void @fx_abort_caught_end(i64)
       |declare ptr @fx_abort_payload()
       |declare i64 @fx_abort_suppressed_count()
       |declare i64 @fx_abort_suppressed_effect(i64)
       |declare ptr @fx_abort_suppressed_payload(i64)
       |declare ptr @fx_abort_suppressed_witness(i64)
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

  private def cell(x: String) = s"  %$x = call ptr @fx_alloc(i32 1, i32 0, i64 8)\n"
  private def abort(effect: Int, payload: String, witness: String = "@fx_w_ref") =
    s"  call void @fx_abort(i64 $effect, ptr $payload, ptr $witness)\n"
  private def cleanup(raise: String) = s"  call void @fx_abort_suspend()\n$raise  call void @fx_abort_resume()\n"
  private def expect(call: String, want: String, n: Int) =
    s"  %e.$n = $call\n  call void @expect(i64 %e.$n, i64 $want)\n"
  private def effectAt(i: Int, want: Int) =
    expect(s"call i64 @fx_abort_suppressed_effect(i64 $i)", want.toString, 100 + i)
  private def count(want: Int, n: Int) = expect("call i64 @fx_abort_suppressed_count()", want.toString, n)

  /** Immediate bits that would crash if released as a reference. */
  private val bits = "inttoptr (i64 4919 to ptr)"

  test("later cleanup failures stay on the pending one in occurrence order, nested ones included, and are released"):
    val body =
      cell("a") + abort(1, "%a") +
        cleanup(cell("b") + abort(2, "%b")) +
        cleanup(abort(3, bits, "@fx_w_imm8")) +
        cleanup("  call void @fx_abort_decode(i64 4, i64 7)\n") +
        cleanup(cell("c") + abort(5, "%c") + cleanup(cell("d") + abort(6, "%d"))) +
        cleanup("  call void @fx_abort_arith(i64 7, i32 0, ptr null)\n") +
        cleanup("") +
        "  %depth = call i64 @fx_abort_caught_depth()\n" +
        expect("call i64 @fx_abort_caught_depth()", "0", 1) +
        "  %other = call i1 @fx_abort_catch(i64 9, i64 %depth)\n  %no = xor i1 %other, true\n  call void @check(i1 %no)\n" +
        "  %caught = call i1 @fx_abort_catch(i64 1, i64 %depth)\n  call void @check(i1 %caught)\n" +
        count(6, 2) + List(2, 3, 4, 5, 6, 7).zipWithIndex.map((e, i) => effectAt(i, e)).mkString +
        "  %p0 = call ptr @fx_abort_suppressed_payload(i64 0)\n  %same = icmp eq ptr %p0, %b\n  call void @check(i1 %same)\n" +
        "  %w1 = call ptr @fx_abort_suppressed_witness(i64 1)\n  %imm = icmp eq ptr %w1, @fx_w_imm8\n" +
        "  call void @check(i1 %imm)\n" +
        "  %p2 = call ptr @fx_abort_suppressed_payload(i64 2)\n  %off = icmp eq ptr %p2, inttoptr (i64 7 to ptr)\n" +
        "  call void @check(i1 %off)\n" +
        /** a nested clause sees its own collection; after it ends the outer one is back */
        "  %inner = call i64 @fx_abort_caught_depth()\n" + cell("e") + abort(8, "%e") +
        "  %c8 = call i1 @fx_abort_catch(i64 8, i64 %inner)\n  call void @check(i1 %c8)\n" + count(0, 3) +
        "  call void @fx_abort_caught_end(i64 %inner)\n" + count(6, 4) +
        /** the clause takes the primary payload; the end releases the rest */
        "  %pa = call ptr @fx_abort_payload()\n  %isa = icmp eq ptr %pa, %a\n  call void @check(i1 %isa)\n" +
        "  call void @fx_drop(ptr %pa)\n  call void @fx_abort_caught_end(i64 %depth)\n" + count(0, 5)
    run("suppressed_order", body)

  test("with nothing pending a cleanup failure becomes primary; an untaken payload is released at the clause end"):
    val body =
      cleanup(cell("f") + abort(8, "%f")) +
        cleanup(cell("g") + abort(9, "%g")) +
        "  %c = call i1 @fx_abort_catch(i64 8, i64 0)\n  call void @check(i1 %c)\n" + count(1, 1) + effectAt(0, 9) +
        "  call void @fx_abort_caught_end(i64 0)\n"
    run("suppressed_primary", body)

  test("a clause left by an abort keeps its failure until the next catch below it, which releases it"):
    val body =
      cell("h") + abort(10, "%h") + cleanup(cell("s") + abort(12, "%s")) +
        "  %c10 = call i1 @fx_abort_catch(i64 10, i64 0)\n  call void @check(i1 %c10)\n" + count(1, 1) +
        cell("i") + abort(11, "%i") +
        expect("call i64 @fx_abort_caught_depth()", "1", 2) +
        "  %c11 = call i1 @fx_abort_catch(i64 11, i64 0)\n  call void @check(i1 %c11)\n" +
        expect("call i64 @fx_abort_caught_depth()", "1", 3) + count(0, 4) +
        "  call void @fx_abort_caught_end(i64 0)\n" +
        /** an immediate payload nobody takes is not released as a reference */
        abort(13, bits, "@fx_w_imm8") + "  %c13 = call i1 @fx_abort_catch(i64 13, i64 0)\n" +
        "  call void @fx_abort_caught_end(i64 0)\n"
    run("suppressed_stale", body)
