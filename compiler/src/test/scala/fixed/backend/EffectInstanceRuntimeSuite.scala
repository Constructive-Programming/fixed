package fixed.backend

/** The runtime's effect instance tags (`spec/effects.md` Rule E4.2; `Handlers.instanceId`), driven by hand-written
  * LLVM IR: an effect id holds the effect's symbol in its low 32 bits and the instance's tag in the high 32. An
  * untagged catch takes every instance of its effect; a tagged catch takes its own instance only, and ends the program
  * (status 104) on an untagged failure of its effect; a suppressed failure keeps its tag.
  */
class EffectInstanceRuntimeSuite extends FailureRuntime:

  /** Effect 5 at tag 1 and at tag 2. */
  private val (tag1, tag2) = ((1L << 32) | 5, (2L << 32) | 5)

  private def abort(x: String, effect: Long) =
    s"  %$x = call ptr @fx_alloc(i32 1, i32 0, i64 8)\n" +
      s"  %$x.i = ptrtoint ptr %$x to i64\n  call void @fx_abort(i64 $effect, i64 %$x.i, ptr @fx_w_ref)\n"

  test(
    "a tagged catch skips another instance and another effect; an untagged one takes any instance; suppressed keep the tag"
  ):
    val body =
      abort("a", tag1) +
        "  %kept = call ptr @fx_abort_suspend()\n" + abort("b", tag2) + "  call void @fx_abort_resume(ptr %kept)\n" +
        caught("c1", tag2, false) + caught("c2", (1L << 32) | 6, false) +
        caught("c3", tag1, true) +
        "  %s = call ptr @fx_abort_suppressed()\n  %e = call i64 @fx_suppressed_effect(ptr %s)\n" +
        s"  %e2 = icmp eq i64 %e, $tag2\n  call void @check(i1 %e2)\n  call void @fx_drop(ptr %s)\n" + end +
        abort("f", tag2) + caught("c4", 5, true) + end
    run("instance_tags", body)

  test("a tagged catch ends the program on an untagged failure of its effect (104), not on another effect's"):
    run("instance_other", abort("a", 6) + caught("c1", tag1, false) + caught("c2", 6, true) + end)
    run("instance_unknown", abort("a", 5) + caught("c1", tag1, false), 104, "effect instance is not known")
