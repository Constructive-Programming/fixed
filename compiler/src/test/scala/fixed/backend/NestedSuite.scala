package fixed.backend

/** A nested function calls itself directly (`spec/compilation_model.md` §4.3, the owner's decision of 2026-12-16,
  * "1c: A"): capturing ones, counted and not, tail and not, also used as a value, and one nested in another that
  * calls it, run in both modes under the checked runtime with no leak; a tail self-call is a jump.
  */
class NestedSuite extends munit.FunSuite, EmitHarness:

  private val list =
    "use std.io.Console\n\ndata L:\n    E\n    C(h: u64, t: L)\n\nrec fn sum(xs: L) -> u64 with Overflow =\n    match xs:\n        L.E => 0\n        L.C(h, t) => h + sum(t)\n\n"
  private val main = "fn main() -> () with Console + Overflow =\n    let l = L.C(1, L.C(2, L.C(3, L.E)))\n"

  private def nested(fn: String, call: String) = list + fn + main + s"    Console.printLine(($call).show())\n"

  private val tailCounted =
    "fn tagAll(ys: L, z: L) -> L with Overflow =\n    rec fn go(xs: L, acc: L) -> L with Overflow =\n" +
      "        match xs:\n            L.E => acc\n            L.C(h, t) => go(t, L.C(h + sum(z), acc))\n    go(ys, L.E)\n\n"
  private val nonTailCounted = "fn addAll(ys: L, z: L) -> L =\n    rec fn go(xs: L) -> L =\n        match xs:\n" +
    "            L.E => z\n            L.C(h, t) => L.C(h, go(t))\n    go(ys)\n\n"
  private val tailScalar =
    "fn shift(ys: L, k: u64) -> L with Overflow =\n    rec fn go(xs: L, acc: L) -> L with Overflow =\n" +
      "        match xs:\n            L.E => acc\n            L.C(h, t) => go(t, L.C(h + k, acc))\n    go(ys, L.E)\n\n"
  private val nonTailScalar =
    "fn total(ys: L, k: u64) -> u64 with Overflow =\n    rec fn go(xs: L) -> u64 with Overflow =\n" +
      "        match xs:\n            L.E => k\n            L.C(h, t) => h + go(t)\n    go(ys)\n\n"
  private val asValue =
    "fn twice(ys: L, k: u64) -> u64 with Overflow =\n    rec fn go(xs: L) -> u64 with Overflow =\n" +
      "        match xs:\n            L.E => k\n            L.C(h, t) => h + go(t)\n    let f = go\n    f(ys) + go(ys)\n\n" +
      "fn mk(k: L) -> L -> u64 with Overflow =\n    rec fn go(xs: L) -> u64 with Overflow =\n        match xs:\n" +
      "            L.E => sum(k)\n            L.C(h, t) => h + go(t)\n    go\n\n"
  private val inner = "fn count(ys: L) -> u64 with Overflow =\n    rec fn outer(xs: L) -> u64 with Overflow =\n" +
    "        rec fn inner(zs: L) -> u64 with Overflow = outer(zs)\n        match xs:\n            L.E => 0\n" +
    "            L.C(h, t) => h + inner(t)\n    outer(ys)\n\n"

  test("self-recursive nested functions with captures run without a leak in both modes"):
    check("nested_tail_counted", nested(tailCounted, "sum(tagAll(l, L.C(1, L.E)))"), "9\n")
    check("nested_counted", nested(nonTailCounted, "sum(addAll(l, L.C(10, L.E)))"), "16\n")
    check("nested_tail_scalar", nested(tailScalar, "sum(shift(l, 5))"), "21\n")
    check("nested_scalar", nested(nonTailScalar, "total(l, 5)"), "11\n")
    check("nested_value", nested(asValue, "twice(l, 1) + mk(L.C(100, L.E))(l)"), "120\n")
    check("nested_inner", nested(inner, "count(l)"), "6\n")

  test(
    "a nested function's tail self-call is a jump in its code, which takes its captures and calls nothing of its own"
  ):
    modes.foreach { mode =>
      val defs = Native.definitions(ir("nested_jump", nested(tailScalar, "sum(shift(l, 5))"), mode))
      val (name, (_, body)) = defs.find(_._1.contains("lambda.")).getOrElse(fail(s"no nested function: ${defs.keys}"))
      assert(!defs.keys.exists(_.contains("@direct")), "it is only called, so no closure and no copy that takes one")
      assert(body.contains("br label %loop"), body)
      assert(!body.contains(s"call ptr $name"), body)
    }

  test("a nested variant pattern's excluded arms are never entered under the checked runtime"):
    val bx = "data Bx:\n    Bx(r: is Result of (ParseError, i8), l: L)\n\n" +
      "fn inside(b: Bx) -> L = match b:\n    Bx.Bx(Parsed.Ok(_), l) => l\n    Bx.Bx(Parsed.Err(_), l) => l\n\n"
    val call = "sum(inside(Bx.Bx(i8.parse(\"3\"), l))) + sum(inside(Bx.Bx(i8.parse(\"x\"), l)))"
    check("nested_excluded", nested(bx, call), "12\n")
