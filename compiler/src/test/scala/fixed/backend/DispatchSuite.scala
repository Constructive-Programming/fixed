package fixed.backend

/** Closures as data in a program ([[Dispatch]], `spec/memory_management.md` Rule PR5.6.a): what is left in Core.
  * `modes/closure_data.fixed` runs them.
  */
class DispatchSuite extends munit.FunSuite:

  private def analysed(decls: String, body: String, packaged: Boolean = false): Analysed =
    val u = Native.compiled(
      "<unit>",
      s"use std.io.Console\n\n$decls\nfn main() -> () with Console + Overflow =\n    Console.printLine(($body).show())\n"
    )
    Backend.analyse(if packaged then Native.packaged(u) else u).fold(ds => fail(s"$ds"), identity)

  /** For each function that calls one of the closures `main` can build, the closures' codes it branches between. */
  private def branches(a: Analysed): List[Set[String]] =
    a.fns.filter(f => Dispatch.calls(f.name)).map(f =>
      Core.lets(f.body).collect { case (_, Rhs.Call(code, _, false)) => Steps.origin(code).takeWhile(_ != '#') }.toSet
    )

  /** The closures built or called in what `main` reaches. */
  private def closures(a: Analysed): Int =
    val byName = a.fns.map(f => f.name -> f).toMap
    Core.reach(Set("main"), byName).toList.flatMap(byName.get).flatMap(f => Core.lets(f.body)).count {
      case (_, _: Rhs.Closure | _: Rhs.CallClosure) => true
      case _                                        => false
    }

  private val run = "fn run(fs: List of (u64 -> u64), x: u64) -> u64 = fs.fold(x, (v, f) -> f(v))\n"
  private val two = "run([(v) -> v % 7, (v) -> v / 3], 100)"

  test("a program has no closure left, a package keeps its own"):
    assertEquals(closures(analysed(run, two)), 0)
    assert(closures(analysed(run, two, packaged = true)) > 0)

  test("a call branches between the closures of its number and kinds of arguments"):
    val other = "fn apply(f: (u64, u64) -> u64, x: u64) -> u64 = f(x, x)\n" +
      "fn some(b: bool) -> ((u64, u64) -> u64 with Overflow) = if b: (x, y) -> x % (y + 1) else: (x, y) -> y\n"
    assertEquals(branches(analysed(run + other, s"$two % (apply(some(true), 2) + 1)")).distinct.map(_.size), List(2, 2))

  test("a nested function called by its name only, and a closure in code nothing reaches, are in no branch"):
    val nested = "fn outer(n: u64) -> u64 with Overflow =\n    rec fn down(x: u64) -> u64 with Overflow =\n" +
      "        if x == 0: n else: down(x - 1)\n    down(3)\n"
    val unreached = "fn never() -> List of (u64 -> u64) = [(v) -> v % 11]\n"
    assertEquals(branches(analysed(run + nested + unreached, s"$two + outer(4)")).map(_.size), List(2))

  test("one closure needs no branch"):
    val a = analysed(run, "run([(v) -> v % 7], 100)")
    assertEquals(branches(a).map(_.size), List(1))
    val called = a.fns.filter(f => Dispatch.calls(f.name)).map(f => Core.lets(f.body).map(_._2))
    assert(called.exists { case List(Rhs.Call(_, _, false)) => true; case _ => false }, called)

  test("a call branches between the closures that can reach it, not all of its kinds"):
    val sent = "fn sum(fs: List of (u64 -> u64), x: u64) -> u64 with Overflow = fs.fold(0, (n, f) -> n + f(x))\n" +
      "data Box:\n    Box(f: u64 -> u64)\nfn open(b: Box, x: u64) -> u64 = match b:\n    Box.Box(f) => f(x)\n" +
      "fn some(n: u64) -> Box = if n == 0: Box.Box((v) -> v % 11) else: Box.Box((v) -> v % 13)\n" +
      "fn left(n: u64) -> (u64 -> u64) with Fail of (u64 -> u64) =\n" +
      "    if n < 2: Fail.fail(if n == 0: (v) -> v % 17 else: (v) -> v % 18) else: (v) -> v % 19\n" +
      "fn caught(n: u64) -> (u64 -> u64) =\n    handle left(n):\n        Fail.fail(f) => f\n        return(f) => f\n"
    val a = analysed(run + sent, s"$two + sum([(v) -> v % 5], 9) + open(some(2), 3) + caught(1)(40)")
    val found = branches(a)
    assertEquals(found.map(_.size).sorted, List(1, 2, 2, 3))
    assertEquals(found.flatten.distinct.size, 8, found)
