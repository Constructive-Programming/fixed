package fixed.backend

import fixed.CompilationUnit
import fixed.ast.Trees
import fixed.qtt.HandlerKind

/** Escape sets, lifetime classes, cohesive groups, garbage-free carry, handler kinds and fork
  * facts (`docs/plans/phase-3.4-qtt.md` 3.4.M4, `spec/memory_management.md` §5, §14.1, §20).
  */
class MemorySuite extends munit.FunSuite:

  private val header = "use std.io.Console\n\ndata P:\n    P(a: u64, b: u64)\n\n"

  private def unit(code: String): CompilationUnit = Native.compiled("<unit>", code)

  /** `code` analysed with every cell built ([[ScalarReplace]] off): these tests are about the cells. */
  private def analysed(
      code: String,
      body: String,
      effects: String = "Console + Overflow",
      fusion: Boolean = true
  ): Analysed =
    val u = unit(code + s"fn main() -> () with $effects =\n    Console.printLine(($body).show())\n")
    Backend.analyse(u, fusion = fusion, scalar = false).fold(ds => fail(s"lowering failed: $ds"), identity)

  /** The classes of `fn`'s allocations, in order. */
  private def classes(a: Analysed, fn: String): List[String] =
    a.memory.allocations.find(_._1.startsWith(fn)).fold(fail(s"no $fn"))(_._2.map(_.cls.show))

  test("a value used only here is Frame; a returned one is Dest; one stored into a returned one too"):
    val code = header + "fn local(x: u64) -> u64 with Overflow =\n    let p = P.P(x, 1)\n    p.a + p.b\n\n" +
      "fn make(x: u64) -> P = P.P(x, x)\n\n" +
      "data Q:\n    Q(p: P)\n\nfn wrap(x: u64) -> Q = Q.Q(P.P(x, x))\n\n" +
      "fn get(q: Q) -> u64 =\n    match q:\n        Q.Q(p) => p.a\n\n"
    val a = analysed(code, "local(1) + make(2).a + get(wrap(3))")
    assertEquals(classes(a, "local"), List("Frame(local)"))
    assertEquals(classes(a, "make"), List("Dest(result)"))
    assertEquals(classes(a, "wrap"), List("Dest(result)", "Dest(result)"))

    /** The inner `P` is stored into the `Q`, so it escapes into that field and, through it, into the result. */
    val (inner, outer) = (a.memory.allocations("wrap")(0), a.memory.allocations("wrap")(1))
    assertEquals(inner.escapes, Set(Escape.Result, Escape.Field(outer.name)))
    assertEquals(outer.escapes, Set(Escape.Result))

  /** A callback chosen at run time: [[Steps]] compiles a callee for each statically known one. */
  private val chosen = (l: String, r: String) => s"if 1 > 0: $l else: $r"

  test("a value passed to a closure the compiler cannot see is Heap, with the reason"):
    val code = header + "fn apply(f: P -> u64, x: u64) -> u64 = f(P.P(x, x))\n\n"
    val a = analysed(code, s"apply(${chosen("(p) -> p.a", "(p) -> p.b")}, 1)", "Console")
    val alloc = a.memory.allocations("apply").head
    assertEquals(alloc.cls, LifetimeClass.Heap)
    assert(alloc.reasons.exists(_.contains("closure")), alloc.reasons)
    assertEquals(a.memory.escapes("apply"), List(ParamEscape.None, ParamEscape.None))

  test("a list literal kept beyond the call is one cohesive group: Region of its root"):
    val code = "use std.io.Console\n\nfn keep(f: (List of u64) -> u64) -> u64 = f([1, 2, 3])\n\n"
    val a = analysed(code, s"keep(${chosen("(xs) -> xs.length()", "(xs) -> 0")})", "Console")
    val cls = a.memory.allocations("keep").map(_.cls)
    assert(cls.nonEmpty && cls.forall { case _: LifetimeClass.Region => true; case _ => false }, cls)
    assertEquals(cls.distinct.size, 1)

  test("a carried accumulator: garbage-free when the step keeps it, long-lived when it drops it"):
    val code = "use std.io.Console\n\nfn upto(n: u64) -> List of u64 =\n" +
      "    List.unfold(0, (i) ->\n        if i >= n:\n            List.Nil\n        else:\n" +
      "            List.Cons(i, i + 1)\n    )\n\n" +
      "fn grow(xs: List of u64) -> u64 =\n    xs.fold(List.Cons(0, List.Nil), (acc, x) -> List.Cons(x, acc)).length()\n\n" +
      "fn churn(xs: List of u64) -> u64 = xs.fold(List.Cons(0, List.Nil), (acc, x) -> List.Cons(x, List.Nil)).length()\n\n"

    /** Each folds a parameter, so its `foldLeft` carries the accumulator (unfused: [[Fusion]] would inline each),
      * a cell in both, so that each has a carried allocation to classify.
      */
    val a = analysed(code, "grow(upto(3)) + churn(upto(3))", fusion = false)
    val carried = (fn: String) =>
      a.memory.allocations(fn).filter(_.escapes.exists { case _: Escape.Carried => true; case _ => false })
    assert(carried("grow").nonEmpty && carried("grow").forall(_.cls == LifetimeClass.Frame("grow")), carried("grow"))
    assert(carried("churn").nonEmpty && carried("churn").forall(_.cls == LifetimeClass.Heap), carried("churn"))
    assert(carried("churn").head.reasons.exists(_.contains("garbage-free")), carried("churn"))

  test("a tree fold with pure steps is a fork site; a sequence fold and an effectful step are not"):
    val code = "use std.io.Console\n\ndata Tree:\n    Leaf\n    Node(left: Tree, right: Tree)\n\n" +
      "fn make(d: u64) -> Tree =\n    Tree.unfold(d, (k) ->\n        if k == 0:\n            Tree.Leaf\n" +
      "        else:\n            Tree.Node(k - 1, k - 1)\n    )\n\n" +
      "fn count(t: Tree) -> u64 = t.fold(() -> 1, (l, r) -> l.wrappingAdd(r).wrappingAdd(1))\n\n" +
      "fn checked(t: Tree) -> u64 with Overflow = t.fold(() -> 1, (l, r) -> l + r + 1)\n\n" +
      "fn sum(xs: List of u64) -> u64 with Overflow = xs.fold(0, (a, x) -> a + x)\n\n"
    val a = analysed(code, "count(make(3)) + checked(make(2)) + sum([1, 2])", fusion = false)
    val fact = (fn: String) => a.memory.forks.find(_._1.startsWith(fn)).flatMap(_._2.headOption).getOrElse(fail(fn))
    assert(fact("count").admissible, fact("count"))
    assert(!fact("checked").admissible && fact("checked").reason.contains("may perform an effect"), fact("checked"))
    assert(fact("make").admissible, fact("make"))
    assert(!fact("sum").admissible && fact("sum").reason.contains("associative"), fact("sum"))

  test("a step is pure only if every runtime function it calls is listed and it checks no operation"):
    val code = "use std.io.Console\n\ndata Tree:\n    Leaf\n    Node(left: Tree, right: Tree)\n\n" +
      "data Outcome of (E, A):\n    Success(value: A)\n" +
      "    Failure(error: E)\n\nOutcome satisfies Result:\n    Success as ok\n    Failure as err\n\n" +
      "fn parse(s: String) -> is Result of (ParseError, u64) = u64.parse(s)\n\n" +
      "fn one() -> u64 = match parse(\"1\"):\n    Outcome.Success(v) => v\n    Outcome.Failure(_) => 0\n\n" +
      "fn count(t: Tree) -> u64 = t.fold(() -> one(), (l, r) -> if l > r: l else: r)\n\n" +
      "fn total(t: Tree) -> u64 with Overflow = t.fold(() -> 1, (l, r) -> l + r)\n\n" +
      "fn shown(t: Tree) -> u64 = t.fold(() -> 1, (l, r) -> if l.show().concat(\"x\") == r.show(): 1 else: 2)\n\n"
    val a = analysed(code, "count(Tree.Node(Tree.Leaf, Tree.Leaf)) + shown(Tree.Leaf) + total(Tree.Leaf)")
    val fact = (fn: String) => a.memory.forks.find(_._1.startsWith(fn)).flatMap(_._2.headOption).getOrElse(fail(fn))
    assert(!fact("count").admissible && fact("count").reason.contains("may perform an effect"), fact("count"))
    assert(fact("shown").admissible, fact("shown"))
    assert(!fact("total").admissible && fact("total").reason.contains("may perform an effect"), fact("total"))

  test("handler kinds from clause shapes (Rule MM14.1)"):
    val ask = "use std.io.Console\n\neffect Ask:\n    fn ask -> u64\n\neffect Stop:\n    fn stop -> !\n\n"
    val kinds = (body: String) =>
      val u = unit(ask + s"fn f(c: bool) -> u64 with Overflow =\n    handle Ask.ask + 1:\n        $body\n")
      Trees.subtrees(u.tree.get).collect { case h: Trees.HandleExpr => u.quantities.get.handler(h) }.flatten
    assertEquals(kinds("Ask.ask => resume(1)"), List(HandlerKind.TailResumptive))
    assertEquals(kinds("Ask.ask => resume(1) + 1"), List(HandlerKind.CapturingLocal))
    assertEquals(kinds("Ask.ask => if c: resume(1) else: 7"), List(HandlerKind.TailResumptive))
    assertEquals(
      kinds("Ask.ask =>\n            let r = () -> resume(1)\n            r()"),
      List(HandlerKind.CapturingLocal),
      "a capture the clause calls itself does not escape (Rule Q5.11.a)"
    )
    val stop = unit(ask + "fn g() -> u64 =\n    handle Stop.stop:\n        Stop.stop => 0\n")
    assertEquals(
      Trees.subtrees(stop.tree.get).collect { case h: Trees.HandleExpr => stop.quantities.get.handler(h) }.flatten,
      List(HandlerKind.Abortive)
    )

  /** The classes of exactly function `fn`'s allocations, in order. */
  private def classesOf(a: Analysed, fn: String): List[String] =
    a.memory.allocations.getOrElse(fn, fail(s"no $fn in ${a.memory.allocations.keySet}")).map(_.cls.show)

  /** The escapes of every version of `fn`. */
  private def escapesOf(a: Analysed, fn: String): Set[List[ParamEscape]] =
    a.memory.escapes.collect { case (f, es) if f == fn || f.startsWith(fn + "#") => es }.toSet

  private val boxes = "data Box3:\n    Box3(a: u64, b: u64, c: u64)\n\n" +
    "data Holder:\n    Holder(first: Box3, second: Box3)\n\nfn sum(b: Box3) -> u64 with Overflow = b.a + b.b + b.c\n\n"

  /** Soundness for frames: a class `Frame(f)` must be safe to act on, that is to free the value
    * when `f`'s activation ends. Each program below has a value that outlives that activation. */

  test("a part read from a value escapes for the whole: a match that returns a field"):
    val code = "use std.io.Console\n\n" + boxes +
      "fn firstOf(h: Holder) -> Box3 =\n    match h:\n        Holder.Holder(a, _) => a\n\n" +
      "fn viaPart(i: u64) -> Box3 =\n    let h = Holder.Holder(Box3.Box3(i, i, i), Box3.Box3(i, i, i))\n    firstOf(h)\n\n"
    val a = analysed(code, "sum(viaPart(1))")

    /** `firstOf` returns a part of its parameter, and `viaPart` returns what it returns: the
      * holder's first box outlives `viaPart`. The analysis does not know which part, so the holder
      * and both boxes reach the result: Dest(result), never Frame(viaPart). */
    assertEquals(escapesOf(a, "firstOf"), Set(List(ParamEscape.IntoResult)))
    assertEquals(classesOf(a, "viaPart"), List.fill(3)("Dest(result)"))

  test("a part read from a value escapes for the whole: an abort payload"):
    val code = "use std.io.Console\n\n" + boxes + "data L:\n    E\n    C(h: Box3, t: L)\n\n" +
      "fn sub(xs: L) -> u64 with Fail of Box3 =\n    match xs:\n        L.C(h, t) => Fail.fail(h)\n" +
      "        L.E => 0\n\n" +
      "fn viaHandle(i: u64) -> Box3 =\n    let l = L.C(Box3.Box3(i, i, i), L.E)\n    handle sub(l):\n" +
      "        Fail.fail(b) => b\n        return(v) => Box3.Box3(v, v, v)\n\n"
    val a = analysed(code, "sum(viaHandle(1))")

    /** `sub` aborts with the head of its list: an abort payload travels past every scope up to the
      * handler (Unbounded), so the list cell and its head are long-lived: one cohesive region. The
      * box of the `return` clause is the result. */
    assertEquals(escapesOf(a, "sub"), Set(List(ParamEscape.Unbounded)))
    val region = (c: String) => if c.startsWith("Region(") then "Region" else c
    assertEquals(classesOf(a, "viaHandle").map(region), List("Region", "Region", "Dest(result)"))

  test("a reused cell takes the escapes of the value built in it (Rule MM11.4)"):
    val code = "use std.io.Console\n\n" + boxes +
      "fn swap(b: Box3) -> Box3 =\n    match b:\n        Box3.Box3(x, y, z) => Box3.Box3(y, x, z)\n\n" +
      "fn viaReuse(i: u64) -> Box3 with Overflow =\n    let t = Box3.Box3(i, i + 1, i)\n    swap(t)\n\n"
    val a = analysed(code, "sum(viaReuse(1.saturatingAdd(0)))")

    /** `swap` builds its result in its parameter's cell, and `viaReuse` returns that result: the
      * memory of `t` outlives `viaReuse`, so `t` is Dest(result). */
    assertEquals(escapesOf(a, "swap"), Set(List(ParamEscape.IntoResult)))
    assertEquals(classesOf(a, "viaReuse"), List("Dest(result)"))

  test("a call in tail position closes the caller's scope (Rule MM5.1)"):
    val code = "use std.io.Console\n\n" + boxes +
      "fn spin(n: u64, b: Box3) -> u64 with Diverge + Overflow =\n    if n == 0:\n        sum(b)\n    else:\n" +
      "        spin(n - 1, Box3.Box3(n, n, n))\n\n"
    val a = analysed(code, "spin(3, Box3.Box3(1, 1, 1))", "Console + Diverge + Overflow")

    /** The self call in tail position is a jump that resets the frame before the next step reads
      * the box: the box is carried by the loop past the scope that built it, so it is not Frame of
      * the loop. Nothing shows the loop garbage-free for it, so it is long-lived: Heap. (`spin`
      * itself calls its exclusive version, a call that keeps its scope open until it returns.) */
    val loops = a.fns.filter(f =>
      f.name.startsWith("spin") && Core.lets(f.body).exists {
        case (_, Rhs.Call(g, _, false)) => g == f.name; case _ => false
      }
    )
    val spins = loops.flatMap(f => a.memory.allocations(f.name))
    assert(loops.nonEmpty && spins.nonEmpty && spins.forall(_.cls == LifetimeClass.Heap), spins)
    assert(spins.forall(_.reasons.exists(_.contains("tail position"))), spins)

  test("a fold's initial value reaches its result: the fold returns it on an empty input"):
    val code = "use std.io.Console\n\ndata Acc:\n    Acc(n: u64, m: u64)\n\n" +
      "fn bump(a: Acc) -> u64 =\n    let t = Acc.Acc(a.m, a.n)\n    t.n\n\n" +
      "fn viaFold(xs: List of u64) -> Acc with Overflow = xs.fold(Acc.Acc(0, 0), (acc, x) -> Acc.Acc(bump(acc) + x, 0))\n\n"
    val a = analysed(code, "viaFold([]).n + viaFold([1, 2]).n")

    /** The step consumes its accumulator exclusively (garbage-free) and returns a new one, but on an
      * empty list the fold returns the initial `Acc(0, 0)` itself, which `viaFold` returns. */
    assertEquals(classesOf(a, "viaFold"), List("Dest(result)"))

  test("a closure's call may return what it captured"):
    val code = "use std.io.Console\n\n" + boxes +
      "fn viaClos(i: u64) -> Box3 =\n    let h = Holder.Holder(Box3.Box3(i, i, i), Box3.Box3(i, i, i))\n" +
      s"    let p = h.first\n    let f = ${chosen("(n) -> p", "(n) -> Box3.Box3(n, n, n)")}\n    f(0)\n\n"
    val a = analysed(code, "sum(viaClos(1))")

    /** `f(0)` may return the captured `p`, a part of `h`, and `viaClos` returns it: the closure, the
      * holder and its boxes reach the result. The other closure captures nothing: no allocation. */
    assertEquals(classesOf(a, "viaClos"), List.fill(4)("Dest(result)"))

  test("a closure whose code aborts with what it captured keeps it beyond any call"):
    val code = "use std.io.Console\n\n" + boxes +
      "fn apply(f: u64 -> u64 with Fail of Box3, n: u64) -> u64 with Fail of Box3 = f(n)\n\n" +
      "fn viaClosAbort(i: u64) -> u64 with Fail of Box3 =\n    let b = Box3.Box3(i, i, i)\n" +
      s"    let f = ${chosen("(n) -> if n > 0: Fail.fail(b) else: n", "(n) -> n")}\n    apply(f, i)\n\n" +
      "fn caught(i: u64) -> Box3 =\n    handle viaClosAbort(i):\n        Fail.fail(b) => b\n" +
      "        return(v) => Box3.Box3(v, v, v)\n\n"
    val a = analysed(code, "sum(caught(0)) + sum(caught(2))")

    /** `apply` only calls `f`, but `f`'s code aborts with the captured box: the payload travels past
      * `viaClosAbort` to the handler in `caught`, so the box is Heap, not Frame(viaClosAbort). The
      * closure cell itself only reaches `apply`, which drops it. */
    assertEquals(classesOf(a, "viaClosAbort"), List("Heap", "Frame(viaClosAbort)"))

  test("an allocation in the prelude's code is shown at its position in the prelude's file"):
    val u =
      unit("use std.io.Console\nfn main() -> () with Console = Console.printLine(repeatStr(\"ab\", 3))\n")

    /** Unfused: fused ([[Fusion]]), `repeatStr` builds no `Nat` and allocates nothing of its own. */
    val analysed = Backend.analyse(u, fusion = false)
    val report = MemoryReport.text(u, analysed.fold(ds => fail(s"lowering failed: $ds"), identity))
    val prelude = scala.io.Source.fromResource("stdlib/prelude.fixed").getLines().toList
    val body = prelude.indexWhere(_.startsWith("fn repeatStr(")) + 2
    assert(body > 1, "the prelude has repeatStr")
    assert(report.contains(s"at: stdlib/prelude.fixed:$body:5"), report)

  /** `modes/fusion_generic`: its two refusals are the only folds of a fresh structure left, each
    * with why, at its fold or consumer call, in either mode; a fused site gives no line.
    */
  test("the report gives each fold of a fresh structure left unfused, and why (Rule 7.4.b.1)"):
    val src =
      java.nio.file.Files.readString(java.nio.file.Path.of("compiler/src/test/fixed/modes/fusion_generic.fixed"))
    val u = unit(src)
    val line = (call: String) => src.linesIterator.indexWhere(_.startsWith(s"fn $call(")) + 1
    List(Mode.Default, Mode.NoSpecialise).foreach { m =>
      val a = Backend.analyse(u, m.budget).fold(ds => fail(s"lowering failed: $ds"), identity)
      val left = a.unfused.toList.sortBy(_._1).map((f, xs) => f -> xs.map(_._2))
      assertEquals(
        left,
        List(
          "read" -> List("`both[u64]` is not a consumer fusion inlines"),
          "refused" -> List("a step or `map` function has an effect in its row (condition 4)")
        ),
        m
      )
      val report = MemoryReport.text(u, a)
      assert(report.contains(s"at: ${line("refused")}:43\n        reason: a step"), report)
      assert(report.contains(s"at: ${line("read")}:40\n        reason: `both"), report)
    }

  /** `modes/fusion_strings`: the two folds of a call's result left unfused are reported at their
    * calls: `shared`'s `join(bang(xs))`, whose `xs` is used again, and `main`'s fold of a list
    * literal. `shared`'s `join(xs)` folds a variable used twice, not a call's result: not listed.
    */
  test("the report names a fold left unfused whose list is used again or not built by a builder"):
    val src =
      java.nio.file.Files.readString(java.nio.file.Path.of("compiler/src/test/fixed/modes/fusion_strings.fixed"))
    val u = unit(src)
    List(Mode.Default, Mode.NoSpecialise).foreach { m =>
      val a = Backend.analyse(u, m.budget).fold(ds => fail(s"lowering failed: $ds"), identity)
      assertEquals(a.unfused.view.mapValues(_.size).toMap, Map("main" -> 1, "shared" -> 1), m)
      assert(a.unfused.values.flatten.forall(_._2.endsWith("used again (condition 2)")), a.unfused)
      val report = MemoryReport.text(u, a)
      List("    let a = join(bang(xs))" -> "join(bang", "    Console.printLine(join(two" -> "join(two").foreach {
        (l, call) =>
          val at = src.linesIterator.indexWhere(_.startsWith(l)) + 1
          assert(report.contains(s"at: $at:${src.linesIterator.toList(at - 1).indexOf(call) + 1}\n"), report)
      }
    }

  test("the report gives each data type its layout: an immediate's width, or why it is a cell (Rule CM3.5)"):
    val src = java.nio.file.Files.readString(java.nio.file.Path.of("compiler/src/test/fixed/modes/small_values.fixed"))
    val u = unit(src)
    val report = MemoryReport.json(u, Backend.analyse(u).fold(ds => fail(s"lowering failed: $ds"), identity))
    val layouts = List(
      "Pair32" -> ("imm8", "8 bytes: tag 0, fields 8"),
      "Wide" -> ("cell", "9 bytes, more than 8"),
      "Signed" -> ("imm8", "7 bytes: tag 0, fields 7"),
      "Mixed" -> ("imm8", "7 bytes: tag 0, fields 7"),
      "Inner" -> ("imm8", "8 bytes: tag 0, fields 8"),
      "Choice" -> ("imm4", "3 bytes: tag 1, fields 2"),
      /** At its arguments: no code holds a `Cell of T` (`id` holds a slot of its own type parameter). */
      "Cell of Pair32" -> ("imm8", "8 bytes: tag 0, fields 8"),
      "List" -> ("cell", "recursive"),
      "Temp" -> ("imm8", "5 bytes: tag 0, fields 5"),
      "Digit" -> ("imm4", "3 bytes: tag 1, fields 2"),
      "Level" -> ("imm2", "2 bytes: tag 1, fields 1"),
      "Boxy" -> ("imm8", "5 bytes: tag 0, fields 5"),
      "Full" -> ("imm8", "8 bytes: tag 1, fields 7")
    )
    val edges = "use std.io.Console\n\ndata Named:\n    Named(s: String, n: u8)\n\n" +
      "data Wide:\n    Wide(x: u64, y: u8)\n\ndata Holder:\n    Holder(w: Wide)\n\n" +
      "data A:\n    A(b: B)\n\ndata B:\n    End\n    More(a: A)\n\n" +
      "data Full:\n    Seven(a: u32, b: u16, c: u8)\n    Other\n\n" +
      "data Over:\n    Eight(a: u64)\n    None\n\n" +
      "fn main() -> () with Console =\n    Console.printLine(Named.Named(\"a\", 1).show())\n" +
      "    Console.printLine(Holder.Holder(Wide.Wide(1, 2)).show())\n" +
      "    Console.printLine(A.A(B.End).show())\n    Console.printLine(Full.Other.show())\n" +
      "    Console.printLine(Over.None.show())\n"
    val e = unit(edges)
    val more = MemoryReport.json(e, Backend.analyse(e).fold(ds => fail(s"lowering failed: $ds"), identity))
    val edgeLayouts = List(
      "Named" -> ("cell", "field `s` holds a reference"),
      "Holder" -> ("cell", "field `w` holds a reference"),
      /** Mutually recursive: each meets the other again while being classified, so holds a cell. */
      "A" -> ("cell", "field `b` holds a reference"),
      "B" -> ("cell", "field `a` holds a reference"),
      "Full" -> ("imm8", "8 bytes: tag 1, fields 7"),
      "Over" -> ("cell", "9 bytes, more than 8")
    )
    edgeLayouts.foreach { case (t, (layout, why)) =>
      val entry = s"""{"type":"$t","layout":"$layout","why":"$why"}"""
      assert(more.contains(entry), s"$entry: ${more.drop(more.indexOf("\"data\""))}")
    }
    layouts.foreach { case (t, (layout, why)) =>
      val entry = s"""{"type":"$t","layout":"$layout","why":"$why"}"""
      assert(report.contains(entry), s"$entry: ${report.drop(report.indexOf("\"data\""))}")
    }

  /** The built-in array (`docs/plans/phase-5.1-numeric-arrays.md` §4.2) is a cell whose layout the report spells out:
    * the header, `len`, and the elements packed from offset 24 at the width of the element type.
    */
  test("the report gives each array type its cell: header, len, packed data at offset 24"):
    val src = java.nio.file.Files.readString(java.nio.file.Path.of("compiler/src/test/fixed/modes/array_basic.fixed"))
    val u = unit(src)
    val report = MemoryReport.json(u, Backend.analyse(u).fold(ds => fail(s"lowering failed: $ds"), identity))
    List("Array of f32" -> 4, "Array of u64" -> 8).foreach { (t, w) =>
      val why = s"header 16 bytes, len at 16, packed data at offset 24, element width $w from the element type"
      val entry = s"""{"type":"$t","layout":"cell","why":"$why"}"""
      assert(report.contains(entry), s"$entry: ${report.drop(report.indexOf("\"data\""))}")
    }
    val text = MemoryReport.text(u, Backend.analyse(u).fold(ds => fail(s"lowering failed: $ds"), identity))
    assert(text.contains("type: Array of f32\n    layout: cell\n"), text.drop(text.indexOf("data:")))

  /** An instance of a parameterised type at known arguments is laid out at them, one instance spelled
    * `(u8, u8)` or `Tuple of (u8, u8)` alike, whether or not the program reaches baseline versions
    * (`modes/param_imm_generic` does, in every mode): there the type is laid out by its arguments'
    * witnesses, the same rule ([[Accessors]]), and the report says `witness`.
    */
  test("an instance of a parameterised type is an immediate at its arguments, baseline versions or not"):
    val data = (name: String, budget: Int) =>
      val src = java.nio.file.Files.readString(java.nio.file.Path.of(s"compiler/src/test/fixed/modes/$name.fixed"))
      val u = unit(src)
      val json = MemoryReport.json(u, Backend.analyse(u, budget).fold(ds => fail(s"lowering failed: $ds"), identity))
      json.drop(json.indexOf("\"data\""))
    val mono = data("param_imm", Versions.budget)
    List(
      "Tuple of (u32, u32)" -> ("imm8", "8 bytes: tag 0, fields 8"),
      "Tuple of (i8, i32)" -> ("imm8", "5 bytes: tag 0, fields 5"),
      "Tuple of (f32, bool)" -> ("imm8", "5 bytes: tag 0, fields 5"),
      "Tuple of (Maybe of u8, u8)" -> ("imm4", "3 bytes: tag 0, fields 3"),
      "Maybe of u8" -> ("imm2", "2 bytes: tag 1, fields 1"),
      "Maybe of u32" -> ("imm8", "5 bytes: tag 1, fields 4"),
      "Maybe of Tuple of (u8, u16)" -> ("imm8", "5 bytes: tag 1, fields 4"),
      "Maybe of Tuple of (u8, u8)" -> ("imm4", "3 bytes: tag 1, fields 2"),
      "Maybe of u64" -> ("cell", "9 bytes, more than 8"),
      "Tuple of (u64, u64)" -> ("cell", "16 bytes, more than 8"),
      "Maybe of Maybe of u8" -> ("imm4", "3 bytes: tag 1, fields 2")
    ).foreach { case (t, (layout, why)) =>
      val entry = s"""{"type":"$t","layout":"$layout","why":"$why"}"""
      assert(mono.contains(entry), s"$entry: $mono")
    }
    List("param_imm_generic" -> Versions.budget, "param_imm_generic" -> 0, "param_imm" -> 0).foreach { (n, b) =>
      val report = data(n, b)
      List(
        "Tuple of (u32, u32)" -> ("imm8", "8 bytes: tag 0, fields 8"),
        "Maybe of u8" -> ("imm2", "2 bytes: tag 1, fields 1"),
        "Maybe" -> ("witness", "field `value` takes its layout from a type argument")
      ).foreach { case (t, (layout, why)) =>
        val entry = s"""{"type":"$t","layout":"$layout","why":"$why"}"""
        assert(report.contains(entry), s"$n, budget $b: $entry: $report")
      }
    }

  /** The loop that builds a list fills each cell into the hole of the one before (`spec/memory_management.md` §7.1). */
  test("a cell filled into a hole of a caller's cell is Dest of that hole"):
    val code = "use std.io.Console\n\n" + boxes +
      "fn list(n: u64) -> List of Box3 =\n" +
      "    List.unfold(0, (i) -> if i >= n: List.Nil else: List.Cons(Box3.Box3(i, i, i), i + 1))\n\n"
    val a = analysed(code, "list(3).length()", "Console")
    val cells = a.memory.allocations.filter(_._1.contains("List of Box3.unfoldLoop")).values.flatten.toList
    assert(cells.nonEmpty, a.memory.allocations.keys)
    cells.foreach { c =>
      val List(hole) = c.escapes.toList.collect { case Escape.Filled(h) => h }: @unchecked
      assertEquals(c.cls, LifetimeClass.DestOf(hole))
      assertEquals(c.reasons, List(s"filled into `$hole`, a hole of a caller's cell"))
    }

  /** `main` fills `x` into a hole of `c`, a cell of its own, or into its parameter `h`, and returns `c`, `x` or neither. A
    * hole of a cell it did not build is not followed.
    * `r` holds `c`, as a field or filled into a hole too: `x` then goes where `r` does, two cells on.
    */
  test("a value filled into a hole of a cell that stays, of one returned, of a parameter, and returned as well"):
    val List(c, x, o, r, h, k, u) =
      List("c", "x", "o", "r").map(_ -> CType.Boxed).appendedAll(List("h", "k").map(_ -> CType.Hole) :+
        "u" -> CType.Unit)
        .map[Atom.Var](Atom.Var(_, _))
    val cell = (v: Atom.Var, field: Atom, body: Expr) => Expr.Let(v, Rhs.Con(1, List(field)), body)
    val fill = (body: Expr) => cell(x, Atom.StrC("s"), Expr.Let(u, Rhs.Fill(h, x), body))
    val holed = (c: Atom.Var, h: Atom.Var, body: Expr) =>
      Expr.Let(o, Rhs.Call("fx_hole", Nil, runtime = true), cell(c, o, Expr.Let(h, Rhs.Hole(c, 0), body)))
    val own = (body: Expr) => holed(c, h, body)
    val memory = (params: List[Atom.Var], body: Expr) =>
      Backend.analyseCore(List(Fn("main", params, CType.Boxed, body))).memory
    val classOf = (params: List[Atom.Var], body: Expr) =>
      memory(params, body).allocations("main").find(_.name == "x").map(_.cls).get
    assertEquals(classOf(Nil, own(fill(Expr.Ret(Atom.UnitC)))), LifetimeClass.Frame("main"))
    assertEquals(classOf(Nil, own(fill(Expr.Ret(c)))), LifetimeClass.Dest)
    assertEquals(classOf(Nil, own(cell(r, c, fill(Expr.Ret(r))))), LifetimeClass.Dest)
    val linked = holed(r, k, own(Expr.Let(u, Rhs.Fill(k, c), fill(Expr.Ret(r)))))
    assertEquals(classOf(Nil, linked), LifetimeClass.Dest)
    assertEquals(classOf(List(c, h), fill(Expr.Ret(c))), LifetimeClass.DestOf("h"))
    assertEquals(classOf(List(c, h), fill(Expr.Ret(x))), LifetimeClass.Heap)
    assertEquals(classOf(List(c), Expr.Let(h, Rhs.Hole(c, 0), fill(Expr.Ret(Atom.UnitC)))), LifetimeClass.Heap)
    val passed = memory(List(x, h), Expr.Let(u, Rhs.Fill(h, x), Expr.Ret(Atom.UnitC)))
    assertEquals(passed.escapes("main"), List(ParamEscape.Unbounded, ParamEscape.None))
