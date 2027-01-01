package fixed.backend

import java.nio.file.{Files, Path}

import fixed.diagnostics.DiagCode

/** Which loops may run in parallel lanes, and that a program cannot tell that they do (`spec/quantities.md` Rule Q5.13,
  * `docs/plans/parallel-lanes.md`). The checked build runs each such loop in lanes, whatever it costs, one position at a
  * time; the plain one those worth it. `modes/lanes_aborts` is about aborts a handler sees, and `modes/forks` about the
  * calls a function makes of itself, `modes/forks_known` about those that rely on what the first of them, or a
  * condition between them, states, `modes/par` about the lanes a program asks for.
  */
class LanesSuite extends munit.FunSuite, EmitHarness:

  private val types =
    header + "type Row = RandomAccess of (u64, u64) + Updating of (u64, u64)\n\ndata Q:\n    Q(a: u64, b: u64)\n\n" +
      "data L:\n    E\n    C(h: Q, t: L)\n\n"

  /** Why the array of the step `step`, whose program has the functions `before`, stays sequential; `None` if it does not. */
  private def refused(step: String, before: String = "", effects: String = "", n: String = "n"): Option[String] =
    val row = if effects.isEmpty then "" else s" with $effects"
    val src = types + before + s"fn row(n: u64, q: Q, xs: L) -> Row$row = Updating.tabulate($n, (i) -> $step)\n\n" +
      s"fn main() -> () with Console${if effects.isEmpty then "" else s" + $effects"} =\n" +
      "    Console.printLine(row(20, Q.Q(1, 2), L.C(Q.Q(3, 4), L.E)).size().show())\n"
    val a = Backend.analyse(Native.compiled("<unit>", src)).fold(ds => fail(s"lowering failed: $ds"), identity)
    val own = Lanes.calls(Lending(a, frames = true)).filterNot((f, _) => f.startsWith("$"))
    own.values.flatten.map(_.refused).toList.distinct match
      case List(why) => why
      case whys      => fail(s"one loop expected: $whys")

  test("Rule Q5.13.a: a step that only reads what the lanes share, and only aborts, may run in lanes"):
    val head = "fn head(xs: L) -> u64 =\n    match xs:\n        L.C(q, _) => q.a\n        L.E => 0\n\n"
    assertEquals(refused("i"), None)
    assertEquals(refused("i * q.a", effects = "Overflow"), None)
    assertEquals(refused("head(xs)", head), None)
    assertEquals(refused("head(L.C(Q.Q(i, i), L.E))", head), None)
    assertEquals(refused("moved(q, i).a", moved), None, "`moved` would reuse the cell of `q`, but for the lanes")
    assertEquals(refused("moved(moved(q, i), 1).a", moved), None)

  /** A function that takes a record apart to build one like it, and one that may return the record itself. */
  private val moved = "fn moved(q: Q, d: u64) -> Q = Q.Q(q.a.wrappingAdd(d), q.b)\n\n" +
    "fn kept(q: Q, d: u64) -> Q = if d == 0: q else: moved(q, d)\n\n"

  test("Rule PR8.2.a: what lanes share is lent to a function that rebuilds it, in every build mode"):
    val walk = types + moved + "fn read(q: Q, d: u64) -> u64 = q.a.wrappingMul(d).wrappingAdd(q.b)\n\n" +
      "rec fn again(q: Q, ds: List of u64) -> u64 =\n    match ds:\n        List.Nil => q.a\n" +
      "        List.Cons(d, t) => again(moved(q, d), t)\n\n"
    def program(lane: String) = walk + s"fn two(q: Q) -> u64 = par $lane.wrappingAdd(read(moved(q, 2), 3))\n\n" +
      "fn main() -> () with Console = Console.printLine(two(Q.Q(1, 2)).show())\n"
    for budget <- List(0, Versions.budget); flat <- List(true, false) do
      def lanes(lane: String) =
        val a = Backend.analyse(Native.compiled("<unit>", program(lane)), budget = budget, flat = flat)
          .fold(ds => fail(s"lowering failed: $ds"), identity)
        Forks.refusals(Lending(a, frames = true)).size
      assertEquals(lanes("read(moved(q, 1), 3)"), 0)
      assertEquals(lanes("again(q, [1, 2, 3])"), 0, "the first round reads `q`, the others own what they get")
      assertEquals(lanes("read(kept(q, 1), 3)"), if flat then 0 else 1, "a flat `q` is its words: no count changes")

  test("Rule Q5.13.a: a step that may diverge, writes, or counts a shared value stays sequential, with the reason"):
    val spin = "rec fn spin(n: u64) -> u64 with Diverge = if n == 7000: spin(n) else: n\n\n"
    val say = "fn say(n: u64) -> u64 with Console =\n    Console.printLine(\"x\")\n    n\n\n"
    val keep =
      "rec fn len(xs: L) -> u64 =\n    match xs:\n        L.C(_, t) => 1.wrappingAdd(len(t))\n        L.E => 0\n\n"
    List(
      refused("spin(i)", spin, "Diverge") -> "may diverge",
      refused("say(i)", say, "Console") -> "`printLine`, which is not for lanes",
      refused("len(L.C(q, xs))", keep) -> "changes the count of",
      refused("i", n = "1") -> "one element at most"
    ).foreach((why, reason) => assert(why.exists(_.contains(reason)), s"$reason: $why"))

  private val tree = header + "data T:\n    E\n    N(l: T, v: u64, r: T)\n\n" +
    "fn make(d: u64) -> T = T.unfold(d, (k, build) -> if k == 0: T.E else: T.N(build(k - 1), k, build(k - 1)))\n\n" +
    "rec fn far(n: u64) -> u64 = if n == 0: 7 else: far(n - 1)\n\n"

  /** Why the function `f` of the tree `t` and the number `n`, whose case for a node is `node`, runs its calls of itself
    * one after another: `None` if lanes may run them, nothing if it has no calls to run so.
    */
  private def walk(
      node: String,
      effects: String = "",
      ret: String = "u64",
      leaf: String = "n",
      before: String = ""
  ): List[Option[String]] =
    val row = if effects.isEmpty then "" else s" with $effects"
    val src = tree + before + s"rec fn f(t: T, n: u64) -> $ret$row =\n    match t:\n        T.E => $leaf\n" +
      s"        T.N(l, v, r) =>\n${node.linesIterator.map("            " + _).mkString("\n")}\n\n" +
      s"fn main() -> () with Console${if effects.isEmpty then "" else s" + $effects"} =\n" +
      s"    let t = make(4)\n    let x = f(t, 1)\n    Console.printLine(${
          if ret == "T" then "\"t\"" else "x.show()"
        })\n"
    val a = Backend.analyse(Native.compiled("<unit>", src)).fold(ds => fail(s"lowering failed: $ds"), identity)
    val sites = Forks.calls(Lending(a, frames = true)).values.flatten.toList
    sites.filter(_.loop.takeWhile(c => c != '#' && c != '!') == "f").map(_.refused).distinct

  test("Rule Q5.13.a: calls of itself that need no result of each other are sides; others are not"):
    assertEquals(walk("f(l, n).wrappingAdd(f(r, v))"), List(None))
    assertEquals(walk("let a = f(l, n)\nlet b = f(r, n * 2)\na + b", "Overflow"), List(None))
    assertEquals(walk("if n == 0: f(l, n) else: f(r, n)"), Nil)
    assertEquals(walk("(f(l, n) + v) * f(r, n)", "Overflow"), List(None), "a side does not wait for a check")

  test("Rule Q5.13.d: the report says of calls of itself that run in order what keeps them so, and where"):
    def why(node: String, effects: String = "") = walk(node, effects).flatten
    assertEquals(why("f(r, f(l, n))"), List("its next call of itself needs the result of an earlier one"))
    val text = "let (a, s) = f(l, n)\nlet m = a + v\nlet (b, t) = f(r, n)\n(m + b, s.concat(t))"
    assertEquals(
      walk(text, "Overflow", "(u64, String)", "(n, n.show())").flatten,
      List("arithmetic between its calls of itself may fail"),
      "no one would release the second text"
    )
    val some = List("an `if` or a `match` between its calls of itself needs the result of an earlier one")
    assertEquals(why("let a = f(l, n)\n(if a > 3: far(v) else: 7).wrappingAdd(f(r, n))"), some)
    val decides = List("a condition decides whether its next call of itself runs")
    assertEquals(why("let a = f(l, n)\nif a > 3: f(r, n) else: a"), decides)
    assertEquals(why("let a = f(l, n)\nif n > 3: f(r, n) else: a"), decides)
    assertEquals(
      why("let a = f(l, n)\nlet b = if n > 3: f(r, 1) else: far(v)\na.wrappingAdd(b).wrappingAdd(f(r, n))"),
      decides
    )
    val fails = "let a = f(l, n)\nlet b = if a > 3: OutOfBounds.outOfBounds() else: a\nb.wrappingAdd(f(r, n))"
    assertEquals(why(fails, "OutOfBounds"), decides)
    val needs = List("a call between its calls of itself needs the result of an earlier one")
    assertEquals(why("far(f(l, n)).wrappingAdd(f(r, n))"), needs)
    val src = tree + "rec fn f(t: T) -> u64 =\n    match t:\n        T.E => 1\n" +
      "        T.N(l, v, r) => far(f(l)).wrappingAdd(f(r))\n\n" +
      "fn main() -> () with Console = Console.printLine(f(make(4)).show())\n"
    val unit = Native.compiled("<unit>", src)
    val report = MemoryReport.json(unit, Backend.analyse(unit).fold(ds => fail(s"lowering failed: $ds"), identity))
    val line = src.take(src.indexOf("far(f(l)")).count(_ == '\n') + 1
    assert(report.contains(s"${needs.head}, at $line:25"), report)

  test("Rule Q5.13.a: an `if` or a `match` that only computes is a step, also where it fails, and a side repeats it"):
    val at = "f(l, n).wrappingAdd(f(r, $))"
    val first = "let a = f(l, n)\n"
    List(
      "f(l, n).wrappingAdd(if v > 3: v else: 7).wrappingAdd(f(r, n))" -> "",
      at.replace("$", "if v > 3: v else: 7") -> "",
      at.replace("$", "if v > 3: v * 2 else: 7") -> "Overflow",
      at.replace("$", "match r:\n    T.E => 1\n    T.N(_, w, _) => w\n") -> "",
      s"${first}let b = if a > v: a - v else: v\nb.wrappingAdd(f(r, n))" -> "Overflow",
      s"${first}let b = if v > 9: OutOfBounds.outOfBounds() else: v\na.wrappingAdd(b).wrappingAdd(f(r, b))" ->
        "OutOfBounds",
      s"${first}if v > 9: OutOfBounds.outOfBounds() else: a.wrappingAdd(f(r, v))" -> "OutOfBounds",
      s"$first(match r:\n    T.E => OutOfBounds.outOfBounds()\n    T.N(_, w, _) => w\n).wrappingAdd(a).wrappingAdd(f(r, v))" ->
        "OutOfBounds"
    ).foreach((node, effects) => assertEquals(walk(node, effects), List(None), node))

  test("Rule Q5.13.a: a call of another function between two sides is one too, or a step of the side that needs it"):
    def sides(node: String) =
      val at = "i64 ([0-9]), i32".r
      val src = tree +
        s"rec fn f(t: T, n: u64) -> u64 =\n    match t:\n        T.E => n\n        T.N(l, v, r) => $node\n\n" +
        "fn main() -> () with Console = Console.printLine(f(make(4), 1).show())\n"
      ir("lanes_between", src, Mode.Default).linesIterator.filter(_.contains("@fx_fork(ptr @\"fx::run:f:"))
        .flatMap(l => at.findFirstMatchIn(l).map(_.group(1).toInt)).toList
    assertEquals(sides("f(l, n).wrappingAdd(far(v)).wrappingAdd(f(r, n))"), List(3))
    assertEquals(sides("f(l, n).wrappingAdd(f(r, far(v)))"), List(2))
    assertEquals(sides("f(l, n).wrappingAdd(f(r, n)).wrappingAdd(far(v))"), List(2), "it has the results by then")
    assertEquals(sides("f(r, far(f(l, n)))"), Nil)

  test("Rule Q5.13.a: so is an `if` or a `match` that calls a function, or builds a value and may fail"):
    val some = "if v > 3: far(v) else: 7"
    List(
      s"f(l, n).wrappingAdd($some).wrappingAdd(f(r, n))" -> "",
      s"f(l, n).wrappingAdd(f(r, $some))" -> "",
      "let a = f(l, n)\nlet b = match r:\n    T.E => far(n)\n    T.N(_, w, _) => w\na.wrappingAdd(b).wrappingAdd(f(r, n))" ->
        "",
      "let a = f(l, n)\nlet b = if v > 3: T.E else: if v == 9: OutOfBounds.outOfBounds() else: T.N(T.E, v, T.E)\n" +
        "a.wrappingAdd(f(r, n)).wrappingAdd(b.fold(() -> 0, (_, w, _) -> w))" -> "OutOfBounds",
      s"let a = f(l, n)\nlet b = $some\nlet c = f(l, b)\nlet d = $some\na.wrappingAdd(c).wrappingAdd(d).wrappingAdd(f(r, n))" ->
        ""
    ).foreach((node, effects) => assertEquals(walk(node, effects), List(None), node))

  test("Rule Q5.13.a: what lanes may not run of an `if` ends the sides before it, and leaves those"):
    val node = "let s = n.show()\nlet a = f(l, n)\nlet b = f(r, n)\n" +
      "let c = if n > 2: O.Some(if far(v) == 8: \"a\" else: s) else: O.None\n" +
      "let d = match c:\n    O.Some(t) => if t == \"a\": 1 else: 2\n    O.None => 3\n" +
      "a.wrappingAdd(b).wrappingMul(d).wrappingAdd(f(l, d))"
    assertEquals(walk(node, before = "data O:\n    None\n    Some(text: String)\n\n"), List(None))

  test("Rule Q5.13.a: a call that relies on another, or on a condition between them, does not run beside it"):
    val src = Files.readString(Path.of("compiler/src/test/fixed/modes/forks_known.fixed"))
    val forks =
      "@fx_fork\\(ptr @\"fx::run:([a-z]+):".r.findAllMatchIn(ir("forks_known", src, Mode.Default)).map(_.group(1)).toSet
    assertEquals(forks, Set("early", "ahead", "gates"), "each side of `early` makes the test for itself")

  test("Rule Q5.13.a: no proof uses that a check of an earlier result passed, so a side need not wait for one"):
    val src = header + "fn below(a: Array of u64) -> cap of u64 =\n    prop b: Self < a.size()\n\n" +
      "rec fn f(k: u64, i: u64, a: Array of u64, j: u64 is below(a)) -> u64 with Overflow =\n" +
      "    if k == 0: j\n    else:\n        let x = f(k - 1, i, a, j)\n        let d = a.size() - 1 - x - i\n" +
      "        d.wrappingAdd(f(k - 1, i, a, i))\n\n" +
      "fn main() -> () with Console + Overflow =\n    let a = Updating.tabulate(4, (i) -> i)\n" +
      "    Console.printLine((if 2 < a.size(): f(3, 1, a, 2) else: 0).show())\n"
    val unit = fixed.driver.Compiler.compile(
      fixed.driver.CompilationUnit(fixed.source.SourceFile.fromString("lanes_check_proves.fixed", src))
    )
    assertEquals(
      unit.diagnostics.filter(_.severity == fixed.diagnostics.Severity.Error).map(_.code).toList,
      List(DiagCode.E107)
    )

  test("Rule Q5.13.a: a function with sides that writes or takes its argument apart stays sequential, with the reason"):
    List(
      walk("Console.printLine(\"x\")\nf(l, n).wrappingAdd(f(r, n))", "Console") ->
        "`printLine`, which is not for lanes",
      walk("T.N(f(l, n), v, f(r, n))", ret = "T", leaf = "T.E") -> "changes the count of a value of type `T`"
    ).foreach((why, reason) => assert(why.exists(_.exists(_.contains(reason))), s"$reason: $why"))

  test("Rule PR8.2.a: calls of itself share what they only hand on to a function that rebuilds it"):
    val src = tree +
      "data P:\n    P(x: u64, y: u64)\n\nfn moved(p: P, d: u64) -> P = P.P(p.x.wrappingAdd(d), p.y)\n\n" +
      "rec fn f(t: T, p: P) -> u64 =\n    match t:\n        T.E => p.y\n" +
      "        T.N(l, v, r) => f(l, p).wrappingAdd(f(r, p)).wrappingAdd(moved(p, v).x)\n\n" +
      "fn main() -> () with Console = Console.printLine(f(make(4), P.P(1, 2)).show())\n"
    val a =
      Backend.analyse(Native.compiled("<unit>", src), flat = false).fold(ds => fail(s"lowering failed: $ds"), identity)
    val sites = Forks.calls(Lending(a, frames = true)).values.flatten.filter(_.loop.startsWith("f#"))
    assertEquals(sites.map(_.refused).toList.distinct, List(None))

  test("Rule Q5.13.a: generic code forks as other code does, but where a lane would count a value of an unknown type"):
    val src = header + "data T of A:\n    E\n    N(l: T of A, v: A, r: T of A)\n\n" +
      "rec fn size(t: T of A) -> u64 =\n    match t:\n        T.E => 1\n" +
      "        T.N(l, _, r) => size(l).wrappingAdd(size(r))\n\n" +
      "rec fn last(t: T of A, or: A) -> A =\n    match t:\n        T.E => or\n" +
      "        T.N(l, v, r) =>\n            let a = last(l, v)\n            last(r, a)\n\n" +
      "fn find(t: T of A, or: A) -> A = t.fold(() -> or, (_, v, _) -> v)\n\n" +
      "fn main() -> () with Console =\n    let t = T.N(T.E, 1, T.E)\n    let s = T.N(T.E, \"a\", T.E)\n" +
      "    Console.printLine(size(t).wrappingAdd(size(s)).show().concat(find(t, 2).show()).concat(find(s, \"b\")))\n"
    val a = Backend.analyse(Native.compiled("<unit>", src), budget = 0)
      .fold(ds => fail(s"lowering failed: $ds"), identity)
    val sites = Forks.calls(Lending(a, frames = true)).values.flatten.toList.distinctBy(_.loop)
    assertEquals(sites.map(_.refused).distinct, List(None))
    assertEquals(sites.filter(_.loop == "size").map(_.open), List(None))
    val counted = sites.filter(_.loop != "size").flatMap(_.open)
    assert(counted.nonEmpty && counted.forall(_.contains("a value of type `A`")), counted)
    val parts = ir("lanes_generic", src, Mode.NoSpecialise).split("\ndefine ")
    val sides = parts.filter(_.contains("@\"fx::sides:T of A.fold")).filter(_.contains("call i64 @fx_fork("))
    assert(sides.nonEmpty && sides.forall(_.contains("label %alone")), sides.toList)
    val runs = parts.filter(_.contains("void @\"fx::run:T of A.fold"))
    assert(runs.nonEmpty && runs.forall(_.contains("call void @\"fx::slot:drop\"(ptr %a")), "a result no one takes")

  /** The step has more than [[Steps.defaultSize]] operations, takes a record of several words and looks at what `build`
    * gives, so the prelude's `$unfolded` builds the tree (`spec/type_system.md` Rule 7.4.b).
    */
  test("Rule Q5.13.a: an `unfold` whose step looks at the parts it built runs them in lanes, and builds no closure"):
    def child(dx: String, dy: String) = s"build(Sq.Sq(x.wrappingAdd($dx), y.wrappingAdd($dy), s / 2))"
    val src = header + "data Q:\n    Same(v: u64)\n    Four(a: Q, b: Q, c: Q, d: Q)\n\n" +
      "data Sq:\n    Sq(x: u64, y: u64, s: u64)\n\n" +
      "fn joined(a: Q, b: Q, c: Q, d: Q) -> Q =\n    match a:\n" +
      "        Q.Same(v) => if v == 0: a else: Q.Four(a, b, c, d)\n" +
      "        Q.Four(_, _, _, _) => Q.Four(a, b, c, d)\n\n" +
      "fn make(n: u64, m: u64) -> Q =\n    Q.unfold(Sq.Sq(0, 0, n), (at, build) ->\n        match at:\n" +
      "            Sq.Sq(x, y, s) =>\n" +
      "                if s <= 1: Q.Same(x.wrappingMul(y).wrappingAdd(m).wrappingMul(x.wrappingAdd(y).wrappingAdd(3)))\n" +
      s"                else: joined(${child("0", "0")}, ${child("s / 2", "0")}, ${child("0", "s / 2")}, ${child("s / 2", "s / 2")})\n" +
      "    )\n\n" +
      "fn sum(q: Q) -> u64 =\n    q.fold((v) -> v, (a, b, c, d) -> a.wrappingAdd(b).wrappingAdd(c).wrappingAdd(d))\n\n" +
      "fn main() -> () with Console =\n    let q = make(16, 1)\n    Console.printLine(sum(q).wrappingAdd(sum(q)).show())\n"
    for steps <- List(Some(Steps.defaultSize), None) do
      val a =
        Backend.analyse(
          Native.compiled("<unit>", src),
          steps = steps
        ).fold(ds => fail(s"lowering failed: $ds"), identity)
      val sites = Forks.calls(Lending(a, frames = true)).values.flatten.toList
      val building = sites.filterNot(_.loop.startsWith("Q.fold")).filterNot(_.loop.contains("tabulate"))
      assertEquals(building.map(_.refused).distinct, List(None), sites.map(_.loop))

  test("Rule MM17.1: a tree built in its reader's frame is built in lanes, each side told its area"):
    val src = tree + "fn sum(t: T) -> u64 = t.fold(() -> 0, (l, v, r) -> l.wrappingAdd(v).wrappingAdd(r))\n\n" +
      "fn main() -> () with Console =\n    let t = make(9)\n" +
      "    Console.printLine(sum(t).wrappingAdd(sum(t)).show())\n"
    val built = Lending(
      Backend.analyse(Native.compiled("<unit>", src)).fold(ds => fail(s"lowering failed: $ds"), identity),
      frames = true
    )
    val (framed, others) = Forks.calls(built).values.flatten.toList.partition(s => built.placed.takes(s.loop))
    assertEquals((framed ++ others).map(_.refused).distinct, List(None))
    assertEquals(framed.map(_.loop).distinct.size, 1)
    val text = ir("lanes_frame", src, Mode.Default)
    assertEquals(text.linesIterator.count(l => l.contains("call i64 @fx_fork(") && l.endsWith("ptr %dests)")), 1)

  /** `slow(i)`, slow enough that the plain build shares out the steps that call it too. */
  private val slow = types +
    "fn slow(i: u64) -> u64 = FoldingSequence.indices(20000).fold(i, (s, x) -> s.wrappingMul(31).wrappingAdd(x))\n\n"

  private val asking = header +
    "fn total(xs: List of u64) -> u64 = xs.fold(0, (s, x) -> s.wrappingAdd(x))\n\n" +
    "fn name(n: u64) -> String = \"n\".concat(n.show())\n\n" +
    "fn tail(xs: List of u64) -> List of u64 =\n    match xs:\n        List.Nil => List.Nil\n" +
    "        List.Cons(_, t) => t\n\n"

  /** The code, message and source text of each diagnostic of a program that prints `body`, a lane-asking expression. */
  private def asked(body: String, before: String = ""): List[(DiagCode, String, String)] =
    val src = asking + before +
      "fn main() -> () with Console =\n    let xs = FoldingSequence.indices(9)\n    let s = name(3)\n" +
      s"    Console.printLine($body)\n"
    lowered("par_refused", src).fold(
      _.map(d =>
        (d.code, d.message.stripPrefix("a lane of `par` cannot run in parallel: "), src.slice(d.span.start, d.span.end))
      ),
      _ => Nil
    )

  /** A function whose result keeps the string it is given, and one that reads such a result. */
  private val keeping = "fn keep(a: String) -> List of String = List.Cons(a, List.Nil)\n\n" +
    "fn size(a: List of String, b: u64) -> u64 = a.fold(b, (n, _) -> n.wrappingAdd(1))\n\n"

  test(
    "Rule Q5.13.e.1: a lane that copies what is made outside it, or keeps a part of it in what it makes, is E113, once, with the reason"
  ):
    assertEquals(asked("(par total(xs).wrappingAdd(total(FoldingSequence.indices(3)))).show()"), Nil)
    assertEquals(asked("(par total(tail(xs)).wrappingAdd(total(xs))).show()"), Nil)
    assertEquals(asked("total(par pick(tail(xs), total(xs))).show()", picking), Nil)
    List(
      "(par total(List.Cons(1, tail(xs))).wrappingAdd(total(xs))).show()" -> "total(List.Cons(1, tail(xs)))",
      "(par size(twice(s), total(xs))).show()" -> "twice(s)",
      "(par size(some(s, 3), total(xs))).show()" -> "some(s, 3)",
      "(par (total(xs) == total(List.Cons(1, xs)))).show()" -> "total(List.Cons(1, xs))"
    ).foreach { (body, lane) =>
      val found = asked(body, copying + keeping)
      assertEquals(found.map(d => (d._1, d._3)), List((DiagCode.E113, lane)), found)
      assert(found.head._2.contains("changes the count of"), found)
    }

  /** One that gives back the list it is given. */
  private val picking = "fn pick(a: List of u64, b: u64) -> List of u64 = a\n\n"

  /** Functions that keep the string they are given twice, or on one of their paths. */
  private val copying = "fn twice(a: String) -> List of String = List.Cons(a, List.Cons(a, List.Nil))\n\n" +
    "fn some(a: String, n: u64) -> List of String = if n == 3: List.Nil else: List.Cons(a, List.Nil)\n\n"

  test("Rule MM17.1.a: a lane may pass on what is made outside it, with references that the parent makes"):
    assertEquals(asked("(par size(keep(s), total(xs))).show()", keeping), Nil)
    val pair = "fn pick(a: List of u64, b: List of u64) -> u64 = total(a).wrappingAdd(total(b))\n\n"
    val src = asking + pair + "fn main() -> () with Console =\n    let xs = FoldingSequence.indices(9)\n" +
      "    Console.printLine((par pick(List.Cons(1, xs), FoldingSequence.indices(3))).wrappingAdd(total(xs)).show())\n"
    val text = ir("par_gives", src, Mode.Default)
    val at = "define internal i64 @\"fx::sides:main:"
    val sides = text.split("\n(?=define )").filter(_.startsWith(at)).toList
    assertEquals(
      sides.map(s => "call void @fx_(dup|drop)".r.findAllIn(s).toList),
      List(
        List("call void @fx_dup", "call void @fx_drop")
      )
    )
    val lane = text.split("\n(?=define )").filter(s => s.takeWhile(_ != '(').contains("#given0"))
    assertEquals(lane.map(_.contains("@fx_dup")).toList, List(false))

  private val loud =
    "fn loud(n: u64) -> String with Console =\n    let u = Console.printLine(\"x\")\n    n.show()\n\n" +
      "fn noisy(n: u64) -> u64 with Console =\n    let u = Console.printLine(\"x\")\n    n\n\n"

  test(
    "Rule Q5.13.e.2: a call of `parMap` or `parFoldMap`, or a `par` before a `tabulate`, runs in lanes or is E113 there"
  ):
    val arr = "fn row(n: u64) -> Array of u64 = Updating.tabulate(n, (i) -> i)\n\n"
    val before = arr + loud
    List(
      "row(9).parFoldMap((x) -> x.show())",
      "row(9).parFoldMap((x) -> s.concat(x.show()))",
      "row(9).parMap((x) -> x.wrappingMul(2)).foldMap((x) -> x.show())",
      "(par Updating.tabulate(9, (i) -> i.wrappingMul(2)) is Array of u64).size().show()"
    ).foreach(body => assertEquals(asked(body, before), Nil, body))
    List(
      "row(9).parFoldMap((x) -> if x == 3: s else: x.show())" -> "",
      "row(9).parFoldMap((x) -> loud(x))" -> "",
      "row(9).parMap((x) -> noisy(x)).size().show()" -> ".size().show()"
    ).foreach { (body, after) =>
      val found = asked(body, before)
      assertEquals(found.map(d => (d._1, d._3)), List((DiagCode.E113, body.stripSuffix(after))), found)
      assert(found.head._2.startsWith("a lane of this call cannot run in parallel: "), found)
    }

  test(
    "Rule 7.4.m: a lane of a member that the compiler makes is E113 at the program's call that gives it the function"
  ):
    val two = "data Two of A: Two(a: A, b: A)\nTwo satisfies Parallel\n\n"
    assertEquals(asked("Two.Two(1, 2).parFoldMap((x) -> x.show())", two), Nil)
    List(
      "Two.Two(1, 2).parFoldMap((x) -> if x == 3: s else: x.show())" -> "",
      "Two.Two(1, 2).parMap((x) -> noisy(x))" -> ".foldMap((x) -> x.show())"
    ).foreach { (call, after) =>
      val found = asked(call + after, two + loud)
      assertEquals(found.map(d => (d._1, d._3)), List((DiagCode.E113, call)), found)
    }

  test("Rule Q5.13.e.3: `par` before a `fold` is a promise for its loops, of whatever type"):
    val before =
      "use std.stream.{range, filter, take, fold}\ndata Tree of A:\n    Leaf\n    Node(l: Tree of A, v: A, r: Tree of A)\n\n" +
        "fn up(a: u64, b: u64) -> u64 = a.wrappingAdd(b)\nfn row(n: u64) -> Array of u64 = Updating.tabulate(n, (i) -> i)\n" +
        "fn whole(c: C is Folding of u64) -> u64 = par c.fold(0, up)\n\n"
    def refused(body: String) =
      val src = "use std.io.Console\n" + before + s"fn it(n: u64) -> u64 with Diverge = $body\n\n" +
        "fn main() -> () with Console + Diverge = Console.printLine(it(900).show())\n"
      lowered("par_fold", src).fold(_.map(d => (d.code, d.message)), _ => Nil)
    List(
      "par row(n).fold(0, up)",
      "whole(row(n))",
      "par up([1, n].fold(0, up), [n].fold(0, up))",
      "par fold(range(0, n), 0, up)",
      "(range(0, n) |> par fold(0, up))",
      "par Tree.Node(Tree.Leaf, 3, Tree.Leaf).fold(() -> 0, (l, v, r) -> up(up(l, v), r))"
    ).foreach(body => assertEquals(refused(body), Nil, body))
    List(
      "par [1, 2, 3].fold(0, up)" -> "nothing to cut",
      "whole([1, 2, 3])" -> "nothing to cut",
      "(range(0, n) |> filter((x) -> x % 3 == 1) |> take(7) |> par fold(0, up))" -> "nothing to cut",
      "par row(n).fold(0, (a, x) -> a.wrappingMul(3).xor(x))" -> "does more with the value so far"
    ).foreach { (body, why) =>
      val found = refused(body)
      assertEquals(found.map(_._1), List(DiagCode.E113), s"$body: $found")
      assert(found.head._2.contains(why), found)
    }

  test("Rule Q5.13.e.3: `parFoldMap` of a stream runs in lanes, or is E113 at the program's call"):
    def found(s: String, row: String = "", step: String = "Sum.Sum(x)") =
      val call = s"$s |> parFoldMap((x) -> $step)"
      val src =
        "use std.io.Console\nuse std.stream.{range, emits, map, filter, take, takeWhile, flatMap, parFoldMap}\n\n" +
          "data Sum: Sum(n: u64)\nSum satisfies Monoid:\n    Self.fn zero = Sum.Sum(0)\n" +
          "    fn combine(other: Self) = Sum.Sum(self.n.wrappingAdd(other.n))\n\n" +
          "fn loud(n: u64) -> u64 with Console =\n    Console.printLine(\"x\")\n    n\n\n" +
          "rec fn halves(n: u64, k: u64) -> u64 with Diverge = if n == 1: k else: halves(n / 2, k.wrappingAdd(1))\n\n" +
          s"fn it(n: u64, xs: List of u64) -> Sum with Diverge$row = $call\n\n" +
          "fn main() -> () with Console + Diverge = Console.printLine(it(900, FoldingSequence.indices(9)).n.show())\n"
      lowered("par_stream", src).fold(_.map(d => (d.code, d.message, src.slice(d.span.start, d.span.end))), _ => Nil) ->
        call
    List(
      "range(0, n)",
      "range(0, n) |> filter((x) -> x % 3 == 1)",
      "range(0, n) |> take(7)",
      "range(0, n) |> flatMap((x) -> range(x, n) |> takeWhile((y) -> y != 50))",
      "range(0, 3)"
    ).foreach(s => assertEquals(found(s)._1, Nil, s))
    val stands = "there is nothing to cut"
    List(
      ("range(0, n) |> filter((x) -> x % 3 == 1) |> take(7)", "Sum.Sum(x)", "", stands),
      ("emits(xs)", "Sum.Sum(x)", "", stands),
      (
        "range(0, n) |> takeWhile((x) -> x.wrappingMul(7) % 11 != 3)",
        "Sum.Sum(x)",
        "",
        "one of its elements may end it"
      ),
      ("range(1, n)", "Sum.Sum(halves(x, 0))", "", "`halves` may diverge"),
      ("range(0, n)", "Sum.Sum(loud(x))", " + Console", "calls `printLine`")
    ).foreach { (s, step, row, why) =>
      val (errors, call) = found(s, row, step)
      assertEquals(errors.map(e => (e._1, e._3)), List((DiagCode.E113, call)), s"$s: $errors")
      assert(errors.head._2.contains(why), errors)
    }

  test("Rule Q5.13.e.1: a lane whose result a later lane's abort would have to release is E113"):
    val owners =
      "data H: H(n: u64)\nH satisfies Resource of Console:\n    fn release = Console.printLine(self.n.show())\n" +
        "fn open(n: u64) -> H with Fail of String = if n == 3: Fail.fail(\"no\") else: H.H(n)\n" +
        "data Two of A: Two(a: A, b: A)\nTwo satisfies Parallel\n"
    def go(value: String) = asked(
      "handle go():\n        Fail.fail(e) => e\n        return(n) => n.show()",
      owners + s"fn go() -> u64 with Console + Fail of String =\n    let t = $value\n    t.a.n\n"
    )
    List("par Two.Two(open(1), open(3))", "Two.Two(1, 3).parMap((i) -> open(i))").foreach { value =>
      val found = go(value)
      assert(found.nonEmpty && found.forall(_._1 == DiagCode.E113), s"$value: $found")
      assert(found.exists(_._2.contains("something must run between the lanes")), s"$value: $found")
    }

    /** Nothing waits where no result needs a release, or where no later lane can abort. */
    assertEquals(go("par Two.Two(H.H(1), H.H(2))"), Nil)
    val num = "fn num(n: u64) -> u64 with Fail of String = if n == 3: Fail.fail(\"no\") else: n\n"
    val sum = "handle (par num(1).wrappingAdd(num(3))):\n        Fail.fail(e) => e\n        return(n) => n.show()"
    assertEquals(asked(sum, num), Nil)

  test("Rule CM5.5 item 5: every build runs the lanes of each `par` that the program reaches"):
    val programs = Path.of("compiler", "src", "test", "fixed", "modes")
    val asking = corpus(programs).map(n => n -> Files.readString(programs.resolve(s"$n.fixed")))
      .filter((_, src) => "\\bpar\\b|satisfies Parallel".r.findFirstIn(src).isDefined)
    assert(asking.sizeIs > 9, asking.map(_._1))
    val lost = asking.flatMap { (name, src) =>
      val shared = Backend.analyse(Native.compiled(s"$name.fixed", src), budget = Mode.NoSpecialise.budget)
        .fold(ds => fail(s"lowering failed: $ds"), Lending(_, frames = true))
      val run = Core.running(shared.counted)
      Forks.lanes(shared).filter((f, _) => run(f)).values.flatten
        .flatMap(s => s.refused.orElse(s.open).map(why => s"$name: ${s.loop}: $why"))
    }
    assertEquals(lost, Nil)

  test("Rule Q5.13.e.1: a generic function's lanes are judged as it is called, and not at all if it is not"):
    val two = "fn two(a: A, f: A -> u64) -> u64 = par f(a).wrappingAdd(f(a))\n\n"
    assertEquals(asked("two(xs, (x) -> total(x)).show()", two), Nil)
    assertEquals(asked("two(s, (x) -> if x == \"a\": 1 else: 2).show()", two), Nil)
    assertEquals(asked("two(s, (x) -> size(keep(x), 1)).show()", keeping + two).map(_._1).distinct, List(DiagCode.E113))
    assertEquals(asked("s", "fn two(a: String) -> (String, String) = par (a.concat(\"b\"), a.concat(\"c\"))\n\n"), Nil)

  test(
    "Rule PR5.6.a: a lane that calls a closure is judged by those that can reach it, and E113 names the one refused"
  ):
    val through = "fn through(fs: List of (u64 -> List of String), n: u64) -> u64 =\n" +
      "    fs.fold(n, (v, f) -> size(f(v), v))\n\n" +
      "fn both(fs: List of (u64 -> List of String)) -> u64 = par through(fs, 3).wrappingAdd(through(fs, 4))\n\n"
    val keeps = "(v) -> if v == 3: List.Cons(s, List.Nil) else: List.Nil"
    val reads = "both([(v) -> if s == \"a\": List.Nil else: List.Cons(\"b\", List.Nil), (_) -> List.Nil])"
    val other = s"[$keeps, (_) -> List.Nil].fold(0, (n, f) -> size(f(n), n))"
    assertEquals(asked(s"$reads.wrappingAdd($other).show()", keeping + through), Nil)
    val found = asked(s"both([$keeps, (_) -> List.Nil]).show()", keeping + through)
    assertEquals(found.map(_._1).distinct, List(DiagCode.E113))
    assert(
      found.forall(d => d._2.contains("changes the count of `s`") && d._2.contains("in closure `lambda @ ")),
      found
    )

  test("Rule Q5.13.e.1: only a `par` whose lanes do not lead back to it wakes other threads at once"):
    val src = asking + "rec fn walk(n: u64, d: List of u64) -> u64 =\n    match d:\n        List.Nil => n\n" +
      "        List.Cons(x, t) => par walk(n, t).wrappingAdd(walk(x, t))\n\nfn main() -> () with Console =\n" +
      "    Console.printLine(FoldingSequence.indices(9).fold(1, (s, i) -> par total(FoldingSequence.indices(i)).wrappingAdd(total(FoldingSequence.indices(s % 9)))).show())\n" +
      "    Console.printLine(walk(1, FoldingSequence.indices(5)).show())\n"
    val flags = ir("par_flat", src, Mode.Default).linesIterator.filter(l =>
      l.contains("call i64 @fx_fork(") && !l.contains("#runs")
    ).toList
      .map(_.replaceFirst(".* i64 2, i32 ([0-9]+),.*", "$1").toInt & 2)
    assertEquals(flags.sorted, List(0, 2))
    assert(!ir("par_flat", src, Mode.Default.copy(parallel = false)).contains("call i64 @fx_fork("))

  test("Rule Q5.13.d: `--explain-memory` lists the lanes of a `par`"):
    val src = asking +
      "fn main() -> () with Console = Console.printLine((par total(FoldingSequence.indices(3)).wrappingAdd(total(FoldingSequence.indices(4)))).show())\n"
    val unit = Native.compiled("<unit>", src)
    val report = MemoryReport.json(unit, Backend.analyse(unit).fold(ds => fail(s"lowering failed: $ds"), identity))
    assertEquals("the lanes of the `par` only read".r.findAllIn(report).size, 2, report)

  test("a panic in a lane is the program's: the lowest position's message, status 101"):
    val src = slow + "fn row(n: u64) -> Row with Overflow + DivideByZero =\n" +
      "    Updating.tabulate(n, (i) ->\n        let s = slow(i)\n" +
      "        if i < 90: s else: if i == 90: 5 / (i - 90) else: 0 - i\n    )\n\n" +
      "fn main() -> () with Console + Overflow + DivideByZero =\n    Console.printLine(row(200).size().show())\n"
    runs("lanes_panic", src, "", modes.flatMap(m => List(m -> false, m -> true))).foreach { (code, out, err) =>
      assertEquals((code, out), (101, ""), err)
      assert(err.contains("division by zero at lanes_panic.fixed"), err)
    }

  test("a panic in a side is the program's: that of the first side in order, status 101"):
    val src = slow + "data T:\n    E\n    N(l: T, v: u64, r: T)\n\n" +
      "fn make(n: u64) -> T with Overflow = T.unfold(0, (i, build) -> if i >= n: T.E else: T.N(build(2 * i + 1), i, build(2 * i + 2)))\n\n" +
      "rec fn f(t: T) -> u64 with Overflow + DivideByZero =\n    match t:\n        T.E => 1\n        T.N(l, v, r) =>\n" +
      "            let a = f(l)\n            let b = f(r)\n            let s = slow(v).wrappingAdd(a).wrappingAdd(b)\n" +
      "            if v == 40: 5 / (v - 40) else: if v > 40: 40 - v else: s\n\n" +
      "fn main() -> () with Console + Overflow + DivideByZero =\n    Console.printLine(f(make(80)).show())\n"
    runs("forks_panic", src, "", modes.flatMap(m => List(m -> false, m -> true))).foreach { (code, out, err) =>
      assertEquals((code, out), (101, ""), err)
      assert(err.contains("overflow at forks_panic.fixed"), err)
    }

  test("a check of a side's result comes before what a later side does, status 101"):
    val src = slow + "rec fn f(d: u64, i: u64) -> u64 with Overflow + DivideByZero =\n" +
      "    if d == 0: if i == 36: slow(i) / (i - 36) else: if i == 34: 18446744073709551600 else: slow(i) % 9\n" +
      "    else: f(d - 1, i.wrappingMul(2)) + 20 + f(d - 1, i.wrappingMul(2).wrappingAdd(1))\n\n" +
      "fn main() -> () with Console + Overflow + DivideByZero =\n    Console.printLine(f(5, 1).show())\n"
    runs("forks_check", src, "", modes.flatMap(m => List(m -> false, m -> true))).foreach { (code, out, err) =>
      assertEquals((code, out), (101, ""), err)
      assert(err.contains("overflow at forks_check.fixed"), err)
    }

  test("a panic in a lane of a `par` is the program's: that of the first lane in order, status 101"):
    val src = slow + "fn low(n: u64) -> u64 with Overflow = slow(n) - slow(n) - n\n\n" +
      "fn none(n: u64) -> u64 with DivideByZero = n / (n - n)\n\n" +
      "fn main() -> () with Console + Overflow + DivideByZero =\n" +
      "    let (a, b) = par (low(5), none(5))\n    Console.printLine(a.wrappingAdd(b).show())\n"
    runs("par_panic", src, "", modes.flatMap(m => List(m -> false, m -> true))).foreach { (code, out, err) =>
      assertEquals((code, out), (101, ""), err)
      assert(err.contains("overflow at par_panic.fixed"), err)
    }

  test("--no-parallel builds the same program without lanes"):
    val src = slow + "fn main() -> () with Console + OutOfBounds =\n" +
      "    let row = Updating.tabulate(200, (i) -> slow(i))\n" +
      "    Console.printLine(row.at(0).wrappingAdd(row.at(150)).wrappingAdd(row.at(199)).show())\n"
    val off = Mode.Default.copy(parallel = false)
    assertEquals(List(Mode.Default, off).map(ir("lanes_off", src, _).contains("@fx_lanes(")), List(true, false))
    assertEquals(
      runs("lanes_off", src, "", List(Mode.Default -> true, off -> true)).map(r => (r._1, r._2)).distinct.map(_._1),
      List(0)
    )

  private def runLanes(name: String, src: String, lanes: Int): (Int, String, String) =
    val code = ir(s"$name-$lanes", src, Mode.Default)
    val exe = Backend
      .ship(code, dir.resolve(s"$name-$lanes"), checks = true, stats = false)
      .fold(d => fail(d.message), identity)
    val (status, out, err) =
      Native.exec(Seq(exe.toAbsolutePath.toString), Array.emptyByteArray, exe, Map("FIXED_RT_LANES" -> lanes.toString))
    (status, String(out, "UTF-8"), String(err, "UTF-8"))

  test("Rule MM17.2: what lanes made and the caller frees is memory for the next lanes"):
    val src = header +
      """rec fn again(xs: Array of String, n: u64, t: u64) -> u64 =
        |    if n == 0: t else: again(xs, n.wrappingSub(1), t.wrappingAdd(xs.map((w) -> w.concat("!")).size()))
        |
        |fn main() -> () with Console =
        |    Console.printLine(again(Updating.tabulate(100000, (i) -> i.show()), 50, 0).show())
        |""".stripMargin
    val exe = Backend
      .ship(ir("lanes_memory", src, Mode.Default), dir.resolve("lanes_memory"), checks = false, stats = false)
      .fold(d => fail(d.message), identity)
    val peaks = List("1", "8").map { lanes =>
      val env = Map("FIXED_RT_LANES" -> lanes, "FIXED_RT_STATS" -> "1")
      val (code, out, err) = Native.exec(Seq(exe.toAbsolutePath.toString), Array.emptyByteArray, exe, env)
      val stats = String(err, "UTF-8")
      assertEquals((code, String(out, "UTF-8")), (0, "5000000\n"), stats)
      "\"peak_rss_kb\":(\\d+)".r.findFirstMatchIn(stats).fold(fail(stats))(_.group(1).toLong)
    }
    assert(peaks(1) < 3 * peaks.head, peaks)

  test("Rule Q5.13: Updating.tabulate accepts a lane-local multishot handler"):
    val src = header +
      """multishot effect Choose:
        |    fn flip() -> bool
        |
        |fn local(i: u64) -> u64 =
        |    handle (if Choose.flip(): i.wrappingAdd(1) else: i.wrappingAdd(2)):
        |        Choose.flip() => resume(true)
        |
        |fn main() -> () with Console + Overflow + OutOfBounds =
        |    let a = Updating.tabulate(4, (i) -> local(i))
        |    Console.printLine(a.at(0).wrappingAdd(a.at(1)).wrappingAdd(a.at(2)).wrappingAdd(a.at(3)).show())
        |""".stripMargin
    val a = Backend.analyse(Native.compiled("lanes_tabulate_ms", src)).fold(ds => fail(s"$ds"), identity)
    val sites = Lanes.calls(Lending(a, frames = true)).values.flatten.toList
    assert(sites.nonEmpty, "the tabulate loop is a fork site")
    assert(sites.forall(_.refused.isEmpty), sites)
    assertEquals(runLanes("lanes_tabulate_ms", src, 1), (0, "10\n", ""))
    assertEquals(runLanes("lanes_tabulate_ms", src, 4), (0, "10\n", ""))

  test("Rule Q5.13: par accepts lane-local multishot handlers on each side"):
    val src = header +
      """multishot effect Choose:
        |    fn flip() -> bool
        |
        |fn column(x: u32) -> u32 =
        |    handle (if Choose.flip(): x else: x.wrappingAdd(1)):
        |        Choose.flip() => resume(true)
        |
        |fn sum2(a: u32, b: u32) -> u32 with Overflow = a + b
        |
        |fn main() -> () with Console + Overflow =
        |    Console.printLine((par sum2(column(3), column(4))).show())
        |""".stripMargin
    assertEquals(runLanes("lanes_par_ms", src, 1), (0, "7\n", ""))
    assertEquals(runLanes("lanes_par_ms", src, 4), (0, "7\n", ""))

  test("Rule Q5.13: par still refuses a lane with an unhandled multishot effect (E113)"):
    val src = header +
      """multishot effect Choose:
        |    fn flip() -> bool
        |
        |fn work(x: u32) -> u32 with Overflow + Choose =
        |    if Choose.flip(): x else: x.wrappingAdd(1)
        |
        |fn sum2(a: u32, b: u32) -> u32 with Overflow = a + b
        |
        |fn main() -> () with Console + Overflow =
        |    let r = handle (par sum2(work(1), work(2))):
        |        Choose.flip() => resume(true)
        |    Console.printLine(r.show())
        |""".stripMargin
    val unit = fixed.driver.Compiler.compile(
      fixed.driver.CompilationUnit(fixed.source.SourceFile.fromString("lanes_par_ms_unhandled.fixed", src))
    )
    assert(unit.hasErrors && unit.diagnostics.exists(_.code == DiagCode.E113), unit.diagnostics)
