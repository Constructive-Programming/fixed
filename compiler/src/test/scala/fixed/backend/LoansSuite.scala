package fixed.backend

import java.nio.file.{Files, Path}

import fixed.cli.{CliParser, Command, Commands}

/** Which frame cells borrow the references they hold, and which do not ([[Loans]], `spec/memory_management.md` Rule
  * MM4.2, case 1). `modes/lend_frame` and `modes/lend_lanes` run such programs in every mode, and `formal/Fixed/Counting`
  * checks the counts of both.
  */
class LoansSuite extends munit.FunSuite, EmitHarness:

  private val data = header + "data Two:\n    End\n    More(v: String, k: u64, next: Two)\n\n" +
    "rec fn sum(t: Two) -> u64 =\n    match t:\n        Two.End => 0\n" +
    "        Two.More(v, k, n) => k.wrappingAdd(if v == \"\": 1 else: 2).wrappingAdd(sum(n))\n\n" +
    "rec fn most(t: Two) -> u64 =\n    match t:\n        Two.End => 0\n" +
    "        Two.More(v, k, n) =>\n            let m = most(n)\n            if k > m: k else: m\n\n" +
    "rec fn text(t: Two) -> String =\n    match t:\n        Two.End => \"\"\n" +
    "        Two.More(v, k, n) => v.concat(k.show()).concat(text(n))\n\n" +
    "rec fn last(t: Two, s: String) -> String =\n    match t:\n        Two.End => s\n" +
    "        Two.More(v, k, n) => last(n, v)\n\n" +
    "rec fn long(s: String, n: u64) -> u64 = if n == 0: 0 else: (if s == \"x\": 1 else: 2).wrappingAdd(long(s, n - 1))\n\n"

  private val top =
    "fn top(t: Two) -> String =\n    match t:\n        Two.End => \"\"\n        Two.More(v, _, _) => v\n\n"

  private val cells = "let t = Two.More(s, 1, Two.More(s, 2, Two.End))"

  /** `main` calls `f` with a text made at run time, in a loop whose every round keeps the text for the next, or, with
    * `last`, gives it away.
    */
  private def program(f: String, last: Boolean = false): String =
    data + f + "\n\nrec fn go(n: u64, s: String, acc: u64) -> u64 =\n    if n == 0: acc else:\n" +
      (if last then "        let s = n.show().concat(\"!\")\n" else "") +
      s"        go(n - 1, ${if last then "\"\"" else "s"}, acc.wrappingAdd(f(s, n)))\n\n" +
      "fn main() -> () with Console = Console.printLine(go(9, \"a\".concat(3.show()), 0).show())\n"

  private def built(src: String, packaged: Boolean = false, frames: Boolean = true): Lending.Prepared =
    val u = Native.compiled("<unit>", src)
    Backend.analyse(if packaged then Native.packaged(u) else u)
      .fold(ds => fail(s"lowering failed: $ds"), Lending(_, frames))

  /** How many constructors borrow, in the whole program. */
  private def lending(p: Lending.Prepared): Int = p.placed.borrowing.valuesIterator.map(_.size).sum

  private def f(lines: String*): String =
    "fn f(s: String, n: u64) -> u64 =\n" + lines.map(l => s"    $l\n").mkString

  test("Rule MM4.2: a cell on the frame borrows a reference that every path uses again after the cell"):
    val p = built(program(f(cells, "sum(t).wrappingAdd(most(t))")))
    assertEquals(lending(p), 2)
    assertEquals(lending(built(program(f(cells, "sum(t).wrappingAdd(most(t))")), frames = false)), 0)
    val own = f("let s = n.show().concat(s)", cells, "let a = sum(t)", "a.wrappingAdd(long(s, n))")
    assertEquals(lending(built(program(own))), 2, "its own text, used after the last read of the cell")
    val mixed = f("let t = Two.More(s, 1, Two.More(\"-\", n, Two.End))", "sum(t).wrappingAdd(most(t))")
    assertEquals(lending(built(program(mixed))), 2, "the inner cell holds no reference, and goes with the outer one")

  test("Rule MM4.2: the cell owns what may end before it, on one path or on all"):
    def no(why: String, src: String) = assertEquals(lending(built(src)), 0, why)
    no("the cell has the last use", program(f("let s = n.show().concat(s)", cells, "sum(t).wrappingAdd(most(t))")))
    no(
      "the text ends before the last read",
      program(f("let s = n.show().concat(s)", cells, "let a = long(s, n)", "a.wrappingAdd(sum(t))"))
    )
    no(
      "one path does not use the text again",
      program(f("let s = n.show().concat(s)", cells, "let a = sum(t)", "if a == 3: long(s, n) else: a"))
    )
    no("the caller gives its text away", program(f(cells, "sum(t).wrappingAdd(most(t))"), last = true))

  test("Rule MM4.2: a cell that leaves its function, or whose text does, owns the text"):
    def no(why: String, fs: String*) = assertEquals(lending(built(program(fs.mkString("\n")))), 0, why)
    val made = "rec fn made(s: String, n: u64) -> Two = if n == 0: Two.End else: Two.More(s, n, made(s, n - 1))\n"
    no("a result", made, f("sum(made(s, n)).wrappingAdd(most(made(s, n)))"))
    no("a text read from it is a result", f(cells, "long(last(t, \"\"), n).wrappingAdd(sum(t))"))
    no(
      "a closure has it",
      "rec fn each(g: u64 -> u64, n: u64) -> u64 = if n == 0: 0 else: g(n).wrappingAdd(each(g, n - 1))\n",
      "fn pick(n: u64, t: Two) -> (u64 -> u64) = if n == 3: (x) -> sum(t) else: (x) -> most(t)\n",
      f(cells, "each(pick(n, t), n)")
    )

  test("Rule MM4.2: a tail call gets a cell that borrows, unless tail calls alone lead back"):
    val walk =
      "data Kids:\n    None\n    Kid(t: Tree, more: Kids)\n\ndata Tree:\n    Tree(name: String, kids: Kids)\n\n" +
        "rec fn tree(s: String, n: u64) -> Tree =\n    if n == 0: Tree.Tree(s, Kids.None) else:\n" +
        "        Tree.Tree(s, Kids.Kid(tree(s, n - 1), Kids.Kid(tree(s, n - 1), Kids.None)))\n\n" +
        "rec fn walk(r: Tree, t: Two) -> u64 =\n    match r:\n" +
        "        Tree.Tree(name, kids) => each(kids, Two.More(name, 1, t), 0)\n\n"
    def each(one: String) = "rec fn each(ks: Kids, t: Two, acc: u64) -> u64 =\n    match ks:\n" +
      "        Kids.None => acc.wrappingAdd(sum(t))\n" +
      s"        Kids.Kid(r, more) => $one\n\n"
    val loop = "each(more, t, acc.wrappingAdd(walk(r, t)))"
    val f = "rec fn again(r: Tree, n: u64, acc: u64) -> u64 =\n" +
      "    if n == 0: acc else: again(r, n - 1, acc.wrappingAdd(walk(r, Two.End)))\n\n" +
      "fn f(s: String, n: u64) -> u64 = again(tree(s, n % 4), 2, 0)\n"
    assert(lending(built(program(walk + each(loop) + f))) > 0, "`each` adds to what `walk` gives")
    val last = each(s"if acc == 9: walk(r, t) else: $loop")
    assertEquals(lending(built(program(walk + last + f))), 0, "on one path `walk` is called last")

  test("Rule MM4.2: `bytes` of a text read from a cell is that text, and keeps nothing"):
    val long = "rec fn size(t: Two) -> u64 =\n    match t:\n        Two.End => 0\n" +
      "        Two.More(v, _, n) => v.bytes().size().wrappingAdd(size(n))\n\n"
    assertEquals(lending(built(program(long + f(cells, "size(t)")))), 2)

  private val work =
    "rec fn work(n: u64, a: u64) -> u64 = if n == 0: a else: work(n - 1, a.wrappingMul(31).wrappingAdd(n))\n\n"

  test("Rule MM4.2: a loan lives across a `par`, and no cell that borrows goes to a lane"):
    val across = f(
      cells,
      "let before = sum(t)",
      "let (a, b) = par (work(n, 1), work(n, 2))",
      "before.wrappingAdd(a).wrappingAdd(b).wrappingAdd(sum(t)).wrappingAdd(long(s, n))"
    )
    val p = built(program(work + across))
    assertEquals(lending(p), 2)
    assertEquals(Forks.refusals(p).size, 0)
    List("par (sum(t), most(t))", "par (top(t), top(Two.End))").foreach { lanes =>
      val q = built(program(top + f(cells, s"let (a, b) = $lanes", "(if a == b: 1 else: 2).wrappingAdd(long(s, n))")))
      assertEquals(lending(q), 0, lanes)
      assertEquals(Forks.refusals(q).size, 0, s"$lanes still runs in lanes")
    }

  test("Rule Q5.13.a: a loop whose rounds build cells that borrow is cut into runs, which build theirs on the heap"):
    val u = Native.compiled("<unit>", Files.readString(Path.of("compiler/src/test/fixed/modes/lend_runs.fixed")))
    val p = Backend.analyse(u).fold(ds => fail(s"lowering failed: $ds"), Lending(_, frames = true))
    val cut = Reductions(p, Aborts.total(p.placed.fns, p.a.arithmetic.isDefined)).p.placed
    val borrowing = cut.borrowing.filter(_._2.nonEmpty).keySet
    assertEquals(borrowing, Set("here", "round", "shared"))
    val runs = cut.fns.map(_.name).filter(_.contains("#runs"))
    assertEquals(runs.size, 2, runs.toString)
    runs.foreach(r => assert(!cut.areas.contains(r) && !borrowing(r), r))

  test("Rule MM18.3: neither a `fip fn` nor what it calls builds or takes a cell that borrows"):
    val reads = "fip fn head(t: Two) -> u64 =\n    match t:\n        Two.End => 0\n        Two.More(_, k, _) => k\n"
    assertEquals(lending(built(program(reads + f(cells, "head(t).wrappingAdd(sum(t)).wrappingAdd(long(s, n))")))), 0)

  test("Rule CM8.7: a package, whose callers are not in sight, lends nothing; a source program does"):
    val src = program(f(cells, "sum(t).wrappingAdd(most(t))"))
    assertEquals(lending(built(src)), 2)
    assertEquals(lending(built(src, packaged = true)), 0)

  test("Rule CM8.7: a development build lends nothing"):
    def mode(flags: String*) = CliParser.parse(List("ship", "a.fixed", "-o", "a") ++ flags) match
      case Right(Command.Ship(_, _, _, _, opts)) => opts.mode
      case other                                 => fail(s"$other")
    assert(mode().loans && !mode("--dev").loans)
    val u = Native.compiled("<unit>", program(f(cells, "sum(t).wrappingAdd(most(t))")))
    val p = Backend.analyse(u).fold(ds => fail(s"lowering failed: $ds"), Lending(_, frames = true, loans = false))
    assertEquals(lending(p), 0)

  LoansSuite.benchmarks.foreach { (name, cells) =>
    test(s"Rule MM4.2: the benchmark $name prints its expected result, and its cells lie where they did"):
      val dir = Path.of(Native.benchmarks.find(_.endsWith(s"/$name")).get).getParent
      val counts = checkFile(dir, name, Files.readString(dir.resolve(s"$name.input")))(Mode.Default)
      assertEquals(List("allocs", "frame_allocs", "dups", "drops").map(counts), cells)
  }

  private val temporary = FunFixture[Path](
    _ => Files.createTempDirectory("fixed-loans"),
    d => Files.walk(d).sorted(java.util.Comparator.reverseOrder()).forEach(Files.delete(_))
  )

  temporary.test("Rule CM8.7: `fixed link` lends in a source program as `fixed ship` does, and not with `--dev`"):
    dir =>
      val file = Files.writeString(dir.resolve("a.fixed"), program(f(cells, "sum(t).wrappingAdd(most(t))")))
      def ir(command: String, flags: String*): String =
        val out = dir.resolve("a.ll")
        val args = List(command, file.toString, "-o", out.toString, "--lock", dir.resolve("lock").toString) ++ flags
        assertEquals(Console.withErr(java.io.OutputStream.nullOutputStream)(Commands.run(args.toArray)), 0)
        Files.readString(out)
      val (release, dev) = (ir("link"), ir("link", "--dev"))
      assertEquals(release, ir("ship"))
      assertEquals(dev, ir("ship", "--dev"))
      assertNotEquals(release, dev)
      val twice = Console.withErr(java.io.OutputStream.nullOutputStream)(
        Commands.run(Array("link", file.toString, "-o", dir.resolve("b.ll").toString, "--dev", "--dev"))
      )
      assertEquals((twice, Files.exists(dir.resolve("b.ll"))), (2, false))

object LoansSuite:

  /** The runtime benchmarks about cells that borrow: heap cells, frame cells, `dup`s and `drop`s in the default mode.
    *   - `stream_names`: three cells for the names of each of 1,000 users in each of 3,000 rounds borrow them. On the heap
    *     are 9 cells per user and 9 per two rounds, for the words of the queries.
    *   - `folders`: a cell for each of 3,280 folders in each of 200 rounds borrows its name, but for the
    *     outermost. The tree has 32,801 cells.
    *   - `scopes`: no cell may borrow, as the body of a `let` is a tail call: six bindings in each of 200,000 rounds.
    *   - `fields`: no cell may borrow, as no one else keeps the fields: 19 cells for each of 100,000 lines.
    */
  val benchmarks: Map[String, List[Long]] = Map(
    "stream_names" -> List(1000L * 9 + 1500 * 9 + 3, 3000L * 1000 * 3, 0L, 21503L),
    "folders" -> List(32801L + 200 * 3 + 3, 200L * 3279, 0L, 33404L),
    "scopes" -> List(200000L * 6 + 15, 0L, 6400000L, 6800013L),
    "fields" -> List(100000L * 19 + 2, 0L, 0L, 1328577L)
  )
