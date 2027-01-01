package fixed.packages

import java.io.ByteArrayOutputStream
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}

import fixed.backend.Native
import fixed.cli.{Commands, CommonOptions, LinkCli, ShipConfig}

/** Multi-shot continuations across packages compiled apart: a library exports a capturing effect and a function
  * that performs it, and its importer installs the handler; a library that also handles the effect locally keeps
  * its own prompt and continuation frame tags distinct from its importer's (Rule CM7.1, Rule E7.8). */
class MultishotLinkRunSuite extends munit.FunSuite:

  private def withTempDir[A](prefix: String)(f: Path => A): A =
    val dir = Files.createTempDirectory(prefix)
    try f(dir)
    finally Files.walk(dir).sorted(java.util.Comparator.reverseOrder()).forEach(p => {
        val _ = Files.deleteIfExists(p)
      })

  private def quiet(f: => Int): (Int, String) =
    val err = new ByteArrayOutputStream()
    val code = Console.withOut(new ByteArrayOutputStream())(Console.withErr(err)(f))
    (code, err.toString(UTF_8))

  private def compile(dir: Path, name: String, source: String, deps: Map[String, Path] = Map.empty): Path =
    val src = Files.createDirectories(dir.resolve(s"$name-src"))
    val depJson = deps.map((n, p) => s"\"$n\":\"$p\"").mkString("{", ",", "}")
    val _ = Files.writeString(
      src.resolve("fixed.json"),
      s"""{"format":"fixed-package-manifest","version":1,"name":"$name","versionLabel":"0.1.0","sources":["src.fixed"],"dependencies":$depJson}"""
    )
    val _ = Files.writeString(src.resolve("src.fixed"), source)
    val out = dir.resolve(name)
    val (status, errors) = quiet(Commands.run(Array("compile", src.toString, "-o", out.toString)))
    assertEquals(status, 0, errors)
    out

  private def prints(dir: Path, app: Path, lib: Path, expected: String): Map[String, Long] =
    val exe = dir.resolve("app.bin")
    val link = List("link", app.toString, lib.toString, "-o", exe.toString, "--lock", dir.resolve("l").toString)
    val (code, errors) = quiet(LinkCli.run(link, CommonOptions(), ShipConfig(stats = true)))
    assertEquals(code, 0, errors)
    val (status, out, err) = Native.run(exe)
    assertEquals((status, out), (0, expected), err)
    val counts = Native.counters(err)
    assertEquals(counts.get("allocs"), counts.get("frees"), s"leak: $err")
    assertEquals(counts.get("frame_allocs"), counts.get("frame_frees"), s"frame leak: $err")
    counts

  private val choice =
    """pub multishot effect Choice:
      |    fn flip() -> bool
      |""".stripMargin

  private val work =
    """pub fn work() -> u64 with Choice =
      |    if Choice.flip(): 3 else: 1
      |""".stripMargin

  test("a package exports a multishot effect and its importer handles it"):
    withTempDir("fixed-ms-link") { dir =>
      val lib = compile(dir, "lib", choice + work)
      val app = compile(
        dir,
        "app",
        """use lib.{Choice, work}
          |use std.io.Console
          |fn main() -> () with Console =
          |    let r = handle work():
          |        Choice.flip() => resume(true)
          |    Console.printLine(r.show())
          |""".stripMargin,
        Map("lib" -> lib)
      )
      prints(dir, app, lib, "3\n"): Unit
    }

  test("a library with its own local capturing handler keeps its prompt and frames distinct from its importer's"):
    withTempDir("fixed-ms-link-local") { dir =>
      val local =
        """pub fn localCap() -> u64 =
          |    handle (if Choice.flip(): 1 else: 0):
          |        Choice.flip() => resume(true).wrappingAdd(resume(false))
          |""".stripMargin
      val lib = compile(dir, "lib", choice + work + local)
      val app = compile(
        dir,
        "app",
        """use lib.{Choice, work, localCap}
          |use std.io.Console
          |fn main() -> () with Console =
          |    let r = handle work():
          |        Choice.flip() => resume(true)
          |    Console.printLine(r.show())
          |    Console.printLine(localCap().show())
          |""".stripMargin,
        Map("lib" -> lib)
      )
      prints(dir, app, lib, "3\n1\n"): Unit
    }

  test("a library's fused fold and higher-order callback keep their yield markers across packages"):
    withTempDir("fixed-ms-link-markers") { dir =>
      val libSource =
        """pub multishot effect Choice:
          |    fn choose() -> bool
          |
          |pub fn fusedFork(depth: u32, x: u32) -> u32 with Choice =
          |    FoldingSequence.indices(depth.toU64()).fold(x, (v, _) ->
          |        if Choice.choose(): v.wrappingAdd(1) else: v.wrappingAdd(10)
          |    )
          |
          |pub fn higherOrder(x: u32, f: (u32) -> u32 with E) -> u32 with E =
          |    f(x).wrappingAdd(100)
          |""".stripMargin
      val lib = compile(dir, "lib", libSource)
      val app = compile(
        dir,
        "app",
        """use lib.{Choice, fusedFork, higherOrder}
          |use std.io.Console
          |fn main() -> () with Console =
          |    let a = handle fusedFork(2, 0):
          |        Choice.choose() => resume(true).wrappingAdd(resume(false))
          |    let b = handle higherOrder(5, (u) ->
          |        if Choice.choose(): u.wrappingAdd(1) else: u.wrappingAdd(10)
          |    ):
          |        Choice.choose() => resume(true).wrappingAdd(resume(false))
          |    Console.printLine(a.show())
          |    Console.printLine(b.show())
          |""".stripMargin,
        Map("lib" -> lib)
      )
      prints(dir, app, lib, "44\n221\n"): Unit
    }

  /** Rule 7.4.b.1, condition 1, and `spec/stdlib.md` Rule S4.14.e: the prelude's `indices` fuses in each package that
    * folds it. A builder or a consumer that a library writes fuses in that library; from another package the result is
    * the same, but the list may be built.
    */
  test("a fold of `indices` builds no list in a library or its importer; a builder fuses in its own package"):
    withTempDir("fixed-link-fusion") { dir =>
      val libSource =
        """pub fn upto(n: u64) -> List of u64 =
          |    List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i + 1)))
          |
          |pub fn sum(xs: List of u64) -> u64 = xs.fold(0, (a, x) -> a.wrappingMul(3).wrappingAdd(x))
          |
          |pub fn inside(n: u64) -> u64 = sum(upto(n))
          |
          |pub fn counted(n: u64) -> u64 = sum(FoldingSequence.indices(n))
          |""".stripMargin
      val lib = compile(dir, "lib", libSource)
      def cells(name: String, total: String): Long =
        val at = Files.createDirectories(dir.resolve(name))
        val source = "use lib.{counted, inside, sum, upto}\nuse std.io.Console\n" +
          s"fn main() -> () with Console = Console.printLine($total.show())\n"
        val counts = prints(at, compile(at, "app", source, Map("lib" -> lib)), lib, "10774198961052718292\n")
        counts("allocs") + counts("frame_allocs")
      val step = "(0, (a, x) -> a.wrappingMul(3).wrappingAdd(x))"
      val fused =
        List("inside(1000)", "counted(1000)", s"FoldingSequence.indices(1000).fold$step")
      fused.zipWithIndex.foreach((total, i) => assertEquals(cells(s"fused$i", total), 1L, total))
      val apart = List("sum(upto(1000))", s"upto(1000).fold$step", "sum(FoldingSequence.indices(1000))")
      apart.zipWithIndex.foreach((total, i) => cells(s"apart$i", total): Unit)
    }

  test("a library's unnamed-row higher-order callback keeps its yield marker across packages"):
    withTempDir("fixed-ms-link-unnamed") { dir =>
      val libSource =
        """pub multishot effect Choice:
          |    fn choose() -> bool
          |
          |pub fn higherOrderUnnamed(x: u32, f: (u32) -> u32) -> u32 =
          |    f(x).wrappingAdd(100)
          |""".stripMargin
      val lib = compile(dir, "lib", libSource)
      val app = compile(
        dir,
        "app",
        """use lib.{Choice, higherOrderUnnamed}
          |use std.io.Console
          |fn main() -> () with Console =
          |    let r = handle higherOrderUnnamed(5, (u) ->
          |        if Choice.choose(): u.wrappingAdd(1) else: u.wrappingAdd(10)
          |    ):
          |        Choice.choose() => resume(true).wrappingAdd(resume(false))
          |    Console.printLine(r.show())
          |""".stripMargin,
        Map("lib" -> lib)
      )
      prints(dir, app, lib, "221\n"): Unit
    }

  test("a library's `para` whose callback resumes several times keeps its yield markers across packages"):
    withTempDir("fixed-ms-link-para") { dir =>
      val lib = compile(
        dir,
        "lib",
        """pub multishot effect Choice:
          |    fn choose() -> bool
          |
          |data Tree:
          |    Leaf
          |    Node(left: Tree, key: u32, right: Tree)
          |
          |fn walk(tree: Tree) -> u32 with Choice =
          |    tree.para(() -> 0, (_, left, key, _, right) ->
          |        if Choice.choose(): left().wrappingAdd(key) else: right().wrappingAdd(key)
          |    )
          |
          |pub fn paths() -> u32 with Choice =
          |    walk(Tree.Node(Tree.Node(Tree.Leaf, 1, Tree.Leaf), 10, Tree.Node(Tree.Leaf, 5, Tree.Leaf)))
          |""".stripMargin
      )
      val app = compile(
        dir,
        "app",
        """use lib.{Choice, paths}
          |use std.io.Console
          |fn main() -> () with Console =
          |    let total = handle paths():
          |        Choice.choose() => resume(true).wrappingAdd(resume(false))
          |    Console.printLine(total.show())
          |""".stripMargin,
        Map("lib" -> lib)
      )
      prints(dir, app, lib, "52\n"): Unit
    }

  test("a clause that resumes last in a library says nothing of its importer's clause"):
    withTempDir("fixed-multishot-inferred") { dir =>
      val lib = compile(
        dir,
        "lib",
        """pub multishot effect Gen:
          |    fn gen(x: u64) -> u64
          |
          |pub fn work() -> String with Gen =
          |    let n = Gen.gen(2)
          |    n.show()
          |
          |pub fn direct() -> String = handle work():
          |    Gen.gen(x) => resume(x)
          |""".stripMargin
      )
      val app = compile(
        dir,
        "app",
        """use lib.{Gen, direct, work}
          |use std.io.Console
          |fn main() -> () with Console =
          |    let both = handle work():
          |        Gen.gen(x) => resume(x).concat(resume(7))
          |    Console.printLine(both.concat(direct()))
          |""".stripMargin,
        Map("lib" -> lib)
      )
      prints(dir, app, lib, "272\n"): Unit
    }

  test("a failure after a resumption reaches the handler of its shot"):
    withTempDir("fixed-multishot-failure") { dir =>
      val lib = compile(
        dir,
        "lib",
        s"""$choice
           |pub effect Stop:
           |    fn stop(s: String) -> !
           |
           |pub fn work(n: u64) -> String with Choice + Stop =
           |    let s = if Choice.flip(): "a" else: "b"
           |    if n < 5: Stop.stop(s.concat("!")) else: s
           |""".stripMargin
      )
      val app = compile(
        dir,
        "app",
        """use lib.{Choice, Stop, work}
          |use std.io.Console
          |fn main() -> () with Console =
          |    let v = handle work(2):
          |        Choice.flip() => resume(true).concat(resume(false))
          |        Stop.stop(s) => s
          |    Console.printLine(v)
          |""".stripMargin,
        Map("lib" -> lib)
      )
      prints(dir, app, lib, "a!b!\n"): Unit
    }

  test("the row of a function that returns a function is its own, and an operation can return one"):
    withTempDir("fixed-multishot-function") { dir =>
      val lib = compile(
        dir,
        "lib",
        """pub multishot effect Pick:
          |    fn pick(f: () -> u64, gs: List of (u64 -> u64)) -> (u64 -> u64)
          |
          |pub fn work(n: u64) -> (u64 -> u64) with Pick =
          |    let f = Pick.pick(() -> n, [(x) -> x.wrappingMul(n)])
          |    (x) -> f(x).wrappingAdd(100)
          |""".stripMargin
      )
      val app = compile(
        dir,
        "app",
        """use lib.{Pick, work}
          |use std.io.Console
          |fn main() -> () with Console =
          |    let v = handle work(3):
          |        Pick.pick(f, gs) =>
          |            let one = resume((x) -> x.wrappingAdd(f()))
          |            one.concat(resume((x) -> gs.fold(x, (y, g) -> g(y))))
          |        return(g) => g(5).show().concat(";")
          |    Console.printLine(v)
          |""".stripMargin,
        Map("lib" -> lib)
      )
      prints(dir, app, lib, "108;115;\n"): Unit
    }

  test("a package exports codata, whose values its importer observes, stages and makes, with an effect of its own"):
    withTempDir("fixed-codata-link") { dir =>
      val lib = compile(
        dir,
        "lib",
        choice + """pub data Step of (E, A):
                   |    Done
                   |    Emit(head: A, rest: Stream of (E, A))
                   |pub codata Stream of (E, A):
                   |    step: Step of (E, A) with E
                   |pub fn range(n: u64) -> Stream of (E, u64) =
                   |    Stream.unfold(0, (i, build) -> if i >= n: Step.Done else: Step.Emit(i, build(i.wrappingAdd(1))))
                   |pub fn mapped(s: Stream of (E, A), f: A -> B with E) -> Stream of (E, B) =
                   |    Stream.unfold(s, (t, build) ->
                   |        match t.step:
                   |            Step.Done => Step.Done
                   |            Step.Emit(a, r) => Step.Emit(f(a), build(r)))
                   |""".stripMargin
      )
      val app = compile(
        dir,
        "app",
        """use lib.{Choice, Step, Stream, range, mapped}
          |use std.io.Console
          |fn ones(n: u64) -> Stream of (E, u64) =
          |    Stream.unfold(n, (k, build) -> if k == 0: Step.Done else: Step.Emit(1, build(k.wrappingSub(1))))
          |rec fn total(s: Stream of (E, u64), acc: u64) -> u64 with E + Diverge =
          |    match s.step:
          |        Step.Done => acc
          |        Step.Emit(a, r) => total(r, acc.wrappingAdd(a))
          |fn main() -> () with Console + Diverge =
          |    Console.printLine(total(range(5) |> mapped((x) -> x.wrappingMul(10)), 0).show())
          |    Console.printLine(total(ones(7) |> mapped((x) -> x.wrappingAdd(1)), 0).show())
          |    let flips = handle total(range(3) |> mapped((x) -> if Choice.flip(): x else: 0), 0):
          |        Choice.flip() => resume(true).wrappingMul(100).wrappingAdd(resume(false))
          |    Console.printLine(flips.show())
          |""".stripMargin,
        Map("lib" -> lib)
      )
      prints(dir, app, lib, "100\n14\n3060300\n"): Unit
    }
