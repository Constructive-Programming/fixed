package fixed.packages

import java.nio.file.{Files, Path}

import fixed.backend.{Backend, Early, Native}

/** Programs without codata that a release link compiles as one from the Core that the packages ship, so that frame cells
  * can borrow across them (`spec/compilation_model.md` Rules CM7.3, CM8.7), and which it links from the packages' LLVM IR
  * instead. [[FusedLinkSuite]] has those with codata.
  */
class RelinkSuite extends fixed.SlowTests, LinkedPackages:

  private val two = "pub data Two:\n    End\n    More(v: String, k: u64, next: Two)\n\n" +
    "rec fn sum(t: Two) -> u64 =\n    match t:\n        Two.End => 0\n" +
    "        Two.More(v, k, n) => k.wrappingAdd(if v == \"\": 1 else: 2).wrappingAdd(sum(n))\n\n"

  private def once(result: String): String =
    "pub fn once(s: String, i: u64) -> u64 =\n    let t = Two.More(s, i % 3, Two.More(s, 1, Two.End))\n" +
      s"    $result\n"

  private val lib = two + once("sum(t).wrappingAdd(sum(t))")

  /** Its `sum` is another function than the library's. */
  private val app = "use lib.{once}\nuse std.io.Console\n\nfn sum(a: u64, b: u64) -> u64 = a.wrappingAdd(b)\n\n" +
    "rec fn go(n: u64, s: String, acc: u64) -> u64 =\n    if n == 0: acc else: go(n - 1, s, sum(acc, once(s, n)))\n\n" +
    "fn main() -> () with Console = Console.printLine(go(100, \"a\".concat(3.show()), 0).show())\n"

  private val printed = "1200\n"

  dir.test("Rule CM8.7: a cell of a library's function borrows its caller's text in a release link, not with `--dev`"):
    at =>
      compile(at, "lib", lib)()
      compile(at, "app", app, List("lib"))()
      val (out, counts) = ran(at, List("app", "lib"))
      assertEquals((out, counts("dups"), counts("frame_allocs")), (printed, 0L, 200L))
      val (dev, before) = ran(at, List("app", "lib"), "--dev")
      assertEquals((dev, before("dups"), before("frame_allocs")), (printed, 200L, 0L))

  /** The library has no operation that aborts: only the function that it is given does. */
  private def leaves(what: String, out: String, body: String): Unit =
    dir.test(s"Rules E3.3, CM6.3: an abort of a function that a library is given leaves $what"): at =>
      val lib = s"pub fn run(f: u64 -> u64 with E) -> u64 with E =\n$body\n"
      compile(at, "lib", lib)()
      compile(
        at,
        "app",
        """use lib.{run}
use std.io.Console

effect Stop:
    fn stop(at: u64) -> !

fn told(x: u64) -> u64 with Console =
    Console.printLine(x.show())
    x

fn seen(x: u64) -> u64 with Console + Stop = if x == 2: Stop.stop(5) else: told(x)

fn main() -> () with Console =
    let n = handle run((x) -> seen(x)):
        Stop.stop(at) => at
        return(x) => x
    Console.printLine(n.show())
""",
        List("lib")
      )()
      for flags <- List(Nil, List("--dev")) do assertEquals(ran(at, List("app", "lib"), flags*)._1, out)

  private val three = "List.Cons(1, List.Cons(2, List.Cons(3, List.Nil)))"

  leaves("its code", "5\n", "    let a = f(2)\n    let b = f(3)\n    a.wrappingAdd(b)")
  leaves("its fold", "1\n5\n", s"    $three.fold(0, (a, x) -> a.wrappingAdd(f(x)))")
  leaves("a list half built", "1\n5\n", s"    $three.map(f).fold(0, (a, x) -> a.wrappingAdd(x))")

  dir.test(
    "Rules E3.6.a, E3.6.j: a failed check in one package aborts to the handler in another, or to that of `main`"
  ): at =>
    val sources = List(
      "lib" -> """pub fn total(xs: List of u8) -> u8 with Overflow = xs.fold(0, (a, x) -> a + x)

pub fn share(a: u64, b: u64) -> u64 with DivideByZero = a / b

pub fn guarded(f: u8 -> u8 with Overflow) -> u8 =
    handle f(200):
        Overflow.overflow() => 7
        return(x) => x
""",
      "app" -> """use lib.{total, share, guarded}
use std.io.Console

fn bytes(x: u8) -> List of u8 = List.Cons(x, List.Cons(100, List.Nil))

fn summed(x: u8) -> u8 =
    handle total(bytes(x)):
        Overflow.overflow() => 5
        return(n) => n

fn shared(b: u64) -> u64 =
    handle share(6, b):
        DivideByZero.divideByZero() => 9
        return(n) => n

fn main() -> () with Console =
    Console.printLine(summed(1).show())
    Console.printLine(summed(200).show())
    Console.printLine(shared(2).show())
    Console.printLine(shared(0).show())
    Console.printLine(guarded((x) -> x + 1).show())
    Console.printLine(guarded((x) -> x + 100).show())
""",
      "bare" -> """use lib.{total}
use std.io.Console

fn main() -> () with Console + Overflow =
    Console.printLine("first")
    Console.printLine(total(List.Cons(200, List.Cons(100, List.Nil))).show())
"""
    )
    for (name, source) <- sources do compile(at, name, source, if name == "lib" then Nil else List("lib"))()
    for flags <- List(Nil, List("--dev")) do
      assertEquals(ran(at, List("app", "lib"), flags*)._1, "101\n5\n3\n9\n201\n7\n")
      assertEquals(link(at, List("bare", "lib"), flags*)._1, 0)
      val (status, out, err) = Native.run(at.resolve("exe"))
      assertEquals((status, out), (101, "first\n"))
      assert(err.contains("fixed: panic: arithmetic overflow at "), err)
      assert(err.contains(".fixed:1:"), err)

    /** The failed check goes to the way out itself, so nothing is tested after one that holds. */
    val code = Files.readString(at.resolve("lib/package.ll")).split("\ndefine ").filter(_.contains("@fx_abort_arith"))
    val share = code.filter(_.takeWhile(_ != '{').contains("share"))
    assert(share.nonEmpty && !share.exists(_.contains("@fx_aborting")), share.mkString)

  dir.test("Rule CM8.7: a chain of packages is one program"): at =>
    compile(at, "lib", lib)()
    compile(
      at,
      "mid",
      "use lib.{once}\n\npub fn twice(s: String, i: u64) -> u64 = once(s, i).wrappingAdd(once(s, i))\n",
      List("lib")
    )()
    compile(at, "app", app.replace("lib.{once}", "mid.{twice}").replace("once(", "twice("), List("lib", "mid"))()
    val (out, counts) = ran(at, List("app", "mid", "lib"))
    assertEquals((out, counts("dups"), counts("frame_allocs")), ("2400\n", 0L, 400L))

  dir.test("Rule CM7.1: a type of a third package in a signature is that type, not a type parameter"): at =>
    val main = "use lib.{Two, sum}\nuse mid.{more}\nuse std.io.Console\n\n" +
      "fn main() -> () with Console = Console.printLine(sum(more(more(Two.End))).show())\n"
    compile(at, "lib", lib.replace("rec fn sum", "pub rec fn sum"))()
    compile(at, "mid", "use lib.{Two}\n\npub fn more(t: Two) -> Two = Two.More(\"a\", 1, t)\n", List("lib"))()
    compile(at, "app", main, List("lib", "mid"))()
    List(Nil, List("--dev")).foreach(flags => assertEquals(ran(at, List("app", "mid", "lib"), flags*)._1, "6\n"))

  dir.test("Rule CM7.1: a declaration that names a type of a package that the importer does not list is an error"):
    at =>
      compile(at, "lib", lib.replace("rec fn sum", "pub rec fn sum"))()
      val mid = "use lib.{Two, sum}\n\npub fn none() -> Two = Two.End\n\npub fn counted(t: Two) -> u64 = sum(t)\n\n" +
        "pub data Held:\n    Held(t: Two)\n\npub fn held() -> Held = Held.Held(Two.End)\n\npub fn one() -> u64 = 1\n"
      compile(at, "mid", mid, List("lib"))()
      def app(of: String, e: String) =
        s"use mid.{$of}\nuse std.io.Console\n\nfn main() -> () with Console = Console.printLine(($e).show())\n"
      List(app("none, counted", "counted(none())"), app("held", "match held():\n        _ => 1")).foreach { source =>
        val (code, errors) = compiled(at, "app", source, List("mid"))
        assert(code == 2 && errors.contains("`Two` of package `lib`"), s"$code $errors")
      }
      compile(at, "app", app("one", "one()"), List("mid"))()
      assertEquals(ran(at, List("app", "mid", "lib"))._1, "1\n")

  dir.test("Rule CM7.1: so is a capability that a type has of such a type"): at =>
    compile(at, "low", "pub data Tag:\n    Tag(n: u64)\n")()
    val mid = "use low.{Tag}\n\npub cap Marks of T:\n    fn mark -> T\n\n" +
      "pub u64 satisfies Marks of Tag:\n    fn mark -> Tag = Tag.Tag(self)\n"
    compile(at, "mid", mid, List("low"))()
    val app = "use mid.{Marks}\n\nfn main() -> () = ()\n"
    val (code, errors) = compiled(at, "app", app, List("mid"))
    assert(code == 2 && errors.contains("`Tag` of package `low`"), s"$code $errors")
    compile(at, "app", app, List("mid", "low"))()

  dir.test("Rule CM8.7: a closure that a copy of its caller does without is no hindrance"): at =>
    compile(at, "lib", lib)()
    val twice = app.replace("fn main", "fn twice(f: u64 -> u64, x: u64) -> u64 = f(f(x))\n\nfn main")
      .replace("go(100, \"a\".concat(3.show()), 0)", "twice((x) -> go(x, \"a\".concat(3.show()), 0), 100)")
    compile(at, "app", twice, List("lib"))()
    val (out, counts) = ran(at, List("app", "lib"))
    assertEquals((out, counts("dups"), counts("frame_allocs")), ("14400\n", 0L, 2600L))

  dir.test("Rule MM11.5: a function that builds its result in the cells it is given does so in such a program too"):
    at =>
      val bump = "\npub rec fn bump(t: Two) -> Two =\n    match t:\n        Two.End => Two.End\n" +
        "        Two.More(v, k, n) => Two.More(v, k.wrappingAdd(1), bump(n))\n\n" +
        "pub rec fn many(n: u64) -> Two = if n == 0: Two.End else: Two.More(n.show(), n, many(n - 1))\n\n" +
        "pub fn total(t: Two) -> u64 = sum(t)\n"
      compile(at, "lib", lib + bump)()
      val rounds = "rec fn rounds(n: u64, t: Two) -> u64 = if n == 0: total(t) else: rounds(n - 1, bump(t))\n\nfn main"
      compile(
        at,
        "app",
        app.replace("{once}", "{once, bump, many, total, Two}").replace("fn main", rounds)
          .replace(", 0).show())", ", 0).wrappingAdd(rounds(50, many(20))).show())"),
        List("lib")
      )()
      val (out, counts) = ran(at, List("app", "lib"))
      val (dev, before) = ran(at, List("app", "lib"), "--dev")
      assertEquals(out, "2450\n", "1200, and 210 + 40 + 20 * 50")
      assertEquals(dev, out)
      assertEquals(counts("frame_allocs"), 200L)
      assertEquals(counts("allocs"), before("allocs") - 200)
      assert(counts("reuse_excl") >= before("reuse_excl"), "the callers are in sight now")

  private def built(at: Path, lib: String, app: String, flags: List[String] = Nil): Unit =
    compile(at, "lib", lib, flags = flags)()
    compile(at, "app", app, List("lib"))()

  /** Each program prints what it did, and the library's cells own what they hold. */
  private def asBefore(why: String, lib: String = lib, flags: List[String] = Nil)(change: Path => Unit =
    _ => ()): Unit =
    dir.test(s"Rule CM8.7: linked from LLVM IR: $why"): at =>
      built(at, lib, app, flags)
      change(at)
      val (got, counts) = ran(at, List("app", "lib"))
      val (same, before) = ran(at, List("app", "lib"), "--dev")
      assertEquals((got, same), (printed, printed))
      assertEquals(counts.removedAll(times), before.removedAll(times))

  private val times = List("peak_rss_kb", "wall_ns")

  asBefore("a package ships no bodies")(at => compile(at, "lib", lib)(ships = false))
  asBefore("a body tier of version 1"): at =>
    val p = PackageCodec.readPackage(at.resolve("lib")).fold(e => fail(e.message), identity)
    val _ = PackageCodec.writePackage(at.resolve("lib"), p.copy(body = p.body.map(_.copy(fuse = None))))
    assert(Files.readString(at.resolve("lib/body.json")).contains("\"version\":1"))
  for version <- List(2, 3) do
    asBefore(s"a body tier of version $version, which an older compiler wrote"): at =>
      val file = at.resolve("lib/body.json")
      val _ = Files.writeString(file, Files.readString(file).replace("\"version\":4", s"\"version\":$version"))
  asBefore("the LLVM IR is not the one the Core was shipped with"): at =>
    val ll = at.resolve("lib/package.ll")
    val _ = Files.writeString(ll, Files.readString(ll) + "; changed\n")
  asBefore("the body tier is missing")(at => Files.delete(at.resolve("lib/body.json")))
  asBefore("a package built in another mode", flags = List("--no-frames"))()
  asBefore("lanes", two + once("let (a, b) = par (sum(t), sum(t))\n    a.wrappingAdd(b)"))()
  asBefore(
    "the program runs a `fip fn`",
    two + "fip fn same(x: u64) -> u64 = x\n\n" + once("same(sum(t).wrappingAdd(sum(t)))")
  )()

  /** Each program prints what it did, and no cell of the library owns a text: it borrows that of its caller. */
  private def asOne(
      what: String,
      lib: String = lib,
      app: String = app,
      out: String = printed,
      cells: Long = 200
  ): Unit =
    dir.test(s"Rule CM8.7: one program: $what"): at =>
      built(at, lib, app)
      val (got, counts) = ran(at, List("app", "lib"))
      assertEquals((got, ran(at, List("app", "lib"), "--dev")._1), (out, out))
      assertEquals((counts("dups"), counts("frame_allocs")), (0L, cells))

  asOne(
    "a `fip fn` that it does not run",
    lib + "\nfip fn same(x: u64) -> u64 = x\n\npub fn one() -> u64 = same(1)\n"
  )
  asOne(
    "a closure that is chosen as the program runs",
    app = app.replace("fn main", "data Job:\n    Job(run: u64 -> u64)\n\nfn main").replace(
      "Console.printLine(go(100, \"a\".concat(3.show()), 0).show())",
      "\n    let s = \"a\".concat(3.show())\n" +
        "    let j = if s == \"b\": Job.Job((x) -> x) else: Job.Job((x) -> go(x, s, 0))\n" +
        "    Console.printLine(match j:\n        Job.Job(f) => f(100).show())"
    )
  )
  asOne(
    "no cell that borrows",
    two + "pub fn once(s: String, i: u64) -> u64 = if s == \"\": i else: i % 3\n",
    out = "100\n",
    cells = 0
  )
  asOne(
    "a function that may not end",
    lib + "\npub rec fn forever(n: u64) -> u64 with Diverge = forever(n.wrappingAdd(1))\n"
  )
  asOne(
    "a clone that owns a whole list",
    lib + "\nrec fn bump(t: Two) -> Two =\n    match t:\n        Two.End => Two.End\n" +
      "        Two.More(v, k, n) => Two.More(v, k.wrappingAdd(1), bump(n))\n\n" +
      "pub fn three(s: String) -> u64 = sum(bump(bump(Two.More(s, 1, Two.More(s, 2, Two.End)))))\n"
  )

  dir.test("Rule MM17.1: lanes fill the arrays of such a program where they did before"): at =>
    compile(at, "lib", lib)()
    compile(at, "app", app, List("lib"))()
    val sites = (ir: String) => ir.linesIterator.count(_.contains("call ptr @fx_lanes("))
    val before = List("app", "lib").map(p => sites(Files.readString(at.resolve(s"$p/package.ll")))).sum
    val ir =
      fixed.driver.PackageCompiler.relinked(
        List("app", "lib").map(at.resolve),
        internal = true
      ).toOption.flatten.get.ir
    assertEquals((before, sites(ir)), (1, 1), "the digits of a number")

  dir.test("Rule CM7.3: a link that reads a body tier refuses one that does not fit its package"): at =>
    compile(at, "lib", lib)()
    compile(at, "app", app, List("lib"))()
    val file = at.resolve("lib/body.json")
    val text = Files.readString(file)
    def refused(why: String, changed: String) =
      assertNotEquals(changed, text, why)
      val _ = Files.writeString(file, changed)
      val (code, errors) = link(at, List("app", "lib"))
      assert(code != 0 && errors.contains("error[L001]"), s"$why: $code $errors")
      assertEquals(link(at, List("app", "lib"), "--dev")._1, 0, why)
    refused("another function", text.replace("\"once\"", "\"ones\""))
    refused("not JSON", text.dropRight(20))
    refused("a version to come", text.replace("\"version\":4", "\"version\":5"))
    Files.delete(file)
    val missing = fixed.driver.PackageCompiler.relinked(List("app", "lib").map(at.resolve), internal = true)
    assertEquals(missing, Left(PackageError.MissingBodyTier(file)))
    val _ = Files.writeString(file, text)
    assertEquals(link(at, List("app", "lib"))._1, 0)

  dir.test("Rule CM7.3: a function that is not the one its hash is of makes a body tier stale"): at =>
    compile(at, "lib", lib)()
    val p = PackageCodec.readPackage(at.resolve("lib")).fold(e => fail(e.message), identity)
    val wrong = p.body.map(b => b.copy(bodies = b.bodies.map(_.copy(bodyHash = "0"))))
    val _ = PackageCodec.writePackage(at.resolve("lib"), p.copy(body = wrong))
    assert(PackageCodec.readPackage(at.resolve("lib")).left.exists(_.message.contains("does not match its bodyHash")))

  dir.test("Rule CM8.7: packages are one program only if it has one `main` and everything that it runs"): at =>
    built(at, lib, app)
    val parts = List("app", "lib").map(p => body(at, p).fuse.get.early)
    val (a, l) = (parts.head, parts.last)
    val unit =
      fixed.driver.CompilationUnit(fixed.source.SourceFile("link", ""), typing = Some(fixed.typer.TyperPhase.prelude))
    def one(of: Early*) = Backend.fused(of.toList, p => unit.copy(packageName = p), internal = true)
    assertEquals(one(a, l).map(_ => ()), Right(()))
    assertEquals(one(a, l), one(l, a), "in any order")
    val cut = l.copy(fns = l.fns.filterNot(_.name == "sum"))
    assert(one(a, cut).left.exists(_.contains("sum")), "a function that is not there")
    assert(one(a).left.exists(_.contains("once")), "a package that is not there")
    assertEquals(one(l), Left("there is not one `main`"))
    assertEquals(one(a, l, a.copy(pkg = "other")), Left("there is not one `main`"), "two of them")
