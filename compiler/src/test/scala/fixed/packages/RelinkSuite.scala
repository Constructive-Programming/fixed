package fixed.packages

import java.io.ByteArrayOutputStream
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}

import fixed.backend.{Backend, Native, Relink}
import fixed.cli.{Commands, CommonOptions, LinkCli, ShipConfig}

/** Which programs of several packages a release link compiles again from the Core that the packages ship, so that frame
  * cells can borrow across them (`spec/compilation_model.md` Rules CM7.3, CM8.7), and that every other one is linked from
  * the packages' LLVM IR as before.
  */
class RelinkSuite extends fixed.SlowTests:

  private val dir = FunFixture[Path](
    _ => Files.createTempDirectory("fixed-relink"),
    d => Files.walk(d).sorted(java.util.Comparator.reverseOrder()).forEach(Files.delete(_))
  )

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

  private def quiet(f: => Int): (Int, String) =
    val err = ByteArrayOutputStream()
    (Console.withOut(ByteArrayOutputStream())(Console.withErr(err)(f)), err.toString(UTF_8))

  private def compile(at: Path, name: String, source: String, deps: List[String] = Nil, flags: List[String] = Nil)(
      ships: Boolean = true
  ): Unit =
    val src = Files.createDirectories(at.resolve(s"$name-src"))
    val of = deps.map(d => s"\"$d\":\"${at.resolve(d)}\"").mkString("{", ",", "}")
    val _ = Files.writeString(src.resolve("src.fixed"), source)
    val _ = Files.writeString(
      src.resolve("fixed.json"),
      s"""{"format":"fixed-package-manifest","version":1,"name":"$name","versionLabel":"0.1.0",""" +
        s""""sources":["src.fixed"],"dependencies":$of,"ship-bodies":$ships}"""
    )
    val args = List("compile", src.toString, "-o", at.resolve(name).toString) ++ flags
    val (code, errors) = quiet(Commands.run(args.toArray))
    assertEquals(code, 0, errors)

  private def link(at: Path, packages: List[String], flags: String*): (Int, String) =
    val args = "link" :: packages.map(at.resolve(_).toString) ++
      List("-o", at.resolve("exe").toString, "--lock", at.resolve("lock").toString) ++ flags
    quiet(LinkCli.run(args, CommonOptions(), ShipConfig(stats = true)))

  /** What the linked program prints, and its counters. */
  private def ran(at: Path, packages: List[String], flags: String*): (String, Map[String, Long]) =
    val (code, errors) = link(at, packages, flags*)
    assertEquals(code, 0, errors)
    ran(at.resolve("exe"))

  private def ran(exe: Path): (String, Map[String, Long]) =
    val (status, out, err) = Native.run(exe)
    assertEquals(status, 0, err)
    val counts = Native.counters(err)
    assertEquals(counts("allocs"), counts("frees"), err)
    assertEquals(counts("frame_allocs"), counts("frame_frees"), err)
    (out, counts)

  private def body(at: Path, pkg: String): BodyTier =
    PackageCodec.readPackage(at.resolve(pkg)).fold(e => fail(e.message), _.body.get)

  private def part(b: BodyTier): Relink.Part =
    Relink.Part(b.pkg, b.bodies.map(f => f.symbol -> f.fn), b.link.get.origins)

  dir.test("Rule CM8.7: a cell of a library's function borrows its caller's text in a release link, not with `--dev`"):
    at =>
      compile(at, "lib", lib)()
      compile(at, "app", app, List("lib"))()
      val (out, counts) = ran(at, List("app", "lib"))
      assertEquals((out, counts("dups"), counts("frame_allocs")), (printed, 0L, 200L))
      val (dev, before) = ran(at, List("app", "lib"), "--dev")
      assertEquals((dev, before("dups"), before("frame_allocs")), (printed, 200L, 0L))

      /** What the borrowing alone gives: the same program with none. */
      val parts = List("app", "lib").map(p => part(body(at, p)))
      val ir = Backend.relinked(parts, internal = true, loans = false).get
      val exe = Backend.ship(ir, at.resolve("owning"), checks = true, stats = true).fold(d => fail(d.message), identity)
      val (owning, held) = ran(exe)
      assertEquals((owning, held("dups"), held("frame_allocs")), (printed, 200L, 0L))
      val checked = Backend.relinked(parts, internal = true).get
      val (again, _) =
        ran(Backend.ship(checked, at.resolve("checked"), checks = true, stats = true).fold(
          d => fail(d.message),
          identity
        ))
      assertEquals(again, printed)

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

  /** Each program prints what it did, and the library's cells own what they hold. */
  private def asBefore(
      why: String,
      lib: String = lib,
      app: String = app,
      out: String = printed,
      flags: List[String] = Nil
  )(
      change: Path => Unit = _ => ()
  ): Unit =
    dir.test(s"Rule CM8.7: linked from LLVM IR as before: $why"): at =>
      compile(at, "lib", lib, flags = flags)()
      compile(at, "app", app, List("lib"))()
      change(at)
      val (got, counts) = ran(at, List("app", "lib"))
      assertEquals(got, out)
      val (same, before) = ran(at, List("app", "lib"), "--dev")
      assertEquals(same, out)
      assertEquals(counts.removedAll(times), before.removedAll(times))

  private val times = List("peak_rss_kb", "wall_ns")

  asBefore("a package ships no bodies")(at => compile(at, "lib", lib)(ships = false))
  asBefore("a body tier of version 1"): at =>
    val p = PackageCodec.readPackage(at.resolve("lib")).fold(e => fail(e.message), identity)
    val _ = PackageCodec.writePackage(at.resolve("lib"), p.copy(body = p.body.map(_.copy(link = None))))
    assert(Files.readString(at.resolve("lib/body.json")).contains("\"version\":1"))
  asBefore("the LLVM IR is not the one the bodies were shipped with"): at =>
    val ll = at.resolve("lib/package.ll")
    val _ = Files.writeString(ll, Files.readString(ll) + "; changed\n")
  asBefore("the body tier is missing")(at => Files.delete(at.resolve("lib/body.json")))
  asBefore("a package built in another mode", flags = List("--no-frames"))()
  asBefore("a private `fip fn`", lib + "\nfip fn same(x: u64) -> u64 = x\n\npub fn one() -> u64 = same(1)\n")()
  asBefore(
    "a closure that is chosen as the program runs",
    lib,
    app.replace("fn main", "data Job:\n    Job(run: u64 -> u64)\n\nfn main").replace(
      "Console.printLine(go(100, \"a\".concat(3.show()), 0).show())",
      "\n    let s = \"a\".concat(3.show())\n" +
        "    let j = if s == \"b\": Job.Job((x) -> x) else: Job.Job((x) -> go(x, s, 0))\n" +
        "    Console.printLine(match j:\n        Job.Job(f) => f(100).show())"
    )
  )(at => assertEquals(body(at, "app").link, None))
  asBefore(
    "no cell would borrow",
    two + "pub fn once(s: String, i: u64) -> u64 = if s == \"\": i else: i % 3\n",
    out = "100\n"
  )()
  asBefore(
    "lanes",
    two + once("let (a, b) = par (sum(t), sum(t))\n    a.wrappingAdd(b)")
  )()

  asBefore(
    "a function that may not end",
    lib + "\npub rec fn forever(n: u64) -> u64 with Diverge = forever(n.wrappingAdd(1))\n"
  )()

  asBefore(
    "a clone that owns a whole list",
    lib + "\nrec fn bump(t: Two) -> Two =\n    match t:\n        Two.End => Two.End\n" +
      "        Two.More(v, k, n) => Two.More(v, k.wrappingAdd(1), bump(n))\n\n" +
      "pub fn three(s: String) -> u64 = sum(bump(bump(Two.More(s, 1, Two.More(s, 2, Two.End)))))\n"
  )(at => assertEquals(body(at, "lib").link, None))

  dir.test("Rule MM17.1: lanes fill the arrays of such a program where they did before"): at =>
    compile(at, "lib", lib)()
    compile(at, "app", app, List("lib"))()
    val sites = (ir: String) => ir.linesIterator.count(_.contains("call ptr @fx_lanes("))
    val before = List("app", "lib").map(p => sites(Files.readString(at.resolve(s"$p/package.ll")))).sum
    val ir = Backend.relinked(List("app", "lib").map(p => part(body(at, p))), internal = true).get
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
    refused("a version to come", text.replace("\"version\":2", "\"version\":3"))
    refused("no link tier", text.replace("\"link\"", "\"lint\""))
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
    compile(at, "lib", lib)()
    compile(at, "app", app, List("lib"))()
    val (a, l) = (part(body(at, "app")), part(body(at, "lib")))
    val fns = Relink(List(a, l)).get.fns.map(_.name)
    assertEquals(fns.filter(_.startsWith("sum")).sorted, List("sum", "sum:lib"))
    assertEquals(Relink(List(l, a)).get.fns.map(_.name).toSet, fns.toSet)
    assertEquals(Relink(List(a)), None, "a package that is not there")
    assertEquals(Relink(List(l)), None, "no `main`")
    assertEquals(Relink(List(a, l, a.copy(pkg = "other"))), None, "two of them")
    assertEquals(
      Relink(List(a, l.copy(fns = l.fns.filterNot(_._2.name == "sum")))),
      None,
      "a function that is not there"
    )
