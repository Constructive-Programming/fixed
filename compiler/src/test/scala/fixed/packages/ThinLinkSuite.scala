package fixed.packages

import java.nio.file.{Files, Path}

import scala.jdk.CollectionConverters.*

import fixed.cli.{CommonOptions, LinkCli, ShipConfig}

/** What a release link uses again of an earlier one, and that it gives the same executable without it
  * (`spec/compilation_model.md` Rule CM8.9).
  */
class ThinLinkSuite extends fixed.SlowTests, LinkedPackages:

  private def lib(k: Int, more: String = "") = "pub data Two:\n    End\n    More(v: String, k: u64, next: Two)\n\n" +
    "rec fn sum(t: Two) -> u64 =\n    match t:\n        Two.End => 0\n" +
    "        Two.More(v, k, n) => k.wrappingAdd(if v == \"\": 1 else: 2).wrappingAdd(sum(n))\n\n" +
    "pub fn once(s: String, i: u64) -> u64 =\n    let t = Two.More(s, i % 3, Two.More(s, 1, Two.End))\n" +
    "    sum(t).wrappingAdd(sum(t))\n\n" +
    s"pub fn plus(n: u64) -> u64 = n.wrappingAdd($k)\n\n" +
    s"pub fn through(n: u64, f: u64 -> u64) -> u64 = f(f(n))$more\n"

  private def app(k: Int, more: String = "") = "use lib.{once, plus, through}\nuse std.io.Console\n\n" +
    "rec fn go(n: u64, s: String, acc: u64) -> u64 =\n    if n == 0: acc else: go(n - 1, s, plus(acc.wrappingAdd(once(s, n))))\n\n" +
    s"fn main() -> () with Console =\n    let n = through(go(10, \"a\", $k), (x) -> x.wrappingMul(3))$more\n" +
    "    Console.printLine(n.show())\n"

  /** What a program of these prints. */
  private def prints(lib: Int, app: Int): String = s"${9 * (120 + 10 * lib + app)}\n"

  private val both = List("app", "lib")
  private val (kept, made) = ((true, true), (false, false))

  /** How each unit of a link came by its bitcode and its object, or none if the link had no units; the program is run. */
  private def units(at: Path, printed: String, config: ShipConfig = ShipConfig(stats = true))
      : Map[String, (Boolean, Boolean)] =
    val args = ("link" :: both.map(at.resolve(_).toString)) ++
      List("-o", at.resolve("exe").toString, "--lock", at.resolve("lock").toString)
    val (code, said) = quiet(LinkCli.run(args, CommonOptions(), config))
    assertEquals(code, 0, said)
    if config.stats then assertEquals(ran(at.resolve("exe"))._1, printed)
    said.linesIterator.collect { case s"link: $unit: bitcode $b, object $o" =>
      unit -> (b == "kept", o == "kept")
    }.toMap

  private def bytes(file: Path): Seq[Byte] = Files.readAllBytes(file).toSeq
  private def store(at: Path): Path = at.resolve("app/link")
  private def files(at: Path): List[Path] = Files.list(store(at)).iterator.asScala.toList.sorted

  private def build(at: Path, l: String = lib(0), a: String = app(0), flags: List[String] = Nil): Unit =
    compile(at, "lib", l, flags = flags)()
    compile(at, "app", a, List("lib"), flags)()

  /** The same of packages compiled as one and of packages that are linked as they were compiled. */
  private def each(name: String)(test: (Path, List[String]) => Unit): Unit =
    List("compiled as one" -> Nil, "linked as compiled" -> List("--no-fusion")).foreach { (how, flags) =>
      dir.test(s"Rule CM8.9: $name, $how")(at => test(at, flags))
    }

  each("a link makes again only what an edit changes, and the executable is that of a first link"): (at, flags) =>
    build(at, flags = flags)
    val first = units(at, prints(0, 0))
    assertEquals(first.removed("fx-runtime").values.toSet, Set(made))
    val original = bytes(at.resolve("exe"))
    assertEquals(units(at, prints(0, 0)).values.toSet, Set(kept))
    assertEquals(bytes(at.resolve("exe")), original)

    compile(at, "app", app(7), List("lib"), flags)()
    val client = units(at, prints(0, 7))
    val inlined = if flags.isEmpty then kept else (true, false)
    assertEquals(
      client.removed("fx-calls"),
      Map("app" -> made, "lib" -> inlined, "fx-runtime" -> kept),
      "a library linked as compiled inlines the client's closure"
    )
    val edited = bytes(at.resolve("exe"))
    assertNotEquals(edited, original)

    compile(at, "lib", lib(5), flags = flags)()
    val library = units(at, prints(5, 7))
    assertEquals(
      (library("app"), library("lib"), library("fx-runtime")),
      ((true, false), made, kept),
      "the client has `plus` inlined"
    )

    compile(at, "lib", lib(0), flags = flags)()
    assertEquals(units(at, prints(0, 7)).values.toSet, Set(kept), "an edit that is undone")
    assertEquals(bytes(at.resolve("exe")), edited)
    files(at).foreach(Files.delete)
    assertEquals(units(at, prints(0, 7)).removed("fx-runtime").values.toSet, Set(made))
    assertEquals(bytes(at.resolve("exe")), edited, "nothing kept")

  dir.test("Rule CM8.9: modules with the same LLVM IR keep a file each, since it has the name of its unit"): at =>
    val same = "@own = internal constant i64 7\n@llvm.used = appending global [1 x ptr] [ptr @own]\n"
    val modules = ("app" -> "define i8 @fx_u_main() {\n  ret i8 0\n}\n") :: List("one", "two").map(_ -> same)
    def kept = fixed.backend.ThinLink(modules, at.resolve("exe"), at.resolve("link")).get.map(_.kept).toSet
    assertEquals(kept, Set(false))
    val first = bytes(at.resolve("exe"))
    assertEquals(kept, Set(true))
    assertEquals(bytes(at.resolve("exe")), first)

  each("a closure more in the client leaves the library as it was"): (at, flags) =>
    build(at, flags = flags)
    val _ = units(at, prints(0, 0))
    val more = "\n        .wrappingAdd(through(1, (x) -> x.wrappingMul(0)))"
    compile(at, "app", app(0, more), List("lib"), flags)()
    val now = units(at, prints(0, 0))
    assertEquals((now("app"), now("lib")._1), (made, true))

  each("what is kept and not whole is made again"): (at, flags) =>
    build(at, flags = flags)
    val _ = units(at, prints(0, 0))
    val (whole, all) = (bytes(at.resolve("exe")), files(at))
    val harms = List[(String, Path => Unit)](
      "empty" -> (f => { val _ = Files.write(f, Array.empty[Byte]) }),
      "cut" -> (f => { val _ = Files.write(f, Files.readAllBytes(f).dropRight(1)) }),
      "changed" ->
        (f => {
          val b = Files.readAllBytes(f); b(b.length / 2) = (b(b.length / 2) ^ 1).toByte; val _ = Files.write(f, b)
        }),
      "gone" -> Files.delete,
      "a directory" -> (f => { Files.delete(f); val _ = Files.createDirectory(f) })
    )
    harms.foreach { (how, harm) =>
      all.foreach(harm)
      assertEquals(units(at, prints(0, 0)).removed("fx-runtime").values.toSet, Set(made), how)
      assertEquals(bytes(at.resolve("exe")), whole, how)
    }

  dir.test("Rule CM8.9: a store that cannot be written keeps nothing, and the link is done"): at =>
    build(at)
    val _ = Files.writeString(store(at), "")
    (1 to 2).foreach(_ => assertEquals(units(at, prints(0, 0))("app"), made))

  dir.test("Rule CM8.9: a full store loses the files of links used longest ago, and nothing else"): at =>
    build(at)
    val _ = units(at, prints(0, 0))
    val mine = files(at).toSet
    def old(file: Path): Path = Files.setLastModifiedTime(file, java.nio.file.attribute.FileTime.fromMillis(0))
    def name(k: Int) = f"$k%064x"
    val entries = (1 to 1030).map(k => old(Files.writeString(store(at).resolve(name(k)), ""))).toSet
    val outside = old(Files.writeString(at.resolve("outside"), "outside"))
    val others = List("notes.txt", "1234.part", name(1) + ".part", name(2).toUpperCase + "A", "a" * 63)
      .map(n => old(Files.writeString(store(at).resolve(n), n)))
    val linked = Files.createSymbolicLink(store(at).resolve(name(2000)), outside)
    val folder = old(Files.createDirectory(store(at).resolve(name(2001))))
    assertEquals(units(at, prints(0, 0)).values.toSet, Set(kept))
    val now = files(at).toSet
    assertEquals((now & (entries ++ mine)).size, 1024)
    assert(mine.subsetOf(now), "the files used last")
    others.foreach(f => assertEquals(Files.readString(f), f.getFileName.toString))
    assert(Files.isSymbolicLink(linked) && Files.isDirectory(folder))
    assertEquals(Files.readString(outside), "outside")
    assertEquals(units(at, prints(0, 0)).values.toSet, Set(kept))

  dir.test("Rule CM8.9: a store that is a symbolic link is not read and not written, and the link is done"): at =>
    build(at)
    val first = units(at, prints(0, 0))
    val whole = bytes(at.resolve("exe"))
    val away = Files.move(store(at), at.resolve("away"))
    val _ = Files.createSymbolicLink(store(at), away)
    (1 to 1030).foreach(k => Files.writeString(away.resolve(f"$k%064x"), ""))
    def state = Files.list(away).iterator.asScala.map(f => f -> Files.getLastModifiedTime(f)).toMap
    val before = state
    (1 to 2).foreach(_ => assertEquals(units(at, prints(0, 0)).removed("fx-runtime"), first.removed("fx-runtime")))
    assertEquals(bytes(at.resolve("exe")), whole)
    assertEquals(state, before)
    Files.delete(store(at))
    val _ = Files.move(away, store(at))
    assertEquals(units(at, prints(0, 0)).values.toSet, Set(kept), "the same files in a folder of their own")

  dir.test("Rule CM8.9: links at the same time use one store"): at =>
    build(at)
    val one = units(at, prints(0, 0))
    val whole = bytes(at.resolve("exe"))
    files(at).foreach(Files.delete)
    val outs = (1 to 4).map(i => at.resolve(s"exe$i"))
    val links = outs.map(o =>
      new Thread(() =>
        val args = ("link" :: both.map(at.resolve(_).toString)) ++ List("-o", o.toString, "--lock", s"$o.lock")
        val _ = LinkCli.run(args, CommonOptions(), ShipConfig(stats = true))
      )
    )
    links.foreach(_.start())
    links.foreach(_.join())
    outs.foreach(o => assertEquals(bytes(o), whole))
    assertEquals(units(at, prints(0, 0)).keySet -> units(at, prints(0, 0)).values.toSet, one.keySet -> Set(kept))

  dir.test("Rule CM8.9: the options of a link and the compiler it calls are part of what a file is made from"): at =>
    build(at)
    val clang = at.resolve("clang")
    val _ = Files.writeString(clang, "#!/bin/sh\nexec clang -fno-unwind-tables \"$@\"\n")
    assert(clang.toFile.setExecutable(true))
    val ways = List(
      ShipConfig(stats = true),
      ShipConfig(stats = true, cpu = Some("x86-64-v3")),
      ShipConfig(stats = true, compiler = Some(clang.toString))
    )
    ways.foreach(config => assertEquals(units(at, prints(0, 0), config)("lib"), made, s"$config"))
    ways.foreach(config =>
      assertEquals(units(at, prints(0, 0), config).values.toSet, Set(kept), s"$config")
    )
    val before = files(at).toSet
    val _ = units(at, "", ShipConfig())
    assertEquals((files(at).toSet -- before).size, 2 * List("app", "lib", "fx-runtime").size - 1, "without counters")

  dir.test("Rule CM8.9: without `ld.lld`, with `--dev` and with `--save-temps` a link keeps nothing"): at =>
    build(at)
    val clang = at.resolve("clang")
    val _ = Files.writeString(
      clang,
      "#!/bin/sh\ncase \"$*\" in *-fuse-ld=lld*) exit 1;; esac\nexec clang \"$@\"\n"
    )
    assert(clang.toFile.setExecutable(true))
    List(
      ShipConfig(stats = true, compiler = Some(clang.toString)),
      ShipConfig(stats = true, dev = true),
      ShipConfig(stats = true, saveTemps = true)
    ).foreach { config =>
      assertEquals(units(at, prints(0, 0), config), Map.empty, s"$config")
      assert(!Files.exists(store(at)), s"$config")
      if config.saveTemps then
        val saved = Files.list(at).iterator.asScala.map(_.getFileName.toString).filter(_.matches("exe.*[.]ll")).toList
        assertEquals(saved.size, 1, s"one module: $saved")
    }
