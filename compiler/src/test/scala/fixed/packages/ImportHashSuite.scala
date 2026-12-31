package fixed.packages

import java.io.ByteArrayOutputStream
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}

import fixed.backend.Native
import fixed.cli.Commands
import fixed.driver.PackageCompiler

/** Rule CM7.1.a: what makes a package compiled against another one stale, and what does not. */
class ImportHashSuite extends munit.FunSuite:

  private val root = Path.of("target", "import-hash")

  private val lib =
    """use std.io.Console
      |
      |pub let step: u64 = 3
      |pub fn next(x: u64) -> u64 = x.wrappingAdd(step)
      |pub fn first(a: T, b: T) -> T = a
      |pub fn shown(a: T is Show, b: T) -> String = a.show()
      |pub fn give(consume a: T) -> T = a
      |pub fn say(s: String) -> () with Console = Console.printLine(s)
      |pub fip fn same(x: u64) -> u64 = x
      |fn hidden(x: u64) -> u64 = x
      |
      |pub data Meter:
      |  Meter(n: u64)
      |  prop small: forall (m: Meter) -> m.n >= 0
      |
      |pub data Colour:
      |  Red
      |
      |pub cap Sized:
      |  fn width -> u64
      |  prop wide: forall (s: Self) -> s.width >= 0
      |
      |pub cap Token
      |
      |pub Meter satisfies Sized:
      |  fn width = 1
      |
      |pub data Handle:
      |  Handle(n: u64)
      |
      |pub Handle satisfies Resource of Console:
      |  fn release = Console.printLine(self.n.show())
      |
      |pub effect Log:
      |  fn log(s: String)
      |
      |pub type Length = u64
      |
      |pub fn total(xs: List of u64) -> u64 = 0
      |""".stripMargin

  /** The library with the declaration `text` before the others. */
  private def more(text: String): (String, String) = ("pub let step", s"$text\n\npub let step")

  private val same = List(
    "a comment" -> ("pub let step", "// three\npub let step"),
    "a body" -> ("x.wrappingAdd(step)", "x.wrappingAdd(step).wrappingAdd(1)"),
    "the body of a private function" -> ("fn hidden(x: u64) -> u64 = x", "fn hidden(x: u64) -> u64 = x.wrappingAdd(1)"),
    "a private function more" -> ("fn hidden", "fn more(x: u64) -> u64 = x\nfn hidden"),
    "the body of a member" -> ("fn width = 1", "fn width = 2"),
    "a public function more" -> more("pub fn more(m: Meter) -> u64 = m.n"),
    "a public type more" -> more("pub data Other:\n  Other(m: Meter)"),
    "a public type that must be released" ->
      more(
        "pub data Lock:\n  Lock(n: u64)\n\npub Lock satisfies Resource of Console:\n  fn release = Console.printLine(\"\")"
      ),
    "a public capability more" -> more("pub cap Other extends Show"),
    "a public effect more" -> more("pub effect Other:\n  fn other() -> u64"),
    "a public alias more" -> more("pub type Other = u64"),
    "a satisfaction more, of our own capability" -> more("pub Meter satisfies Token"),
    "the order" -> ("pub cap Token\n", "")
  )

  private val changed = List(
    "the name of a function" -> ("fn next", "fn after"),
    "the name of a parameter" -> ("next(x: u64) -> u64 = x.", "next(y: u64) -> u64 = y."),
    "the type of a parameter" -> ("first(a: T, b: T)", "first(a: T, b: u64)"),
    "a result" -> ("pub fn next(x: u64) -> u64 = x.wrappingAdd(step)", "pub fn next(x: u64) -> bool = x == step"),
    "a bound" -> ("b: T) -> T = a", "b: T is Show) -> T = a"),
    "`consume`" -> ("give(consume a: T)", "give(a: T)"),
    "an effect row" -> ("fn next(x: u64) -> u64 = x", "fn next(x: u64) -> u64 with Console = x"),
    "`fip`" -> ("pub fip fn", "pub fn"),
    "a body that keeps another argument" -> ("-> T = a\npub fn shown", "-> T = b\npub fn shown"),
    "a body that needs no member" -> ("String = a.show()", "String = \"\""),
    "the value of a constant" -> ("step: u64 = 3", "step: u64 = 4"),
    "a field" -> ("  Meter(n: u64)", "  Meter(n: u64, k: u64)"),
    "a variant" -> ("  Red", "  Red\n  Blue"),
    "a prop of a type" -> ("m.n >= 0", "m.n >= 0 && true"),
    "a member" -> ("  fn width -> u64", "  fn width -> u64\n  fn depth -> u64 = 1"),
    "a prop of a capability" -> ("s.width >= 0", "s.width >= 0 && true"),
    "a prop that is assumed" -> ("prop wide", "assume prop wide"),
    "`singular`" -> ("pub cap Token", "pub singular cap Token"),
    "a parent" -> ("pub cap Token", "pub cap Token extends Sized"),
    "a satisfaction that members were derived without" -> more("pub Meter satisfies Show:\n  fn show = \"m\""),
    "a satisfaction that makes a type a resource" ->
      more("pub Meter satisfies Resource of Console:\n  fn release = Console.printLine(\"\")"),
    "the same through our own capability" ->
      more(
        "pub cap Shut extends Resource of Console\n\npub Meter satisfies Shut:\n  fn release = Console.printLine(\"\")"
      ),
    "a type that takes a name that a signature uses" -> more("pub data List of A:\n  Mine(a: A)"),
    "a private satisfaction" -> ("pub Handle satisfies", "Handle satisfies"),
    "an operation" -> ("fn log(s: String)", "fn log(s: String) -> u64"),
    "`linear`" -> ("pub effect", "pub linear effect"),
    "an alias" -> ("Length = u64", "Length = i64"),
    "one that is no longer public" -> ("pub type Length", "type Length")
  )

  private def edited(edit: (String, String)): String =
    assert(lib.contains(edit._1), edit._1)
    if edit == same.last._2 then lib.replace(edit._1, edit._2) + "\n" + edit._1 else lib.replace(edit._1, edit._2)

  private lazy val before = hashes("before", lib)

  private def change(name: String, edit: (String, String)): Option[String] =
    InterfaceTier.changed(before, hashes(name, edited(edit)))

  same.foreach((name, edit) => test(s"same: $name")(assertEquals(change(name, edit), None)))
  changed.foreach((name, edit) => test(s"changed: $name")(assert(change(name, edit).isDefined)))

  test("an importer is given the part that is hashed"):
    val _ = before
    val at = root.resolve("before")
    val app = source(root.resolve("given"), "app", "use lib.next\n", "lib" -> at)
    val part =
      PackageCodec.readManifest(app).flatMap(InterfaceLoader.loadDependencies).fold(e => fail(e.message), _.head)
    val whole = PackageCodec.readInterface(at).fold(e => fail(e.message), identity)
    assertEquals(part, whole.forImporters)
    assertEquals(part.declarations, before)
    assertEquals(part.forImporters, part)

  test("an old importer links with a new body, and not with a new layout"):
    val at = root.resolve("link")
    val app =
      "use std.io.Console\nuse lib.{next, Meter}\nfn main() -> () with Console =\n" +
        "  let m = Meter.Meter(next(1))\n  Console.printLine(m.n.show())\n"
    def built(text: String) = compiled(source(at, "lib", text), at.resolve("lib"))
    def linked = Commands.run(Array("link", s"$at/app", s"$at/lib", "-o", s"$at/exe", "--lock", s"$at/lock"))
    built(lib)
    compiled(source(at, "app", app, "lib" -> at.resolve("lib")), at.resolve("app"))
    assertEquals(quietly(linked), (0, ""))
    assertEquals(Native.run(at.resolve("exe"))._2, "4\n")
    built("// changed\n" + edited(same(1)._2))
    assertEquals(quietly(linked), (0, ""))
    assertEquals(Native.run(at.resolve("exe"))._2, "5\n")
    built(same.collect { case (_, (_, text)) if text.startsWith("pub ") => text }.foldLeft(lib) { (all, text) =>
      all.replaceFirst(
        "pub let step",
        java.util.regex.Matcher.quoteReplacement(text.replace("Other", s"Other${all.length}"))
      )
    })
    assertEquals(quietly(linked), (0, ""))
    assertEquals(Native.run(at.resolve("exe"))._2, "4\n")
    built(lib.replace("  Meter(n: u64)", "  Meter(k: u64, n: u64)"))
    val (status, said) = quietly(linked)
    assert(status != 0 && said.contains("stale dependency lib: `data Meter` has changed since app was compiled"), said)

  test("two importers of two versions go together if the newer one only has more"):
    val at = root.resolve("versions")
    def using(name: String, lib: String): Unit =
      compiled(source(at, "lib", lib), at.resolve(s"lib-$name"))
      val text = s"use lib.next\npub fn $name(x: u64) -> u64 = next(x)\n"
      compiled(source(at, name, text, "lib" -> at.resolve(s"lib-$name")), at.resolve(name))
    def both =
      val app = "use one.one\nuse two.two\npub fn three(x: u64) -> u64 = one(two(x))\n"
      val libs = List("one", "two").map(n => n -> at.resolve(n))
      PackageCompiler.compile(source(at, "app", app, libs*), at.resolve("app")).left.toOption.map(_.message)
    using("one", lib)
    using("two", edited(more("pub fn more(m: Meter) -> u64 = m.n")))
    assertEquals(both, None)
    using("two", lib.replace("step: u64 = 3", "step: u64 = 4"))
    assert(both.exists(_.contains("different versions of `fn step` of `lib`")), both)

  private def hashes(name: String, text: String): Map[String, String] =
    val at = root.resolve(name.replaceAll("\\W+", "-"))
    compiled(source(at, "lib", text), at)
    PackageCodec.readInterface(at).fold(e => fail(e.message), _.forImporters.declarations)

  private def source(at: Path, name: String, text: String, libs: (String, Path)*): Path =
    val dir = Files.createDirectories(at.resolve(s"$name-src"))
    val _ = Files.writeString(dir.resolve("src.fixed"), text)
    val deps = libs.map((n, path) => s""""$n":"${path.toAbsolutePath}"""").mkString(",")
    Files.writeString(
      dir.resolve("fixed.json"),
      s"""{"format":"fixed-package-manifest","version":1,"name":"$name","versionLabel":"0.1.0",""" +
        s""""sources":["src.fixed"],"dependencies":{$deps}}"""
    )

  private def compiled(manifest: Path, out: Path): Unit =
    PackageCompiler.compile(manifest, out).fold(e => fail(e.toString), _ => ())

  private def quietly(status: => Int): (Int, String) =
    val err = ByteArrayOutputStream()
    val code = Console.withOut(ByteArrayOutputStream())(Console.withErr(err)(status))
    (code, err.toString(UTF_8))
