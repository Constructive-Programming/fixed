package fixed.packages

import java.io.ByteArrayOutputStream
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}

import fixed.backend.Native
import fixed.cli.{Commands, CommonOptions, LinkCli, ShipConfig}

/** Packages that a test compiles from source, links and runs. */
trait LinkedPackages extends munit.FunSuite:

  protected val dir = FunFixture[Path](
    _ => Files.createTempDirectory("fixed-relink"),
    d => Files.walk(d).sorted(java.util.Comparator.reverseOrder()).forEach(Files.delete(_))
  )

  protected def quiet(f: => Int): (Int, String) =
    val err = ByteArrayOutputStream()
    (Console.withOut(ByteArrayOutputStream())(Console.withErr(err)(f)), err.toString(UTF_8))

  protected def compile(at: Path, name: String, source: String, deps: List[String] = Nil, flags: List[String] = Nil)(
      ships: Boolean = true
  ): Unit =
    val (code, errors) = compiled(at, name, source, deps, flags, ships)
    assertEquals(code, 0, errors)

  /** The exit status and the messages of a compile of package `name`. */
  protected def compiled(
      at: Path,
      name: String,
      source: String,
      deps: List[String],
      flags: List[String] = Nil,
      ships: Boolean = true
  ): (Int, String) =
    val src = Files.createDirectories(at.resolve(s"$name-src"))
    val of = deps.map(d => s"\"$d\":\"${at.resolve(d)}\"").mkString("{", ",", "}")
    val _ = Files.writeString(src.resolve("src.fixed"), source)
    val _ = Files.writeString(
      src.resolve("fixed.json"),
      s"""{"format":"fixed-package-manifest","version":1,"name":"$name","versionLabel":"0.1.0",""" +
        s""""sources":["src.fixed"],"dependencies":$of,"ship-bodies":$ships}"""
    )
    val args = List("compile", src.toString, "-o", at.resolve(name).toString) ++ flags
    quiet(Commands.run(args.toArray))

  protected def link(at: Path, packages: List[String], flags: String*): (Int, String) =
    val args = "link" :: packages.map(at.resolve(_).toString) ++
      List("-o", at.resolve("exe").toString, "--lock", at.resolve("lock").toString) ++ flags
    quiet(LinkCli.run(args, CommonOptions(), ShipConfig(stats = true)))

  /** What the linked program prints, and its counters. */
  protected def ran(at: Path, packages: List[String], flags: String*): (String, Map[String, Long]) =
    val (code, errors) = link(at, packages, flags*)
    assertEquals(code, 0, errors)
    ran(at.resolve("exe"))

  protected def ran(exe: Path): (String, Map[String, Long]) =
    val (status, out, err) = Native.run(exe)
    assertEquals(status, 0, err)
    val counts = Native.counters(err)
    assertEquals(counts("allocs"), counts("frees"), err)
    assertEquals(counts("frame_allocs"), counts("frame_frees"), err)
    (out, counts)

  protected def body(at: Path, pkg: String): BodyTier =
    PackageCodec.readPackage(at.resolve(pkg)).fold(e => fail(e.message), _.body.get)
