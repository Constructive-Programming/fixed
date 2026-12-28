package fixed.packages

import java.io.ByteArrayOutputStream
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}

import fixed.Main
import fixed.backend.Native
import fixed.cli.CommonOptions
import fixed.linker.LinkCli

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
    val (status, errors) = quiet(Main.run(Array("compile", src.toString, "-o", out.toString)))
    assertEquals(status, 0, errors)
    out

  private def prints(dir: Path, app: Path, lib: Path, expected: String): Unit =
    val exe = dir.resolve("app.bin")
    val link = List("link", app.toString, lib.toString, "-o", exe.toString, "--lock", dir.resolve("l").toString)
    val (code, errors) = quiet(LinkCli.run(link, CommonOptions(), stats = true))
    assertEquals(code, 0, errors)
    val (status, out, err) = Native.run(exe)
    assertEquals((status, out), (0, expected), err)
    val counts = Native.counters(err)
    assertEquals(counts.get("allocs"), counts.get("frees"), s"leak: $err")
    assertEquals(counts.get("frame_allocs"), counts.get("frame_frees"), s"frame leak: $err")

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
      prints(dir, app, lib, "3\n")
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
      prints(dir, app, lib, "3\n1\n")
    }
