package fixed.linker

import java.io.ByteArrayOutputStream
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}

import scala.sys.process.{Process, ProcessLogger}

import fixed.Main
import fixed.backend.{InstanceIds, Native}
import fixed.cli.CommonOptions

/** Effect instance identity across packages compiled apart (`spec/effects.md` Rule E4.2, `spec/compilation_model.md`
  * Rule CM4.3): a package and its importer give one instance one failure id, whatever each meets first, and two
  * types of one name in two packages get two ids. Two tests call an exported function (Rules CM6.3 and Q4.1.b).
  */
class EffectInstanceLinkSuite extends munit.FunSuite:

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

  /** Compile package `name` from `source` into `dir/name`, with `deps` as `name -> compiled dir`. */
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

  /** The failure ids a compiled package's IR records, by canonical instance name. */
  private def failureIds(pkg: Path): Map[String, String] =
    Files.readString(pkg.resolve("package.ll"), UTF_8).linesIterator.collect {
      case l if l.startsWith("; fx.failure ") =>
        val Array(id, key) = l.stripPrefix("; fx.failure ").split(" ", 2): @unchecked
        key -> id
    }.toMap

  private val hiddenLib =
    """use std.io.Console
      |pub data H:
      |    H(n: u64)
      |pub H satisfies Resource of Console:
      |    fn release = Console.printLine("release ".concat(self.n.show()))
      |pub data R:
      |    R(n: u64)
      |pub R satisfies Resource of (Console + Fail of H):
      |    fn release =
      |        Console.printLine("close ".concat(self.n.show()))
      |        Fail.fail(H.H(self.n))
      |fn work() -> () with Console + Fail of H + Fail of String =
      |    let r = R.R(2)
      |    Fail.fail("primary")
      |pub fn inner() -> () with Console + Fail of String =
      |    handle work():
      |        Fail.fail(h: H) => Console.printLine("inner")
      |""".stripMargin

  test("a suppressed resource payload raised in a package is released by its importer's clause: one id in both"):
    withTempDir("fixed-instance-link") { dir =>
      val lib = compile(dir, "res.hidden", hiddenLib)
      val app = compile(
        dir,
        "app",
        """use res.hidden.{inner, H, R}
          |use std.io.Console
          |pub fn main() -> () with Console =
          |    handle inner():
          |        Fail.fail(s) => Console.printLine(s)
          |""".stripMargin,
        Map("res.hidden" -> dir.resolve("res.hidden"))
      )

      /** The package meets `Fail of String` before `Fail of H`, its importer `Fail of H` alone: the id is the same. */
      val instance = "prelude::Fail[res.hidden::H]"
      assertEquals(failureIds(app).get(instance), failureIds(lib).get(instance))
      assert(failureIds(lib).contains(instance), failureIds(lib).toString)
      val exe = dir.resolve("demo")
      val (status, errors) =
        quiet(Main.run(Array(
          "link",
          app.toString,
          lib.toString,
          "-o",
          exe.toString,
          "--lock",
          dir.resolve("fixed.lock").toString
        )))
      assertEquals(status, 0, errors)
      val out = new StringBuilder
      val code = Process(Seq(exe.toString)).!(ProcessLogger(l => { val _ = out.append(l).append('\n') }, _ => ()))
      assertEquals((code, out.toString), (0, "close 2\nprimary\nrelease 2\n"))
    }

  test("two types of one name in two packages are two instances; one package's id does not depend on another's"):
    withTempDir("fixed-instance-nominal") { dir =>
      val source =
        """pub data H:
          |    H(n: u64)
          |pub fn boom(n: u64) -> () with Fail of H =
          |    Fail.fail(H.H(n))
          |pub fn label() -> () with Fail of String =
          |    Fail.fail("label")
          |""".stripMargin
      val a = failureIds(compile(dir, "res.pa", source))
      val b = failureIds(compile(dir, "res.pb", source))
      val (ka, kb) = ("prelude::Fail[res.pa::H]", "prelude::Fail[res.pb::H]")
      assert(a.contains(ka) && b.contains(kb), s"$a $b")
      assertNotEquals(a(ka), b(kb))

      /** An instance of prelude types only is the same in every package. */
      assertEquals(a.get("prelude::Fail[prelude::String]"), b.get("prelude::Fail[prelude::String]"))
    }

  test("one executable releases same-named suppressed handles through their defining packages"):
    withTempDir("fixed-instance-both") { dir =>
      def library(label: String) =
        compile(
          dir,
          s"res.p$label",
          hiddenLib.replace("fn inner()", s"fn inner$label()").replace("\"release ", s"\"release $label ")
        )
      val a = library("a")
      val b = library("b")
      val app = compile(
        dir,
        "app",
        """use res.pa.innera
          |use res.pb.innerb
          |use std.io.Console
          |fn main() -> () with Console =
          |    handle innera():
          |        Fail.fail(s) => Console.printLine(s)
          |    handle innerb():
          |        Fail.fail(s) => Console.printLine(s)
          |""".stripMargin,
        Map("res.pa" -> a, "res.pb" -> b)
      )
      val exe = dir.resolve("both")
      val (status, errors) = quiet {
        Main.run(Array(
          "link",
          app.toString,
          a.toString,
          b.toString,
          "-o",
          exe.toString,
          "--lock",
          dir.resolve("fixed.lock").toString
        ))
      }
      assertEquals(status, 0, errors)
      assertEquals(Process(Seq(exe.toString)).!!.trim, "close 2\nprimary\nrelease a 2\nclose 2\nprimary\nrelease b 2")
    }

  test("Rule Q4.1.b: what another package's function returns is not the caller's alone"):
    withTempDir("fixed-call-result") { dir =>
      val lib = compile(
        dir,
        "lib",
        """pub data B:
          |    B(a: u64, b: u64, c: u64)
          |pub data P:
          |    P(x: B, y: B)
          |pub fn mk(n: u64, k: u64) -> B with Diverge = if n == 0: B.B(k, 2, 3) else: mk(n - 1, k)
          |pub fn sum(b: B, n: u64) -> u64 with Diverge + Overflow =
          |    if n == 0: b.a + b.b + b.c else: sum(mk(n, n), n - 1)
          |pub fn ap(f: B -> B, b: B) -> B = f(b)
          |pub fn left(p: P) -> B = p.x
          |""".stripMargin
      )
      val app = compile(
        dir,
        "app",
        """use std.io.Console
          |use lib.{B, P, ap, left, mk, sum}
          |fn captured(n: u64) -> u64 with Overflow + Diverge =
          |    let k = mk(n, 1)
          |    let x = ap((_q) -> k, mk(n, 4))
          |    let y = B.B(x.a + x.b, 7, 8)
          |    sum(y, 0) * 1000 + sum(k, 0)
          |fn part(n: u64) -> u64 with Overflow + Diverge =
          |    let p = P.P(mk(n, 1), mk(n, 5))
          |    let x = left(p)
          |    let y = B.B(x.a + x.b, 7, 8)
          |    sum(y, 0) * 1000 + sum(p.x, 0)
          |fn main() -> () with Console + Overflow + Diverge =
          |    Console.printLine(captured(3).show())
          |    Console.printLine(part(3).show())
          |""".stripMargin,
        Map("lib" -> lib)
      )
      val exe = dir.resolve("app.bin")
      val link = List("link", app.toString, lib.toString, "-o", exe.toString, "--lock", dir.resolve("l").toString)
      val (code, errors) = quiet(LinkCli.run(link, CommonOptions(), stats = true))
      assertEquals(code, 0, errors)
      val (status, out, err) = Native.run(exe)
      assertEquals((status, out), (0, "18006\n18006\n"), err)
      val counts = Native.counters(err)
      assertEquals(counts("allocs"), counts("frees"), s"leak: $err")
    }

  test("the linker refuses two instance names on one failure id"):
    val one = "; fx.failure 4294967350 prelude::Fail[res.pa::H]\n"
    val two = "; fx.failure 4294967350 prelude::Fail[res.pb::H]\n"
    assertEquals(InstanceIds.collisions(List(one, one)), Nil)
    val List(message) = InstanceIds.collisions(List(one, two)): @unchecked
    assert(message.contains("`prelude::Fail[res.pa::H]` and `prelude::Fail[res.pb::H]`"), message)
    val bad =
      InstanceIds.collisions(List("; fx.failure 12x prelude::Fail[a::H]\n; fx.failure 99999999999999999999 b\n"))
    assertEquals(bad.size, 2, bad.toString)
    assert(bad.forall(_.startsWith("malformed effect instance identity")), bad.toString)
    assertNotEquals(InstanceIds.tag("prelude::Fail[res.pa::H]"), 0L)
    assert(InstanceIds.effectCode("res.pa::E") >= 0x80000000L && InstanceIds.effectCode("res.pa::E") <= 0xffffffffL)

  test("Rule CM6.3: a `pub fn` takes every parameter and owns it, whatever its body ignores or only reads"):
    withTempDir("fixed-floor-entry") { dir =>
      val lib = compile(
        dir,
        "lib",
        """pub data B:
          |    B(a: u64, b: u64, c: u64)
          |pub fn mk(n: u64, k: u64) -> B with Diverge = if n == 0: B.B(k, 2, 3) else: mk(n - 1, k)
          |pub fn skip(_b: B, n: u64) -> u64 with Overflow = n + 1
          |pub fn sum(b: B) -> u64 with Overflow = b.a + b.b + b.c
          |pub fn twice(b: B) -> u64 with Overflow = sum(b) + sum(b)
          |""".stripMargin
      )
      val app = compile(
        dir,
        "app",
        """use std.io.Console
          |use lib.{mk, skip, sum, twice}
          |fn main() -> () with Console + Overflow + Diverge =
          |    let c = mk(2, 6)
          |    let n = skip(mk(2, 1), 4) * 1000 + sum(mk(2, 4)) + twice(mk(2, 5)) + sum(c) + twice(c)
          |    Console.printLine(n.show())
          |""".stripMargin,
        Map("lib" -> lib)
      )
      val exe = dir.resolve("app.bin")
      val link = List("link", app.toString, lib.toString, "-o", exe.toString, "--lock", dir.resolve("l").toString)
      val (code, errors) = quiet(LinkCli.run(link, CommonOptions(), stats = true))
      assertEquals(code, 0, errors)
      val (status, out, err) = Native.run(exe)
      assertEquals((status, out), (0, "5062\n"), err)
      val counts = Native.counters(err)
      assertEquals(counts("allocs"), counts("frees"), s"leak: $err")
    }
