package fixed.packages

import java.nio.file.{Files, Path}

import fixed.SlowTests
import fixed.diagnostics.{DiagCode, Diagnostic}
import fixed.driver.{CompiledPackage, PackageCompiler}
import fixed.linker.PackageReader
import fixed.prover.PropStatus

/** The props of a dependency's capability as obligations of a program's own types (`spec/properties.md` Rules P3.1.b
  * and P7.7.a, `spec/compilation_model.md` Rule CM7.2).
  */
class PackageLawsSuite extends SlowTests:

  private def withTempDir[T](body: Path => T): T =
    val dir = Files.createTempDirectory("fixed-pkg-laws")
    try body(dir)
    finally
      scala.util.Using.resource(Files.walk(dir))(_.toArray.reverse.foreach {
        case p: Path => Files.delete(p); case _ => ()
      })

  private def built(dir: Path, name: String, code: String, deps: List[String]): Either[PackageError, CompiledPackage] =
    val from = Files.createDirectories(dir.resolve(s"$name-src"))
    Files.writeString(from.resolve("a.fixed"), code)
    val needs = deps.map(d => s""""$d":"../$d"""").mkString(",")
    Files.writeString(
      from.resolve("fixed.json"),
      s"""{"format":"fixed-package-manifest","version":1,"name":"$name","versionLabel":"0.1.0",""" +
        s""""sources":["a.fixed"],"dependencies":{$needs}}\n"""
    )
    PackageCompiler.compile(from, dir.resolve(name))

  /** The warnings and errors of package `app`, which uses the capability `Mk` of `lib`, and its props by name. */
  private def app(lib: String, code: String): (List[Diagnostic], Map[String, PropStatus]) = withTempDir { dir =>
    built(dir, "lib", lib, Nil).left.foreach(e => fail(e.message))
    built(dir, "app", s"use lib.Mk\n\ndata One:\n    One\n\n$code\nfn main() -> () = ()\n", List("lib")) match
      case Right(p)                                    => (p.warnings, p.unit.props.map(v => v.name -> v.status).toMap)
      case Left(PackageError.CompilationFailed(ds, _)) => (ds, Map.empty)
      case Left(e)                                     => fail(e.message)
  }

  private def codes(lib: String, code: String): List[DiagCode] = app(lib, code)._1.map(_.code)

  private def mk(prop: String, more: String = "") = s"${more}pub cap Mk:\n    fn mk(i: u64) -> u64\n    $prop\n"
  private val big = mk("prop big: forall (x: Self, i: u64) -> 0 < x.mk(i)")
  private def one(body: String, more: String = "") = s"One satisfies Mk:\n    fn mk(i: u64) -> u64 = $body\n$more"

  /** A body that the prover does not read. */
  private val unread = "if \"ab\".concat(\"c\") == \"abc\": 1 else: 0"

  test("a satisfaction that breaks a law of the package's capability is E102, with the counterexample"):
    val (found, _) = app(big, one("i"))
    assertEquals(found.map(_.code), List(DiagCode.E102))
    assert(found.head.message.contains("One.Mk.big") && found.head.message.contains("i = 0"), found)

  test("one that upholds it is proved and says nothing"):
    val (found, props) = app(big, one("if i < 5: 5 else: i"))
    assertEquals(found, Nil)
    assertEquals(props, Map("One.Mk.big" -> PropStatus.Proved))

  test("the law is owed through a program's capability that extends the package's"):
    val own = "cap Own extends Mk:\n    fn other -> u64\n\n"
    val block = "One satisfies Own:\n    fn other = 1\n    fn mk(i: u64) -> u64 = i\n"
    assertEquals(codes(big, own + block), List(DiagCode.E102))

  test("a law that the prover does not show is W116, until the satisfaction assumes it"):
    assertEquals(codes(big, one(unread)), List(DiagCode.W116))
    val hidden = "fn least(n: u64) -> bool = 0 < n\n\n"
    val unexported = mk("prop big: forall (x: Self, i: u64) -> least(x.mk(i))", hidden)
    val (found, props) = app(unexported, one("5"))
    assertEquals(found.map(_.code), List(DiagCode.W116))
    assertEquals(props, Map("One.Mk.big" -> PropStatus.Open))
    val (trusted, assumed) = app(unexported, one("5", "    assume prop big\n"))
    assertEquals(trusted, Nil)
    assertEquals(assumed, Map("One.Mk.big" -> PropStatus.Assumed))
    assertEquals(codes(big, one("5", "    assume prop bigger\n")), List(DiagCode.T001))

  test("no type satisfies a capability of the package with arguments, which is a refinement"):
    val refined = one("i").replace("satisfies Mk", "satisfies Mk(5)")
    assertEquals(codes(big.replace("cap Mk", "cap Mk(n: u64)"), refined), List(DiagCode.T010))
    assertEquals(codes(big, refined), List(DiagCode.T010))

  test("a law that the capability itself assumes is trusted for every type"):
    assertEquals(codes(big.replace("prop big", "assume prop big"), one("i")), Nil)

  test("a law comes back from the interface with the meaning it had"):
    val laws = List(
      "prop p: forall (x: Self, i: u64) -> if i < 5: x.mk(i) == 5 else: x.mk(i) == i",
      "prop p: forall (x: Self, i: u64) suchThat 5 <= i -> x.mk(i) == i && !(x.mk(i) < 5)",
      "prop p: forall (x: Self, i: u64, j: u64) -> i <= j implies x.mk(i) <= x.mk(j)",
      "prop p: forall (x: Self, i: u64) -> i < 5 implies i > 2 implies x.mk(i) == 5",
      "prop p: forall (x: Self, i: u64) -> (i < 5 || x.mk(i) == i) && (i >= 5 || x.mk(i) == 5)"
    )
    laws.foreach { law =>
      assertEquals(codes(mk(law), one("if i < 5: 5 else: i")), Nil, law)
      assertEquals(codes(mk(law), one("if i < 5: 6 - i else: 0")), List(DiagCode.E102), law)
    }

  test("a law with a `match` comes back too, and is open as it is in one package"):
    val law =
      "prop p: forall (x: Self, i: u64) -> match i < 5:\n        true => x.mk(i) == 5\n        false => x.mk(i) == i"
    assertEquals(codes(mk(law), one("if i < 5: 5 else: i")), List(DiagCode.W116))

  test("the status is in the interface of the package that declares the satisfaction, and not checked again"):
    withTempDir { dir =>
      def ok(p: Either[PackageError, CompiledPackage]) = p.fold(e => fail(e.message), identity)
      ok(built(dir, "lib", big, Nil))
      val typed = "use lib.Mk\n\npub data One:\n    One\n\npub " + one("5")
      val mid = ok(built(dir, "mid", typed, List("lib")))
      assertEquals(mid.artifact.interface.exports.satisfies.map(_.propStatuses), List(Map("One.Mk.big" -> "proved")))
      val top = ok(built(dir, "top", "use mid.One\n\nfn main() -> () = ()\n", List("lib", "mid")))
      assertEquals(top.unit.props, Nil)
      assertEquals(top.warnings, Nil)
    }

  test("Rule 6.5.5.a: the interface says which satisfaction rounds, so the link finds the results that differ"):
    def linked(near: String) = withTempDir { dir =>
      val types = "Self.fn of2(a: f64, b: f64) -> Self"
      val code = s"pub cap Half extends Mean\n\npub cap Mean:\n    $types with Rounding\n\n" +
        "pub data Exact:\n    Exact(a: f64, b: f64)\n\npub data Near:\n    Near(m: f64)\n\n" +
        s"pub Exact satisfies Mean:\n    $types = Exact.Exact(a, b)\n\npub Near satisfies Half:\n    $types = $near\n"
      val exported = built(dir, "lib", code, Nil).fold(e => fail(e.message), _.artifact.interface)
      exported.exports.satisfies.map(s => s.typeName -> s.rounds).toMap ->
        PackageReader.parseInterface(PackageCodec.interfaceJson(exported), isRoot = true).map(_.candidates)
          .fold(e => fail(e), _.map(c => c.dataType -> c.roundedBounds).toMap)
    }
    val (rounds, read) = linked("Near.Near((a + b) / 2.0)")
    assertEquals(rounds, Map("Exact" -> false, "Near" -> true))
    assertEquals(read, Map("Exact" -> Set.empty, "Near" -> Set("Half")))
    assertEquals(linked("Near.Near(a)")._1, Map("Exact" -> false, "Near" -> false))
