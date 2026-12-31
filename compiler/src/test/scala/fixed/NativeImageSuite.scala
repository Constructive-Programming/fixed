package fixed

import java.io.ByteArrayOutputStream
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}

import scala.concurrent.ExecutionContext.Implicits.global
import scala.concurrent.Future
import scala.concurrent.duration.Duration
import scala.jdk.CollectionConverters.*

import fixed.backend.Native
import fixed.cli.Commands

/** The compiler built ahead of time (`sbt nativeImage`) against this one: the same exit code, output and files for each
  * command. It starts from no `props.lock`, since a lock hides a prover that does not work. `FIXED_NATIVE` names the
  * executable; without it the suite is skipped.
  */
class NativeImageSuite extends munit.FunSuite:
  override val munitTimeout = Duration(900, "s")

  private val image = sys.env.get("FIXED_NATIVE").map(Path.of(_).toAbsolutePath)
  private val root = Path.of("target", "native-tests").toAbsolutePath

  override def munitTests(): Seq[Test] = if image.isEmpty then Nil else super.munitTests()

  /** `commands`, run in order on a copy of `files` (`@` is their directory). `works`: each of them ends with 0. */
  final private case class Case(name: String, files: Map[String, String], works: Boolean, commands: List[List[String]])

  /** What `c` does that differs between the two compilers. They take turns in one directory, since its path is in what
    * they write.
    */
  private def differences(c: Case): List[String] =
    val dir = root.resolve(c.name)
    def shown(compiler: List[String] => (Int, String, String)): Map[String, String] =
      if Files.exists(dir) then paths(dir).reverse.foreach(Files.delete)
      val _ = Files.createDirectories(dir)
      c.files.foreach { (file, text) =>
        val at = dir.resolve(file)
        val _ = Files.createDirectories(at.getParent)
        val _ = Files.writeString(at, text)
      }
      val said = c.commands.map { command =>
        val (code, out, err) = compiler(command.map(_.replace("@", s"$dir/")))
        if c.works then assertEquals(code, 0, s"${c.name}, ${command.mkString(" ")}: $err")
        command.mkString(" ") -> s"exit $code\n$out\n$err"
      }
      said.toMap ++ written(dir)
    val (jvm, native) = (shown(here), shown(there(_, root.resolve(s"${c.name}.image"))))
    (jvm.keySet ++ native.keySet).toList.sorted.filter(k => jvm.get(k) != native.get(k)).map { k =>
      val lines = List(jvm, native).map(_.get(k).fold(List("nothing"))(_.linesIterator.toList))
      val (one, other) = lines.head.zipAll(lines.last, "", "").find(_ != _).getOrElse(("", "another line end"))
      s"${c.name}, $k:\n  JVM:   ${one.take(300)}\n  image: ${other.take(300)}"
    }

  private def here(args: List[String]): (Int, String, String) =
    val (out, err) = (ByteArrayOutputStream(), ByteArrayOutputStream())
    val code = Console.withOut(out)(Console.withErr(err)(Commands.run(args.toArray)))
    (code, out.toString(UTF_8), err.toString(UTF_8))

  private def there(args: List[String], beside: Path): (Int, String, String) =
    val (code, out, err) = Native.exec(image.map(_.toString).toList ++ args, Array.empty, beside)
    (code, String(out, UTF_8), String(err, UTF_8))

  /** `dir` and what is under it, a directory before its contents. */
  private def paths(dir: Path): List[Path] = scala.util.Using.resource(Files.walk(dir))(_.iterator.asScala.toList)

  /** The files under `dir` by name, each byte as a character. The runtime's bitcode names the directory of the build
    * that made it, which either compiler may have kept; its source and the executable are compared.
    */
  private def written(dir: Path): Map[String, String] =
    paths(dir).filter(p => Files.isRegularFile(p) && !p.toString.endsWith(".rt.bc")).map { p =>
      dir.relativize(p).toString -> String(Files.readAllBytes(p), "ISO-8859-1")
    }.toMap

  private def same(cases: List[Case]): Future[Unit] =
    Future.traverse(cases)(c => Future(differences(c))).map { found =>
      assert(found.flatten.isEmpty, found.flatten.take(5).mkString(s"${found.count(_.nonEmpty)} differ\n", "\n", ""))
    }

  private val corpus = List("compiler/src/test/fixed/modes", "bench/imaging", "bench/runtime", "examples")
    .flatMap(d => scala.util.Using.resource(Files.list(Path.of(d)))(_.iterator.asScala.toList))
    .filter(_.toString.endsWith(".fixed")).sorted

  private val reports =
    for
      kind <- List("memory", "effects", "cardinality", "selection")
      format <- List("text", "json")
    yield List("compile", "@p.fixed", s"--explain-$kind", "--format", format)

  test("each program of the corpus, checked from no lock, compiled, and one report on it"):
    same(corpus.zipWithIndex.map { (path, i) =>
      val compile = List("compile", "@p.fixed", "-o", "@p.ll")
      val commands = List(List("@p.fixed"), compile, reports(i % reports.size))
      Case(s"$i", Map("p.fixed" -> Files.readString(path)), works = false, commands)
    })

  test("the image runs with glibc 2.34 (2021) and later"):
    val needed = image.toList.flatMap { file =>
      "GLIBC_2\\.(\\d+)".r.findAllMatchIn(String(Files.readAllBytes(file), "ISO-8859-1")).map(_.group(1).toInt)
    }
    assert(needed.maxOption.exists(_ <= 34), needed.maxOption)

  test("executables, a WebAssembly module, packages and usage errors"):
    val source = Files.readString(Path.of("examples", "01_basics.fixed"))
    val ship = List("ship", "@p.fixed", "-o", "@p")
    val wasm = sys.env.get("WASI_SDK_PATH").toList
      .map(sdk => ship ++ List("--target=wasm32-wasip1", s"--clang=$sdk/bin/clang"))
    val manifest = (name: String, dependencies: String) =>
      s"""{"format":"fixed-package-manifest","version":1,"name":"$name","sources":["p.fixed"],"dependencies":{$dependencies}}"""
    val packages = Map(
      "lib/fixed.json" -> manifest("lib", ""),
      "lib/p.fixed" -> "pub fn twice(n: u64) -> u64 = n.wrappingAdd(n)\n",
      "app/fixed.json" -> manifest("app", "\"lib\":\"../out/lib\""),
      "app/p.fixed" ->
        "use std.io.Console\nuse lib.{twice}\n\nfn main() -> () with Console =\n    Console.printLine(twice(21).show())\n"
    )
    val link = List("link", "@out/app", "@out/lib", "-o", "@exe", "--lock", "@lock", "--explain-selection")
    same(
      List(
        Case("ship", Map("p.fixed" -> source), works = true, List(ship, ship :+ "--save-temps")),
        Case("dev", Map("p.fixed" -> source), works = true, List(ship :+ "--dev")),
        Case("wasm", Map("p.fixed" -> source), works = true, wasm),
        Case(
          "packages",
          packages,
          works = true,
          List(List("compile", "@lib", "-o", "@out/lib"), List("compile", "@app", "-o", "@out/app"), link)
        ),
        Case("usage", Map.empty, works = false, List(Nil, List("falsify", "@p.fixed"), List("@missing.fixed"))),
        Case("help", Map.empty, works = true, List(List("--help")))
      )
    )
