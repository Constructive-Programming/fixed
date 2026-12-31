package fixed.linker

import java.io.ByteArrayOutputStream
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}

import fixed.backend.Native
import fixed.cli.Commands
import fixed.matrix.{CheckMatrixSuite, MatrixTests}

/** The cut of `docs/feature-matrix.md` about the border between two packages: each program as a library and an
  * application that are linked, and as one program.
  */
class PackagesMatrixSuite extends munit.FunSuite, MatrixTests:

  private val root = Path.of("target", "packages-matrix")

  List("packages", "authored-packages").foreach(rows(_) { (keys, _) =>
    val at = root.resolve(s"p${keys("lib").hashCode.abs}")
    if keys("as") == "one" then
      CheckMatrixSuite.ran(joined(keys("lib"), keys("app")), keys.get("out"), at.resolve("one"))
    else linked(at, keys("lib"), keys("app"), keys("out"))
  })

  /** `lib` and `app` as one source: nothing is `pub`, and nothing of `lib` is imported. */
  private def joined(lib: String, app: String): String =
    val (uses, code) = s"$lib\n\n$app\n".linesIterator.map(_.stripPrefix("pub ")).toList.partition(_.startsWith("use "))
    (uses.filterNot(_.startsWith("use lib.")).distinct ++ code).mkString("", "\n", "\n")

  private def linked(at: Path, lib: String, app: String, out: String): String =
    val exe = at.resolve("exe")
    val built =
      for
        _ <- compiled(at, "lib", lib, "{}")
        _ <- compiled(at, "app", app, s"""{"lib":"${at.resolve("lib").toAbsolutePath}"}""")
        _ <-
          command("link", s"$at/app", s"$at/lib", "-o", exe.toString, "--lock", s"$at/lock").left.map(_ => "bad code")
      yield Native.run(exe)
    built match
      case Left(why)                                      => why
      case Right((0, printed, _)) if printed == s"$out\n" => "yes"
      case Right((code, _, _))                            => if code >= 128 then "bad code" else "wrong"

  private def compiled(at: Path, name: String, source: String, dependencies: String): Either[String, Unit] =
    val src = Files.createDirectories(at.resolve(s"$name-src"))
    val _ = Files.writeString(src.resolve("src.fixed"), source + "\n")
    val _ = Files.writeString(
      src.resolve("fixed.json"),
      s"""{"format":"fixed-package-manifest","version":1,"name":"$name","versionLabel":"0.1.0",""" +
        s""""sources":["src.fixed"],"dependencies":$dependencies}"""
    )
    command("compile", src.toString, "-o", at.resolve(name).toString)

  /** Run `fixed` with `args`; the codes of its errors, or `bad package` for one with no code. */
  private def command(args: String*): Either[String, Unit] =
    val err = ByteArrayOutputStream()
    val status = Console.withOut(ByteArrayOutputStream())(Console.withErr(err)(Commands.run(args.toArray)))
    val codes = """error\[(\w+)\]""".r.findAllMatchIn(err.toString(UTF_8)).map(_.group(1)).toList.distinct.sorted
    Either.cond(status == 0, (), if codes.isEmpty then "bad package" else codes.mkString(" "))
