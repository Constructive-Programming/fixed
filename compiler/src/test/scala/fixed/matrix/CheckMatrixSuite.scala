package fixed.matrix

import java.nio.file.{Files, Path}

import fixed.backend.{Backend, Mode, Native}
import fixed.typer.EffectReport
import fixed.util.{Diagnostic, Severity}
import fixed.{CompilationUnit, compileCode}

/** The cuts of `docs/feature-matrix.md` that the front end and the backend decide with no run, and its list of gaps. */
class CheckMatrixSuite extends munit.FunSuite, MatrixTests:
  import CheckMatrixSuite.*

  List("authored-facts", "fact-positions", "fact-sources", "prover-generics", "termination").foreach(rows(_)((_, src) =>
    checked(src)
  ))

  test("the gaps the cells name are those the document lists"):
    val listed = """(?m)^\| (\d+) \|""".r.findAllMatchIn(Files.readString(Path.of("docs", "feature-matrix.md")))
      .map(_.group(1).toInt).toList
    val named = Matrix.names.flatMap(Matrix.read(_).rows).flatMap(_.expected).flatMap(_.gap).distinct.sorted
    assertEquals(listed.distinct.sorted, named)
    assertEquals(listed.distinct, listed, "a number is one gap")

object CheckMatrixSuite:

  /** The codes of the errors among `ds`, or `yes`. */
  def codes(ds: List[Diagnostic]): String =
    val errors = ds.filter(_.severity == Severity.Error).map(_.code.toString).distinct.sorted
    if errors.isEmpty then "yes" else errors.mkString(" ")

  /** The verdict on `src`: its errors, those of the backend where it has a `main`, or `test` if a read keeps its test. */
  def checked(src: String): String =
    val unit = compileCode(src)
    if unit.hasErrors then codes(unit.diagnostics)
    else if src.contains("fn main") then lowered(unit)
    else if reads.findFirstIn(EffectReport.json(unit)).isDefined then "test"
    else "yes"

  /** What the report has for a read that keeps its test: an index compared with a size, not with the end of a type. */
  private val reads = """"reads":\[[^\]]*size\(\)""".r

  def lowered(unit: CompilationUnit): String =
    Backend.compile(unit, Mode.Default).fold(codes, _ => "yes")

  /** The verdict on `src`, and `wrong` where it runs and does not print `out`. */
  def ran(src: String, out: Option[String], exe: Path): String =
    checked(src) match
      case "yes" if out.isDefined =>
        val ir = Backend.compile(compileCode(src), Mode.Default).fold(ds => sys.error(ds.toString), identity)
        Files.createDirectories(exe.getParent)
        val (code, printed, _) = Native.run(Backend.ship(ir, exe, true, true).fold(d => sys.error(d.message), identity))
        if (code, printed) == (0, out.get + "\n") then "yes" else "wrong"
      case v => v
