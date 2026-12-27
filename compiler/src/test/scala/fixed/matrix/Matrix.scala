package fixed.matrix

import java.nio.file.{Files, Path}

import scala.concurrent.ExecutionContext.Implicits.global
import scala.concurrent.duration.Duration
import scala.concurrent.{Await, Future}

import fixed.backend.Mode

/** A file of `compiler/src/test/fixed/matrix`, whose README has the format: programs by row and column, each with the
  * verdict it has today.
  */
final case class Matrix(name: String, columns: List[Matrix.Part], rows: List[Matrix.Row], program: String):

  /** The keys of the cell of `row` and `column`, those of the row first. */
  def keys(row: Matrix.Row, column: Matrix.Part): Map[String, String] = column.keys ++ row.part.keys

  /** The text `$key` of `text` stands for: replaced, also in what replaces it, until none is left. */
  def filled(text: String, keys: Map[String, String]): String =
    val next = Matrix.key.replaceAllIn(
      text,
      m => java.util.regex.Matcher.quoteReplacement(keys.getOrElse(m.group(1), m.matched))
    )
    if next == text then text else filled(next, keys)

object Matrix:
  private val key = """\$([a-z]+)""".r
  private val mark = """(.*?)(?: \(gap (\d+)\))?""".r

  /** A row or column: its name and keys. */
  final case class Part(name: String, keys: Map[String, String])

  /** What a cell should show, and the gap it is part of. */
  final case class Expected(verdict: String, gap: Option[Int]):
    override def toString: String = verdict + gap.fold("")(n => s" (gap $n)")

  final case class Row(part: Part, expected: List[Expected])

  val dir: Path = Path.of("compiler", "src", "test", "fixed", "matrix")

  /** The names of all files. */
  lazy val names: List[String] =
    scala.util.Using.resource(Files.list(dir))(_.toArray.toList).map(p => Path.of(p.toString).getFileName.toString)
      .filter(_.endsWith(".matrix")).map(_.stripSuffix(".matrix")).sorted

  def read(name: String): Matrix =
    val sections = Files.readString(dir.resolve(s"$name.matrix")).split("(?m)^## ").toList.tail
    val named = (kind: String) => sections.filter(_.startsWith(s"$kind ")).map(_.stripPrefix(s"$kind "))
    val rows = named("row").map { text =>
      val (keys, verdicts) = text.splitAt(text.lastIndexOf("\n=> "))
      Row(part(keys), verdicts.trim.stripPrefix("=> ").split(" \\| ").toList.map(expected))
    }
    val program = sections.find(_.startsWith("program\n")).fold("")(_.stripPrefix("program\n"))
    val m = Matrix(name, named("column").map(part), rows, program)
    rows.foreach(r => assert(r.expected.sizeIs == m.columns.size, s"$name, row ${r.part.name}: a verdict a column"))
    m

  private def expected(text: String): Expected =
    text.trim match
      case mark(verdict, gap) => Expected(verdict, Option(gap).map(_.toInt))

  private def part(text: String): Part =
    val pieces = text.split("(?m)^@").toList
    Part(
      pieces.head.trim,
      pieces.tail.map { p =>
        val (key, value) = p.span(c => c != ' ' && c != '\n')
        key -> value.drop(1).stripTrailing
      }.toMap
    )

/** One test for each row of a file. */
trait MatrixTests:
  this: munit.FunSuite =>

  /** Test that each cell with a `main` that builds does the same on another target: `same` of a name for it, its program
    * and the mode it asks for.
    */
  protected def sameRows(before: () => Unit)(same: (String, String, Mode) => Unit): Unit =
    for
      name <- List("lanes", "forks", "authored-lanes", "contracts", "memory", "authored-memory")
      m = Matrix.read(name)
      row <- m.rows
    do
      test(s"$name: ${row.part.name}, as natively"):
        before()
        val cells = m.columns.lazyZip(row.expected).toList.collect {
          case (c, was) if !was.verdict.matches("[A-Z]\\d{3}.*") =>
            val keys = m.keys(row, c)
            val mode = if keys.get("mode").contains("shared") then Mode.NoSpecialise else Mode.Default
            (s"$name ${row.part.name} ${c.name}".replaceAll("[^A-Za-z0-9]+", "-"), m.filled(m.program, keys), mode)
        }.filter(_._2.contains("fn main"))
        val _ = Await.result(Future.traverse(cells)(c => Future(same.tupled(c))), Duration.Inf)

  /** Test each row of file `name`: `verdict` of a cell's keys and program is what the file has. The cells of a row run
    * side by side, those whose column names `target` or, without it, no target.
    */
  protected def rows(name: String, target: Option[String] = None)(
      verdict: (Map[String, String], String) => String
  ): Unit =
    val m = Matrix.read(name)
    m.rows.foreach { row =>
      test(s"$name: ${row.part.name}"):
        val cells = m.columns.lazyZip(row.expected).map { (c, was) =>
          val keys = m.keys(row, c)
          if c.keys.get("target") != target then Future.successful(was.verdict)
          else Future(verdict(keys, m.filled(m.program, keys)))
        }
        val now = Await.result(Future.sequence(cells), Duration.Inf)
        val changed = m.columns.lazyZip(row.expected).lazyZip(now).toList.collect {
          case (c, was, is) if was.verdict != is => s"${c.name}: was $was, is $is"
        }
        val line =
          now.lazyZip(row.expected).map((is, was) => was.copy(verdict = is).toString).mkString("=> ", " | ", "")
        assert(changed.isEmpty, s"${changed.mkString("\n")}\nthe row as measured, its gaps as before:\n$line\n")
    }

object MatrixTests:

  /** How a run ended, given its exit code, standard output and standard error, as `stack.matrix` says it. */
  def ended(run: (Int, String, String)): String =
    run match
      case (0, _, _)                                         => "yes"
      case (102, _, err) if err.contains("fixed: ")          => err.stripPrefix("fixed: ").takeWhile(_ != '(').trim
      case (_, _, err) if err.contains("Maximum call stack") => "host error"
      case (code, _, "") if code > 128                       => "crash"
      case other                                             => other.toString
