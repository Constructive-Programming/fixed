package fixed.backend

import java.io.ByteArrayInputStream
import java.nio.file.Path

import scala.sys.process.{Process, ProcessLogger}

/** Running a shipped executable with the runtime's counters on, and reading the IR it was built from. */
object Native:

  /** Exit code, standard output, standard error of `exe` run with `stdin`. */
  def run(exe: Path, stdin: String = ""): (Int, String, String) =
    val (out, err) = (new StringBuilder, new StringBuilder)
    val code =
      (Process(Seq(exe.toAbsolutePath.toString), None, "FIXED_RT_STATS" -> "1") #<
        ByteArrayInputStream(stdin.getBytes("UTF-8"))).!(
        ProcessLogger(l => { val _ = out.append(l).append('\n') }, l => { val _ = err.append(l).append('\n') })
      )
    (code, out.toString, err.toString)

  /** The runtime benchmarks: `bench/runtime/<name>` (without `.fixed`), sorted. */
  def benchmarks: List[String] =
    scala.util.Using.resource(java.nio.file.Files.list(Path.of("bench", "runtime")))(_.toArray.toList)
      .map(_.toString).collect { case p if p.endsWith(".fixed") => p.stripSuffix(".fixed") }.sorted

  /** The runtime's counters, from the standard error of a run. */
  def counters(err: String): Map[String, Long] =
    "\"(\\w+)\":(\\d+)".r.findAllMatchIn(err).map(m => m.group(1) -> m.group(2).toLong).toMap

  private val definition = "(?s)(?:internal )?(\\S+) (@\"[^\"]*\")(.*)".r

  /** The functions `ir` defines, whatever their linkage: by quoted name (`@"fx_u_main"`), the
    * result type and the text from the parameters' `(` to the next definition. A name defined twice
    * fails.
    */
  def definitions(ir: String): Map[String, (String, String)] =
    val defs = ir.split("\ndefine ").toList.tail.map { case definition(ret, name, rest) => name -> (ret, rest) }
    assert(defs.map(_._1).distinct.size == defs.size, s"a function defined twice:\n$ir")
    defs.toMap
