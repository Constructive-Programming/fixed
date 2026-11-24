package fixed.backend

import java.io.ByteArrayInputStream
import java.nio.file.Path

import scala.sys.process.{Process, ProcessLogger}

import fixed.util.SourceFile
import fixed.{CompilationUnit, Compiler}

/** Compiling a test program, running it shipped with the runtime's counters on, reading its IR. */
object Native:

  /** `source` compiled as the file `name`; any error fails the test. */
  def compiled(name: String, source: String): CompilationUnit =
    val u = Compiler.compile(CompilationUnit(SourceFile.fromString(name, source)))
    assert(!u.hasErrors, u.diagnostics)
    u

  /** The header of a test program on lists: `Console` and the list type `L`. */
  val listData = "use std.io.Console\n\ndata L:\n    E\n    C(h: u64, t: L)\n\n"

  /** `bump(xs)`: `xs` with its head plus one, rebuilt. */
  val bump =
    "fn bump(xs: L) -> L with Overflow =\n    match xs:\n        L.C(h, t) => L.C(h + 1, t)\n        L.E => L.E\n\n"

  /** `first(xs)`: the head of `xs`, or 0. */
  val first = "fn first(xs: L) -> u64 =\n    match xs:\n        L.C(h, _) => h\n        L.E => 0\n\n"

  /** [[listData]] with [[bump]] and [[first]]. */
  val list = listData + bump + first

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
