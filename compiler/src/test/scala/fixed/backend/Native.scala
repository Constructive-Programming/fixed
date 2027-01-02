package fixed.backend

import java.nio.file.{Files, Path}

import fixed.driver.{CompilationUnit, Compiler}
import fixed.source.SourceFile

/** Compiling a test program, running it shipped with the runtime's counters on, reading its IR. */
object Native:

  /** The last unit [[compiled]] on this thread, by name and source: a test builds one program in several modes, one after
    * the other, beside the tests of other suites. */
  private val last = ThreadLocal.withInitial(() => Option.empty[((String, String), CompilationUnit)])

  /** `source` compiled as the file `name`; any error fails the test. With the variable `FIXED_SOURCES` set, the
    * source is kept in that directory, for [[CountedCore]] to compile. */
  def compiled(name: String, source: String): CompilationUnit =
    last.get.collect { case ((`name`, `source`), u) => u }.getOrElse {
      val u = Compiler.compile(CompilationUnit(SourceFile.fromString(name, source)))
      assert(!u.hasErrors, u.diagnostics)
      last.set(Some((name, source) -> u))
      sys.env.get("FIXED_SOURCES").foreach { dir =>
        val file = f"${source.hashCode}%08x-${Path.of(name).getFileName.toString.stripSuffix(".fixed")}.fixed"
        val at = Files.createDirectories(Path.of(dir)).resolve(file)
        val _ = Files.writeString(at, source)
      }
      u
    }

  /** `u` as a package: its closures hold code pointers, a program's are data (Rule PR5.6.a, [[Dispatch]]). */
  def packaged(u: CompilationUnit): CompilationUnit = u.copy(packageName = Some("p"))

  /** The header of a test program on lists: `Console` and the list type `L`. */
  val listData = "use std.io.Console\n\ndata L:\n    E\n    C(h: u64, t: L)\n\n"

  /** `bump(xs)`: `xs` with its head plus one, rebuilt. */
  val bump =
    "fn bump(xs: L) -> L with Overflow =\n    match xs:\n        L.C(h, t) => L.C(h + 1, t)\n        L.E => L.E\n\n"

  /** `first(xs)`: the head of `xs`, or 0. */
  val first = "fn first(xs: L) -> u64 =\n    match xs:\n        L.C(h, _) => h\n        L.E => 0\n\n"

  /** [[listData]] with [[bump]] and [[first]]. */
  val list = listData + bump + first

  /** Exit code, standard output, standard error of `exe` run with `stdin`, its counters on. */
  def run(exe: Path, stdin: String = ""): (Int, String, String) =
    val (code, out, err) =
      exec(Seq(exe.toAbsolutePath.toString), stdin.getBytes("UTF-8"), exe, Map("FIXED_RT_STATS" -> "1"))
    (code, String(out, "UTF-8"), String(err, "UTF-8"))

  /** `command` run with `stdin` and `env` through files beside `at` (a `scala.sys.process` pipe loses streams under load). */
  def exec(command: Seq[String], stdin: Array[Byte], at: Path, env: Map[String, String] = Map.empty) =
    val beside = (suffix: String) => at.resolveSibling(s"${at.getFileName}.$suffix")
    val (in, out, err) = (beside("stdin"), beside("stdout"), beside("stderr"))
    val _ = Files.write(in, stdin)
    val builder = ProcessBuilder(command*).redirectInput(in.toFile).redirectOutput(out.toFile).redirectError(err.toFile)
    env.foreach((k, v) => builder.environment().put(k, v))
    val code = builder.start().waitFor()
    (code, Files.readAllBytes(out), Files.readAllBytes(err))

  /** `bench/programs/<category>/<name>` of each benchmark with an answer, but the `arrays` of [[ImagingSuite]]. */
  def benchmarks: List[String] =
    scala.util.Using.resource(Files.walk(Path.of("bench", "programs")))(_.toArray.toList).map(_.toString)
      .collect { case p if p.endsWith(".expected") && !p.contains("/arrays/") => p.stripSuffix(".expected") }.sorted

  /** The runtime's counters, from the standard error of a run. */
  def counters(err: String): Map[String, Long] =
    "\"(\\w+)\":(\\d+)".r.findAllMatchIn(err).map(m => m.group(1) -> m.group(2).toLong).toMap

  private val definition = "(?s)(?:internal )?(\\{[^}]*\\}|\\S+) (@\"[^\"]*\")(.*)".r

  /** The functions `ir` defines, whatever their linkage: by quoted name (`@"fx_u_main"`), the
    * result type and the text from the parameters' `(` to the next definition; not a lane's own, whose name has no
    * quotes. A name defined twice fails.
    */
  def definitions(ir: String): Map[String, (String, String)] =
    val defs = ir.split("\ndefine ").toList.tail.collect { case definition(ret, name, rest) => name -> (ret, rest) }
    assert(defs.map(_._1).distinct.size == defs.size, s"a function defined twice:\n$ir")
    defs.toMap
