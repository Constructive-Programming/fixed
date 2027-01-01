package fixed.backend

import java.io.IOException
import java.nio.file.{Files, Path, StandardCopyOption}

import scala.collection.concurrent.TrieMap
import scala.sys.process.{Process, ProcessLogger}
import scala.util.Try

import fixed.json.ArtifactJson

/** The bitcode of the C runtime, kept from one build to the next. A directory that cannot be used costs the time to
  * compile the runtime and nothing else, and it can be deleted at any time.
  *
  * ponytail: nothing removes an old entry; each is about 90 KB, and a new one comes with a new clang or compiler.
  */
private[backend] object KeptRuntime:

  /** By the command that compiled it, without its files: the source is a resource, the same for the whole process. */
  private val inProcess = TrieMap.empty[Seq[String], Array[Byte]]

  private val keys = TrieMap.empty[Seq[String], Option[String]]

  /** [[key]], asked once in a process. */
  private[backend] def known(command: Seq[String], source: Path): Option[String] =
    keys.getOrElseUpdate(command, key(command, source))

  /** `$XDG_CACHE_HOME/fixed`, or `~/.cache/fixed`. */
  private def home: Path =
    val base = sys.env.get("XDG_CACHE_HOME").map(Path.of(_)).filter(_.isAbsolute)
    base.getOrElse(Path.of(sys.props("user.home"), ".cache")).resolve("fixed")

  /** Write the bitcode of `source` to `out`: a kept one, or that of `command` run by `run`, whose exit code it is. */
  def write(command: Seq[String], source: Path, out: Path, run: Seq[String] => Int): Int =
    writeOr(out, inProcess.get(command)):
      val status = fromDisk(command, source, out, run, home, known)
      if status == 0 then inProcess(command) = Files.readAllBytes(out)
      status

  /** Write `kept` to `out`, or have `build` write it, whose exit code it is. */
  private def writeOr(out: Path, kept: Option[Array[Byte]])(build: => Int): Int =
    kept.fold(build) { bitcode =>
      val _ = Files.write(out, bitcode)
      0
    }

  /** [[write]] by the entries of `dir` alone. */
  private[backend] def fromDisk(
      command: Seq[String],
      source: Path,
      out: Path,
      run: Seq[String] => Int,
      dir: Path,
      key: (Seq[String], Path) => Option[String] = key
  ): Int =
    val entry = key(command, source).map(k => dir.resolve(s"$k.bc"))
    writeOr(out, entry.flatMap(read)):
      val status = run(command ++ Seq("-o", out.toString, source.toString))
      if status == 0 then entry.foreach(keep(out, _))
      status

  /** The hash of all that decides the bitcode: the preprocessed source with its macros, so the headers of the system
    * too, and what `-v` prints, which is the version of clang, its configuration and the options they come to,
    * `-march=native` as the processor it stands for. None where clang cannot say.
    */
  private[backend] def key(command: Seq[String], source: Path): Option[String] =
    val (text, options) = (new StringBuilder, new StringBuilder)
    val ask = command ++ Seq("-ffile-compilation-dir=.", "-E", "-dD", "-P", "-v", source.getFileName.toString)
    val into = (b: StringBuilder) => (line: String) => { val _ = b.append(line).append('\n') }
    val asked = Try(Process(ask, source.toAbsolutePath.getParent.toFile).!(ProcessLogger(into(text), into(options))))
    Option.when(asked.toOption.contains(0)) {
      val all = Seq(command.mkString("\n"), options, text).mkString("\n")
      ArtifactJson.sha256(all)
    }

  private def read(entry: Path): Option[Array[Byte]] = Try(Files.readAllBytes(entry)).toOption.filter(_.nonEmpty)

  /** Keep the file `bitcode` as `entry`, moved into place whole, since other builds may read it. */
  private def keep(bitcode: Path, entry: Path): Unit =
    try
      val _ = Files.createDirectories(entry.getParent)
      val part = Files.createTempFile(entry.getParent, "", ".part")
      try
        val _ = Files.copy(bitcode, part, StandardCopyOption.REPLACE_EXISTING)
        val _ = Files.move(part, entry, StandardCopyOption.ATOMIC_MOVE, StandardCopyOption.REPLACE_EXISTING)
      finally
        val _ = Files.deleteIfExists(part)
    catch case _: IOException => ()
