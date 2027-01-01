package fixed.backend

import java.io.IOException
import java.lang.ProcessBuilder.Redirect
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.attribute.FileTime
import java.nio.file.{Files, LinkOption, Path, StandardCopyOption}
import java.security.MessageDigest

import scala.jdk.CollectionConverters.*
import scala.util.{Try, Using}

/** The release link of several modules in units (`spec/compilation_model.md` Rule CM8.9): `clang` makes bitcode of each
  * module, `ld.lld` says what each takes from the others, `clang` compiles each with that, and a last link joins the
  * objects. Bitcode and objects are kept in a directory and used again where all that they are made from is the same. What
  * is kept changes no result: an executable has the same bytes without it.
  *
  * ponytail: the packages are read and the whole program goes through the passes of the compiler each time.
  */
private[fixed] object ThinLink:

  /** How a unit came by its bitcode and its object: `true` for what was kept. */
  final case class Unit(name: String, bitcode: Boolean, kept: Boolean):
    def line: String =
      s"link: $name: bitcode ${if bitcode then "kept" else "made"}, object ${if kept then "kept" else "made"}"

  /** The start of `main`, which the runtime calls: inlined there, an edit of it would change the runtime's object. */
  private val start = "(?m)^(define [^\n]*@\"?fx_u_main\"?\\(.*)\\{$".r

  /** How many files `store` keeps, those used last. */
  private val most = 1024

  /** Whether `file` is one that a link keeps: a file itself, not a link to one, with a hash for a name. Nothing else in
    * `store` is read or deleted. A `.part` file is none, so that of a link which was killed stays.
    */
  private def entry(file: Path): Boolean =
    file.getFileName.toString.matches("[0-9a-f]{64}") && Files.isRegularFile(file, LinkOption.NOFOLLOW_LINKS)

  /** Link `modules`, each with a name that can be a file's, into `out`. None if it cannot be done so: without `ld.lld`,
    * elsewhere than on Linux, or where a step fails; [[Backend.ship]] then does it, or says what is wrong.
    */
  def apply(
      modules: List[(String, String)],
      out: Path,
      store: Path,
      stats: Boolean = false,
      cpu: Option[String] = None,
      compiler: Option[String] = None
  ): Option[List[Unit]] =
    val names = modules.map(_._1)
    val files = names.forall(_.matches("\\w[\\w.-]*")) && names.distinct.sizeIs == names.size
    if sys.props("os.name") != "Linux" || !files then None
    else
      Try(Backend.building(out, keep = false)(dir =>
        Link(dir, modules, out, store, stats, cpu, compiler).run()
      )).toOption
        .flatten

  final private class Link(
      dir: Path,
      modules: List[(String, String)],
      out: Path,
      store: Path,
      stats: Boolean,
      cpu: Option[String],
      compiler: Option[String]
  ):
    private val texts = modules.toMap.view.mapValues(start.replaceFirstIn(_, "$1noinline {")).toMap
    private val cc = Backend.compilerFor(None, compiler)
    private val flags = Backend.cpuFlags(None, cpu)
    private val thin = Seq(cc, "-O2", "-flto=thin") ++ flags
    private val fresh = List.newBuilder[(String, Path)]

    /** Files have names in `dir`, which are in what the steps make, so that they do not depend on where `dir` is.
      * The name of a unit is there too, so it is part of the key of what it makes. */
    private def begin(command: Seq[String]): Process =
      ProcessBuilder(command*).directory(dir.toFile).redirectErrorStream(true).redirectOutput(Redirect.DISCARD).start()

    private def all(commands: List[Seq[String]]): Boolean =
      commands.grouped(sys.runtime.availableProcessors).forall(_.map(begin).map(_.waitFor()).forall(_ == 0))

    def run(): Option[List[Unit]] =
      val source = Backend.writeRuntime(dir, "fixed_rt.c")
      val runtime = thin ++ Seq("-std=c11", "-c") ++ (if stats then Seq("-DFX_STATS") else Nil)
      val here = (command: Seq[String]) => all(List(command.map(a => if a == source.toString then "fixed_rt.c" else a)))
      val names = modules.map(_._1)
      for
        tools <- KeptRuntime.known(runtime, source)
        if KeptRuntime.write(runtime, source, dir.resolve("fx-runtime.o"), c => if here(c) then 0 else 1) == 0
        bitcode <- steps(names.map(n => (n, s"$n.o", hash(tools, n, texts(n))))) { n =>
          val _ = Files.writeString(dir.resolve(s"$n.ll"), texts(n))
          thin ++ Seq("-Wno-override-module", "-c", "-o", s"$n.o", s"$n.ll")
        }
        every = names :+ "fx-runtime"
        index = "-Wl,--thinlto-index-only,--thinlto-emit-imports-files"
        if all(List(thin ++ Seq("-fuse-ld=lld", index, "-o", "program") ++ every.map(n => s"$n.o") :+ "-lm"))
        made = every.map(n => s"$n.o" -> hash(Files.readAllBytes(dir.resolve(s"$n.o")))).toMap
        objects <- steps(every.map { n =>
          val taken = Files.readAllLines(dir.resolve(s"$n.o.imports")).asScala.toList.map(i => s"$i ${made(i)}")
          val said = hash(Files.readAllBytes(dir.resolve(s"$n.o.thinlto.bc")))
          (n, s"$n-native.o", hash((tools :: n :: made(s"$n.o") :: said :: taken)*))
        }) { n =>
          Seq(cc, "-O2", "-ffunction-sections", "-fdata-sections") ++ flags ++
            Seq("-x", "ir", "-c", s"-fthinlto-index=$n.o.thinlto.bc", "-o", s"$n-native.o", s"$n.o")
        }
        last = Seq(cc, "-fuse-ld=lld", "-Wl,--gc-sections", "-o", out.toAbsolutePath.toString)
        if all(List(last ++ every.map(n => s"$n-native.o") :+ "-lm"))
      yield
        keep()
        every.map(n => Unit(n, bitcode.getOrElse(n, true), objects(n)))

    /** Each file of `files`, of a unit, by what it is made from: a kept one, or that of `command`. Whether it was kept. */
    private def steps(files: List[(String, String, String)])(command: String => Seq[String])
        : Option[Map[String, Boolean]] =
      val had = files.map { (n, file, key) =>
        val kept = if Files.isSymbolicLink(store) then None else read(store.resolve(key))
        kept.foreach(Files.write(dir.resolve(file), _))
        if kept.isEmpty then fresh += key -> dir.resolve(file)
        n -> kept.isDefined
      }.toMap
      Option.when(all(files.map(_._1).filterNot(had).map(command)))(had)

    /** Keep what this link made, now that all of it is known to be good, and no more than [[most]] files. A `store` that is
      * a symbolic link may lead to a directory of something else: nothing is kept there.
      */
    private def keep(): scala.Unit =
      try
        if !Files.isSymbolicLink(store) then
          val _ = Files.createDirectories(store)
          fresh.result().foreach((key, file) => write(store.resolve(key), Files.readAllBytes(file)))
          val files = Using.resource(Files.list(store))(_.iterator.asScala.filter(entry).toList)
          if files.sizeIs > most then
            files.map(f => Try(Files.getLastModifiedTime(f)).getOrElse(FileTime.fromMillis(0)) -> f)
              .sortBy(-_._1.toMillis).drop(most).foreach((_, f) => Files.deleteIfExists(f))
      catch case _: IOException => ()

  private def digest(bytes: Array[Byte]): Array[Byte] = MessageDigest.getInstance("SHA-256").digest(bytes)
  private def hash(bytes: Array[Byte]): String = java.util.HexFormat.of.formatHex(digest(bytes))
  private def hash(parts: String*): String = hash(parts.map(p => s"${p.length} $p").mkString.getBytes(UTF_8))

  /** What `file` has, which ends in its hash; none if it is not there, or not whole. Used now, it is kept longer. */
  private def read(file: Path): Option[Array[Byte]] =
    Option.when(entry(file))(file).flatMap(f => Try(Files.readAllBytes(f)).toOption).map(_.splitAt(32)).collect {
      case (sum, content) if java.util.Arrays.equals(sum, digest(content)) =>
        val _ = Try(Files.setLastModifiedTime(file, FileTime.fromMillis(System.currentTimeMillis())))
        content
    }

  /** Write `file` whole or not at all: other links may read and write it now. */
  private def write(file: Path, content: Array[Byte]): scala.Unit =
    val part = Files.createTempFile(file.getParent, "", ".part")
    try
      val _ = Files.write(part, digest(content) ++ content)
      val _ = Files.move(part, file, StandardCopyOption.ATOMIC_MOVE, StandardCopyOption.REPLACE_EXISTING)
    finally
      val _ = Files.deleteIfExists(part)
