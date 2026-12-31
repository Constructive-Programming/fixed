package fixed.backend

import java.nio.file.{Files, Path}

import scala.jdk.CollectionConverters.*
import scala.sys.process.Process

import fixed.driver.{CompilationUnit, Compiler}
import fixed.source.SourceFile

/** The runtime's bitcode is taken from an earlier build only where all that decides it is the same, and a build leaves no files behind. */
class KeptRuntimeSuite extends munit.FunSuite:

  private val root = Files.createDirectories(Path.of("target", "kept-runtime-tests"))
  private val command = Seq("clang", "-O2", "-std=c11", "-c", "-emit-llvm")
  private def fresh(): Path = Files.createTempDirectory(root, "t")

  test("the second build takes what the first kept; without a usable directory the runtime is compiled"):
    val (dir, cache) = (fresh(), fresh())
    val source = Backend.writeRuntime(dir, "fixed_rt.c")
    val calls = java.util.concurrent.atomic.AtomicInteger()
    val built = (name: String, at: Path) =>
      val run = (cmd: Seq[String]) => { val _ = calls.incrementAndGet(); Process(cmd).! }
      assertEquals(KeptRuntime.fromDisk(command, source, dir.resolve(name), run, at), 0)
      (Files.readAllBytes(dir.resolve(name)).toSeq, calls.get)
    val (first, _) = built("a.bc", cache.resolve("fixed"))
    assertEquals(built("b.bc", cache.resolve("fixed")), (first, 1))
    val kept = Files.list(cache.resolve("fixed")).toList
    assertEquals(kept.size, 1)
    val _ = Files.write(kept.get(0), Array.empty[Byte])
    assertEquals(built("c.bc", cache.resolve("fixed")), (first, 2), "an empty entry is not bitcode")
    assertEquals(built("d.bc", source), (first, 3), "a file is no directory")

  test("each input changes the key alone; the directory of the source does not"):
    val runtime = () => Backend.writeRuntime(fresh(), "fixed_rt.c")
    val key = (cmd: Seq[String], source: Path) => KeptRuntime.key(cmd, source).getOrElse(fail("no key"))
    val base = key(command, runtime())
    assertEquals(key(command, runtime()), base)
    val edited = (name: String) =>
      val source = runtime()
      val at = source.resolveSibling(name)
      val _ = Files.writeString(at, Files.readString(at) + "\nextern int fx_edited;\n")
      key(command, source)
    val clang = fresh().resolve("clang").toAbsolutePath
    val _ = Files.writeString(clang, "#!/bin/sh\nexec clang -fno-unwind-tables \"$@\"\n")
    assert(clang.toFile.setExecutable(true))
    val others = Map(
      "source" -> edited("fixed_rt.c"),
      "header" -> edited("fixed_rt_shared.h"),
      "macro" -> key(command :+ "-DFX_STATS", runtime()),
      "option without a macro" -> key(command :+ "-fno-unwind-tables", runtime()),
      "processor" -> key(command :+ "-march=native", runtime()),
      "another clang" -> key(clang.toString +: command.tail, runtime())
    )
    assertEquals(others.filter(_._2 == base).keySet, Set.empty)
    assertEquals(others.values.toSet.size, others.size)
    assertEquals(KeptRuntime.key("no-such-clang" +: command.tail, runtime()), None)

  test("a build leaves its output alone in the directory; with saveTemps the files it made on the way are there too"):
    val unit = Compiler.compile(CompilationUnit(SourceFile.fromString("p.fixed", "fn main() -> u64 = 7\n")))
    val ir = Backend.compile(unit, Mode.Default).fold(ds => fail(s"$ds"), identity)
    val shipped = (saveTemps: Boolean) =>
      val dir = fresh()
      val _ = Backend.ship(ir, dir.resolve("p"), saveTemps = saveTemps).fold(d => fail(d.message), identity)
      (Files.list(dir).toList.asScala.map(_.getFileName.toString).toSet, Files.readAllBytes(dir.resolve("p")).toSeq)
    val ((alone, executable), (all, same)) = (shipped(false), shipped(true))
    assertEquals(alone, Set("p"))
    assertEquals(all, Set("p", "p.ll", "p.rt.bc", "fixed_rt.c", "fixed_rt_shared.h", "fixed_rt_continuation.h"))
    assert(executable == same, "the directory of a build shows in its executable")

  test("the directory of a build that fails is gone"):
    val made = scala.collection.mutable.ListBuffer.empty[Path]
    val _ = intercept[java.io.IOException](Backend.building(fresh().resolve("p"), keep = false) { dir =>
      made += Files.writeString(dir.resolve("p.ll"), "")
      Files.readString(dir.resolve("none"))
    })
    assertEquals(made.toList.map(p => Files.exists(p.getParent)), List(false))
