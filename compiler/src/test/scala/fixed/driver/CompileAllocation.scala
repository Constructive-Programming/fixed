package fixed.driver

import java.io.OutputStream
import java.lang.management.ManagementFactory
import java.nio.file.{Files, Path, StandardCopyOption}

import fixed.cli.Commands

/** What the compiler allocates for a few programs, against `bench/compile-allocation.txt`. It fails for one that
  * allocates a tenth more than is recorded there. Unlike a time, that says the same on every machine.
  *
  * It has a JVM of its own, since only the allocation of a whole JVM can be read:
  * `sbt "compiler/Test/runMain fixed.driver.CompileAllocation"`, with `FIXED_REGEN=1` to record.
  */
object CompileAllocation:
  private val record = Path.of("bench", "compile-allocation.txt")
  private val programs = List("runtime/nat_loop", "runtime/strings", "imaging/filter_chain")
  private val allowed = 1.10

  private val threads = ManagementFactory.getThreadMXBean match
    case t: com.sun.management.ThreadMXBean => t
    case other                              => sys.error(s"$other does not count allocation")

  /** The megabytes that a compile of `program`, copied to `dir`, allocates. */
  private def compiled(dir: Path)(program: String): Long =
    val source = dir.resolve(s"${Path.of(program).getFileName}.fixed")
    val _ = Files.copy(Path.of("bench", s"$program.fixed"), source, StandardCopyOption.REPLACE_EXISTING)
    val before = threads.getTotalThreadAllocatedBytes
    val silent = OutputStream.nullOutputStream
    val code = Console.withOut(silent)(Console.withErr(silent):
      Commands.run(Array("compile", source.toString, "-o", s"$source.ll")))
    assert(code == 0, s"$program does not compile")
    (threads.getTotalThreadAllocatedBytes - before) / 1000000

  def main(args: Array[String]): Unit =
    val dir = Files.createDirectories(Path.of("target", "compile-allocation"))
    val first = compiled(dir)(programs.head)
    val later = programs.map(p => p -> List.fill(9)(compiled(dir)(p)).drop(4).sorted.apply(2))
    val found = (s"first ${programs.head}" -> first) :: later
    if sys.env.contains("FIXED_REGEN") then
      val _ = Files.writeString(record, found.map((name, mb) => s"$name $mb\n").mkString)
    val recorded =
      Files.readString(record).linesIterator.map(l => l.take(l.lastIndexOf(' ')) -> l.split(' ').last.toLong)
        .toMap
    found.foreach((name, mb) => println(f"$name%-24s $mb%6d MB, recorded ${recorded(name)}%6d"))
    val over = found.filter((name, mb) => mb > recorded(name) * allowed).map(_._1)
    if over.nonEmpty then
      System.err.println(
        s"${over.mkString(", ")}: a compile allocates over a tenth more than $record has. Find out why, or record it with FIXED_REGEN=1."
      )
      sys.exit(1)
