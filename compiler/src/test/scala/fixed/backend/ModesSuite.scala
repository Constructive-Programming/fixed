package fixed.backend

import java.nio.file.Path

/** Every generic program in `compiler/src/test/fixed/modes` (a default build must compute what the baseline computes)
  * against its committed result. They take most of a minute, so four suites, which run side by side, take every fourth
  * program each: this one those whose index leaves `share`.
  */
abstract class ModesCorpus(share: Int) extends munit.FunSuite, EmitHarness:
  override val munitTimeout = scala.concurrent.duration.Duration(240, "s")

  /** `dup`s and `drop`s, in the default mode and with `--no-specialise`, of the programs whose traversals borrow, pinned
    * as `EmitSuite` pins those of the benchmarks. `borrow_excl`: `bumpSecond(build(1))` inlines both readers into `main`
    * and builds of the list only its last cell, the first two being only read ([[ScalarReplace]]). Where the modes
    * differ: by default a walk of a kept list goes to a copy that borrows it ([[Kept]]), and the list it builds is on
    * the frame of a caller that only reads it ([[Frames]]). That list owes no `drop`: against `--no-frames`, 12 fewer
    * run in `borrow_loops`, 17 in `known_steps`, 7 in `fip_moves` and 82 in `kept_source`.
    * Each of the two floats that `known_steps` shows drops the 4 arrays that its text takes. A caught failure is a cell.
    */
  private val traffic = Map(
    "borrow_loops" -> ((6L, 25L), (20L, 53L)),
    "borrow_excl" -> ((9L, 22L), (18L, 31L)),
    "borrow_deep" -> ((0L, 1499004L), (0L, 1499004L)),
    "known_steps" -> ((0L, 23L), (19L, 57L)),
    "fip_moves" -> ((6L, 28L), (11L, 37L)),
    "match_guards" -> ((0L, 40L), (0L, 40L)),
    "held_parts" -> ((90105L, 91253L), (179863L, 181011L)),
    "kept_source" -> ((13L, 108L), (128L, 291L)),
    "kept_loops" -> ((9L, 7000004L), (6000017L, 13000016L))
  )

  private val programs = Path.of("compiler", "src", "test", "fixed", "modes")

  corpus(programs).zipWithIndex.collect { case (name, i) if i % ModesCorpus.shares == share => name }.foreach { name =>
    test(s"$programs/$name prints its expected result"):
      val counts = checkFile(programs, name)
      traffic.get(name).foreach(assertEquals(countOps(counts), _))
  }

object ModesCorpus:
  val shares = 4

class Modes0Suite extends ModesCorpus(0):

  test("every share of the programs has its suite"):
    (0 until ModesCorpus.shares).foreach(i => Class.forName(s"fixed.backend.Modes${i}Suite"))

class Modes1Suite extends ModesCorpus(1)
class Modes2Suite extends ModesCorpus(2)
class Modes3Suite extends ModesCorpus(3)
