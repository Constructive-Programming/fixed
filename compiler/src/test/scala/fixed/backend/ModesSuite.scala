package fixed.backend

import java.nio.file.Path

/** Every generic program in `compiler/src/test/fixed/modes` (a default build must compute what the baseline computes)
  * against its committed result. They take most of a minute, so four suites, which run side by side, take every fourth
  * program each: this one those whose index leaves `share`.
  */
abstract class ModesCorpus(share: Int) extends munit.FunSuite, EmitHarness:

  /** `dup`s and `drop`s, in the default mode and with `--no-specialise`, of the programs whose traversals borrow, pinned
    * as `EmitSuite` pins those of the benchmarks. `borrow_excl`: `bumpSecond(build(1))` inlines both readers into `main`
    * and builds of the list only its last cell, the first two being only read ([[ScalarReplace]]). `borrow_deep`: its
    * two `Chain`s of 500,000 come from `unfold`, whose layers are frame cells by default ([[Steps]]) and dropped on the
    * heap with `--no-specialise`: 1,000,002 `drop`s more. The other differences: by
    * default a walk of a kept list goes to a copy that borrows it ([[Kept]]).
    */
  private val traffic = Map(
    "borrow_loops" -> ((8L, 41L), (20L, 53L)),
    "borrow_excl" -> ((9L, 22L), (18L, 31L)),
    "borrow_deep" -> ((4L, 1499010L), (4L, 1499010L)),
    "known_steps" -> ((2L, 32L), (19L, 49L)),
    "fip_moves" -> ((6L, 31L), (11L, 38L)),
    "match_guards" -> ((0L, 40L), (0L, 40L)),
    "kept_source" -> ((21L, 191L), (129L, 299L)),
    "kept_loops" -> ((1000009L, 10000015L), (6000015L, 18000021L))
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
