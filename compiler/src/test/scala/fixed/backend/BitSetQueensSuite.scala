package fixed.backend

import java.nio.file.{Files, Path}

/** The N-Queens that CI measures (`bench/comparison/bitops/queens/queens.fixed`) on each provider of `BitSet`
  * (`spec/stdlib.md` Rule S4.9.n); `modes/bit_set` has the operations one by one.
  */
class BitSetQueensSuite extends munit.FunSuite, EmitHarness:
  private val source = Files.readString(Path.of("bench", "comparison", "bitops", "queens", "queens.fixed"))
  private val answers = List(1 -> 1, 2 -> 0, 3 -> 0, 4 -> 2, 8 -> 92, 10 -> 724, 13 -> 73712)

  /** What a run on a word may allocate: the array of the counts and the texts, since the search builds no tree. */
  private val most = 3L

  /** Where the program chooses a provider by the size of the board. */
  private val choice = "if n <= 64: counts(n, u64.upTo(n)) else: counts(n, BitArray.upTo(n))"

  /** The program, or with a `provider` the program with every set on it. */
  private def on(provider: String): String =
    assert(source.contains(choice))
    if provider == "chosen" then source else source.replace(choice, s"counts(n, $provider.upTo(n))")

  private def built(provider: String): Path =
    val unit = Native.compiled(s"queens_$provider.fixed", on(provider))
    assertEquals(unit.diagnostics, Nil)
    val ir = Backend.linkages(unit, Mode.Default).fold(ds => fail(s"lowering failed: $ds"), _._2)
    Backend.ship(ir(false), dir.resolve(s"queens_$provider"), checks = true, stats = true)
      .fold(d => fail(d.message), identity)

  for provider <- List("chosen", "u32", "u64", "BitArray") do
    test(s"the CI queens count every board on $provider"):
      val exe = built(provider)
      for (n, count) <- answers do
        val (code, out, err) = Native.run(exe, s"$n\n")
        assertEquals((code, out), (0, s"$count\n"), err)
        val counts = Native.counters(err)
        assertEquals(counts("allocs"), counts("frees"), s"leak: $err")
        if provider != "BitArray" then assert(counts("allocs") <= most, err)

  test("a board too large for the word stops, and gives no count"):
    for (provider, n) <- List("u32" -> 33, "u32" -> 40, "u64" -> 65) do
      val (code, out, err) = Native.run(built(provider), s"$n\n")
      assertNotEquals(code, 0)
      assertEquals(out, "")
      assert(err.contains("arithmetic overflow"), err)
