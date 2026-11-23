package fixed.backend

import java.nio.file.Path

import fixed.util.{DiagCode, SourceFile}
import fixed.{CompilationUnit, Compiler}

/** Programs (examples, benchmarks and small inline ones) through the whole slice pipeline: check, lower, emit, `clang`, run. Each run
  * compares standard output and checks the runtime's counters: every allocation is freed
  * (slice §4.8), and every frame cell released by a reset of its scope. These tests need `clang`
  * and fail, not skip, without it.
  */
class EmitSuite extends munit.FunSuite:

  private val dir = Path.of("target", "emit-tests")

  /** The build modes every program runs in (Rule CM5.7). */
  private val modes = List(Mode.Default, Mode.NoSpecialise)

  /** The default mode without fusion ([[Fusion]]): the programs of `bench/runtime` and of `modes`
    * also run in it, and must print the same.
    */
  private val unfused = Mode.Default.copy(fusion = false)

  /** The LLVM IR of `source` in build mode `mode`, or the backend's diagnostics. */
  private def lowered(name: String, source: String, mode: Mode = Mode.Default) =
    val unit = Compiler.compile(CompilationUnit(SourceFile.fromString(s"$name.fixed", source)))
    assert(!unit.hasErrors, unit.diagnostics)
    Backend.compile(unit, mode)

  /** LLVM IR for `source` in build mode `mode`. */
  private def ir(name: String, source: String, mode: Mode): String =
    lowered(name, source, mode).fold(ds => fail(s"lowering failed: $ds"), identity)

  /** Exit code, standard output, standard error of a test build (checks, counters and external
    * functions, as `fixed ship --stats` builds them), or with `plain` of the build `fixed ship` makes.
    */
  private def run(name: String, source: String, stdin: String, mode: Mode, plain: Boolean = false) =
    val built = ir(name, source, mode.copy(internal = plain))
    val exe =
      Backend.ship(built, dir.resolve(s"$name-$mode${if plain then "-plain" else ""}"), !plain, !plain)
        .fold(d => fail(d.message), identity)
    Native.run(exe, stdin)

  /** Run `source` in every build mode (Rule CM5.7), expect exit 0, `expected` on stdout and no leak;
    * the runtime's counters per mode. The plain build (no checks, no counters, internal functions,
    * the runtime inlined differently) must print the same.
    */
  private def check(
      name: String,
      source: String,
      expected: String,
      stdin: String = "",
      in: List[Mode] = modes
  ): Map[Mode, Map[String, Long]] =
    in.map { mode =>
      val (code, out, err) = run(name, source, stdin, mode)
      assertEquals(code, 0, s"$mode: $err")
      assertEquals(out, expected, mode)
      val counts = Native.counters(err)
      assert(counts.contains("allocs") && counts.contains("frees"), s"$mode: no runtime counters: $err")
      assertEquals(counts.get("allocs"), counts.get("frees"), s"$mode: leak: $err")
      assertEquals(counts.get("frame_allocs"), counts.get("frame_frees"), s"$mode: a frame cell never reset: $err")
      assertEquals(run(name, source, stdin, mode, plain = true).take(2), (0, expected), s"$mode, plain build")
      mode -> counts
    }.toMap

  private val header = "use std.io.Console\n\n"

  /** Examples with golden files (`examples/golden/<name>.in`, `.out`): the slice's required set. */
  private val goldens = List("01_basics", "03_option_result", "04_json", "05_phantom_types")

  goldens.foreach { name =>
    test(s"example $name matches its golden output"):
      val golden = (ext: String) => java.nio.file.Files.readString(Path.of("examples", "golden", s"$name.$ext"))
      check(name, java.nio.file.Files.readString(Path.of("examples", s"$name.fixed")), golden("out"), golden("in"))
  }

  /** Every runtime benchmark in `bench/runtime`, and every generic program in
    * `compiler/src/test/fixed/modes` (a default build must compute what the baseline computes), each
    * against its committed result.
    */
  private val programs =
    List(Path.of("bench", "runtime"), Path.of("compiler", "src", "test", "fixed", "modes")).flatMap {
      dir =>
        java.nio.file.Files.list(dir).toArray.toList.map(_.toString).collect {
          case p if p.endsWith(".fixed") => dir -> Path.of(p).getFileName.toString.stripSuffix(".fixed")
        }.sorted
    }

  /** Reuses without a test, `rc == 1` tests passed, tests failed, and witness calls. */
  private def sites(counts: Map[String, Long]): List[Long] =
    List("reuse_excl", "reuse_test_pass", "reuse_test_fail", "wops").map(counts(_))

  /** [[sites]] of each benchmark in the default mode and with `--no-specialise`: that a clone runs,
    * not only that it is in the IR.
    *
    * Every benchmark reads its sizes from its `.input`, one `readSize` per line; with
    * `--no-specialise` each calls `Result.fold` on the parsed line through its table, one witness
    * call: 2 in the benchmarks whose input has two lines, 1 in `acc_loop`, `bintrees`, `inversions`,
    * `rbset`, `strings`, `temps` and `tree_twice`.
    *
    * Fused sites ([[Fusion]], Rule 7.4.b.1) build no list, so they reverse nothing, and their loops
    * are built at the site's types in every mode, so they call no witness. A consumer (a function
    * folding its parameter once) called with a fresh `unfold` is inlined and its fold fused:
    * `records`' and `fail_chain`'s `total`, `fresh_map`'s `bump_sum`. So `nat_loop`,
    * `list_pipeline`, `temps`, `fail_chain` (its abort's payload, a `Stop` of one `u64`, is an
    * immediate) and `fresh_map` are fused throughout and reuse nothing. `records`: each `Order` the
    * step builds is passed, owned alone, to `discount`, which rebuilds it in place, 100 × 10,000
    * times: by default without a test (its exclusive version), after one with `--no-specialise`.
    * `acc_loop`: only `step`'s `Acc` is reused, 2,000,000 times, the same way.
    *
    * A structure that is kept is built by a derived `unfold`. A list is reversed in place (one
    * reuse per element) and, with `--no-specialise`, its `unfold` makes 3 witness calls per element,
    * a `map` 2 per element, a left fold 1. A tree (`bintrees`, `scratch_tree`: two folds read it, so
    * it is built) is not reversed; its `unfold` makes 2 witness calls per `Node`, its folds none
    * (the tree holds no value): `bintrees` 2 × (2^20 − 1), `scratch_tree` 20,000 × 2 × 63.
    * `shared_map`'s `bump_sum(base, i)` is not inlined (`base` is kept, not a fresh producer):
    * `base` reversed, 10,000, and each of the 200 maps reverses its fresh list, 200 × 10,000, and
    * fails a test on each cell of the shared `base`, 200 × 10,000; calls 3 × 10,000 to build `base`, 200 × 3 × 10,000 for the maps
    * and their folds, and 10,000 for the last fold of `base`.
    * `closures`: its 16 functions reversed, and 16 × 3 + 200,000 × 16 calls (each value
    * folds the list). `generic_sum`: both lists of 10,000 reversed, 2 × 3 × 10,000 calls to build
    * them, and per round 3 per element of each list (`total` 1, `above` 2), 200 × 6 × 10,000.
    * `points`: its 5,000 points reversed once, and per round `map` reverses its fresh list (200 ×
    * 5,000 reuses) after a failed test per cell (the points are shared); calls 3 × 5,000, and per
    * round 3 per element (`map` 2, the fold 1).
    * `inversions`: 5,000 keys reversed, 3 × 5,000 to build them, 3 × 5,000 for the `para`, and 1
    * per element of every rest its step folds, 5,000 × 4,999 / 2. `pairs`: 5,000 tuples reversed
    * once, and per round `map` reverses its fresh list (200 × 5,000 reuses) after a failed test per
    * cell (`xs` is shared); calls 3 × 5,000, and per round 4 per element (`map` 2, two folds 1 each)
    * and 1 per `Just` folded, 4,285 of the 5,000 (`i % 7 != 0`): 200 × (20,000 + 4,285).
    * `tree_twice`: `map` copies the shared tree, a failed test per node, 1,000,000; with
    * `--no-specialise` per node 3 calls to build it, 1 for `map` and 1 for each of the two folds.
    * `strings`: the accumulator tuple rebuilt by each of the 1,000,000 steps, without a test by
    * default. `rbset`: the cells rebuilt on each insertion path (a red node in `ins`, the cells
    * `balL` and `balR` rebuild from the ones they match, the root in `black`), 6,283,039 in all,
    * of which n − 1 are taken without a test by default.
    */
  private val reuseSites = Map(
    "bintrees" -> (List(0L, 0L, 0L, 0L), List(0L, 0L, 0L, 1 + 2 * ((1L << 20) - 1))),
    "nat_loop" -> (List(0L, 0L, 0L, 0L), List(0L, 0L, 0L, 2L)),
    "list_pipeline" -> (List(0L, 0L, 0L, 0L), List(0L, 0L, 0L, 2L)),
    "records" -> (List(1000000L, 0L, 0L, 0L), List(0L, 1000000L, 0L, 2L)),
    "fail_chain" -> (List(0L, 0L, 0L, 0L), List(0L, 0L, 0L, 2L)),
    "shared_map" -> (
      List(10000L + 200 * 10000, 0L, 200L * 10000, 0L),
      List(0L, 10000L + 200 * 10000, 200L * 10000, 2 + 3 * 10000L + 200L * 3 * 10000 + 10000)
    ),
    "fresh_map" -> (List(0L, 0L, 0L, 0L), List(0L, 0L, 0L, 2L)),
    "acc_loop" -> (List(2000000L, 0L, 0L, 0L), List(0L, 2000000L, 0L, 1L)),
    "points" -> (List(1005000L, 0L, 1000000L, 0L), List(0L, 1005000L, 1000000L, 2 + 3 * 5000L + 200L * 3 * 5000)),
    "temps" -> (List(0L, 0L, 0L, 0L), List(0L, 0L, 0L, 1L)),
    "scratch_tree" -> (List(0L, 0L, 0L, 0L), List(0L, 0L, 0L, 2 + 20000L * 2 * 63)),
    "closures" -> (List(16L, 0L, 0L, 0L), List(0L, 16L, 0L, 2 + 16L * 3 + 200000L * 16)),
    "generic_sum" -> (List(20000L, 0L, 0L, 0L), List(0L, 20000L, 0L, 2 + 6 * 10000L + 200L * 6 * 10000)),
    "inversions" -> (List(5000L, 0L, 0L, 0L), List(0L, 5000L, 0L, 1 + 6 * 5000L + 5000L * 4999 / 2)),
    "pairs" -> (List(1005000L, 0L, 1000000L, 0L), List(0L, 1005000L, 1000000L, 2 + 3 * 5000L + 200L * 24285)),
    "rbset" -> (List(199999L, 6083040L, 0L, 0L), List(0L, 6283039L, 0L, 1L)),
    "strings" -> (List(1000000L, 0L, 0L, 0L), List(0L, 1000000L, 0L, 1L)),
    "tree_twice" -> (List(0L, 0L, 1000000L, 0L), List(0L, 0L, 1000000L, 1 + 6 * 1000000L))
  )

  /** Allocations of each benchmark in every mode, a fact the design fixes; each ends with its
    * printed string, 1, and reading its sizes costs 2 per line of input (the line and the `Parsed`
    * cell). Fully fused ([[Fusion]]): `nat_loop`, `list_pipeline`, `fail_chain` and `fresh_map`
    * allocate nothing else, `acc_loop` its initial `Acc`, reused by every step. `records`: 100
    * rounds of 10,000 `Order`s, one per step, which `discount` rebuilds in place; no list, no
    * layer, no closure. A tree that is kept costs per `Node` the layer its step returns and the
    * cell (a `Leaf` is static): `bintrees` 2 × (2^20 − 1), and its line of two numbers, 2 `show`s
    * and 2 `concat`s; `scratch_tree` 20,000 × 2 × 63. A list built by `upto(n)` and kept costs per
    * element the `Cons` layer and the cell, and once `upto`'s closure, 2n + 1: `shared_map`'s
    * `base`, 20,001, and its 200 maps, shared so never reused, 200 × 10,000. `points`: its list,
    * 2 × 5,000 + 1, and per round the fresh list of `map`, 200 × 5,000 (a `P` of two `u32` is an
    * immediate, Rule CM3.5: no cell of its own).
    * `closures`: per function a layer, a cell and the closure, and `ops`' closure, 3 × 16 + 1.
    * `generic_sum`: two lists, 2 × 20,001, the closure of `above`, which captures `lim`, in each of
    * its 400 calls, and the printed line, 7 strings; with `--no-specialise` also `total`'s closure,
    * which captures its witness, in each of its 400 calls ([[tableClosures]]). `inversions`: the
    * keys, 10,001, and per key a frame of `para`'s stack and the closure of the fold, which captures
    * the key, 2 × 5,000. `pairs`: the tuples, 3 × 5,000 + 1, and per round the fresh list of `map`
    * and a `Just` for 4,285 of the 5,000 (`Nothing` is static), 200 × 9,285. `rbset`: per key its new
    * cell, and a cell for each black node an insertion passes (`balL` and `balR` build theirs after
    * `ins` released the node), 2,497,983: counted, by instrumenting `ins` in `c/rbset.c`, which
    * builds the same tree (a count of its calls on a black node whose key differs). `strings`:
    * per key the number's string and the concatenation, and the initial tuple. `tree_twice`: per
    * node a layer and a cell, `build`'s closure, and per node the copy `map` makes; 4 strings.
    */
  private val allocations = Map(
    "nat_loop" -> 5L,
    "list_pipeline" -> 5L,
    "points" -> (2L * 5000 + 1 + 200L * 5000 + 5),
    "acc_loop" -> 4L,
    "bintrees" -> (2L * ((1L << 20) - 1) + 4 + 2),
    "scratch_tree" -> (20000L * 2 * 63 + 5),
    "records" -> (100L * 10000 + 5),
    "fail_chain" -> 5L,
    "shared_map" -> (2L * 10000 + 1 + 200L * 10000 + 5),
    "fresh_map" -> 5L,
    "closures" -> (3L * 16 + 1 + 5),
    "generic_sum" -> (2L * 20001 + 400 + 7 + 4),
    "inversions" -> (10001L + 2 * 5000 + 3),
    "pairs" -> (3L * 5000 + 1 + 200L * 9285 + 5),
    "rbset" -> (200000L + 2497983 + 3),
    "strings" -> (2L * 1000000 + 1 + 3),
    "tree_twice" -> (2L * 1000000 + 1 + 1000000 + 4 + 2)
  )

  /** Allocations a benchmark adds with `--no-specialise`: closures that capture a witness. */
  private val tableClosures = Map("generic_sum" -> 400L)

  /** Heap and frame allocations of the benchmarks that place frame cells ([[Frames]]), the same in
    * both modes; every other benchmark places none. `temps` bumps the `Box3` of each of its 2,000,000
    * fold steps in the fused loop's frame, through `make#frame`; its heap holds only the printed
    * string and its input line and `Parsed` cell (the list, the layers its step returned and
    * `upto`'s closure, 4,000,001 cells, are fused away).
    */
  private val placed = Map("temps" -> (3L, 2000000L))

  programs.foreach { (dir, name) =>
    test(s"$dir/$name prints its expected result"):
      val read = (ext: String) => java.nio.file.Files.readString(dir.resolve(s"$name.$ext"))
      val input = if dir.endsWith("runtime") then read("input") else ""
      val counts = check(name, read("fixed"), read("expected"), input, modes :+ unfused)
      reuseSites.get(name).foreach { (default, plain) =>
        assertEquals(sites(counts(Mode.Default)), default, "default")
        assertEquals(sites(counts(Mode.NoSpecialise)), plain, "--no-specialise")
        modes.foreach { m =>
          val frames = counts(m)("frame_allocs")
          placed.get(name).fold(assertEquals(frames, 0L, m))(p => assertEquals((counts(m)("allocs"), frames), p, m))
        }
      }
      allocations.get(name).foreach { n =>
        assertEquals(counts(Mode.Default)("allocs"), n, Mode.Default)
        assertEquals(counts(Mode.NoSpecialise)("allocs"), n + tableClosures.getOrElse(name, 0L), Mode.NoSpecialise)
      }
  }

  test("a fused unfold allocates no list; a list used twice or kept is built (Rule 7.4.b.1)"):
    val upto = "fn upto(n: u64) -> List of u64 =\n    List.unfold(0, (i) ->\n        if i >= n:\n" +
      "            List.Nil\n        else:\n            List.Cons(i, i + 1)\n    )\n\n"
    val src = header + upto + "fn main() -> () with Console + Overflow =\n    let xs = upto(1000)\n" +
      "    Console.printLine((xs.fold(0, (a, x) -> a + x) + xs.fold(0, (a, _) -> a + 1)).show())\n" +
      "    let ys = upto(1000)\n    let s = ys.fold(0, (a, x) -> a + x)\n" +
      "    Console.printLine((if s > 3: ys.length() else: 0).show())\n" +
      "    Console.printLine(upto(1000).fold(0, (a, x) -> a + x).show())\n"

    /** Each list that must exist: 1,000 `Cons` layers its step returns, 1,000 cells and `upto`'s
      * closure, 2,001; the fused third costs nothing; 3 strings. Unfused, the third is built too.
      */
    val counts = check("fusion_counts", src, "500500\n1000\n499500\n", in = modes :+ unfused)
    modes.foreach(m => assertEquals(counts(m)("allocs"), 2 * 2001L + 3, m))
    assertEquals(counts(unfused)("allocs"), 3 * 2001L + 3)
    modes.foreach { m =>
      val loops = Native.definitions(ir("fusion_counts", src, m)).collect {
        case (n, (_, f)) if n.startsWith("@\"fx_u_fused.") => f
      }
      assert(loops.nonEmpty && loops.forall(_.contains(".in, %entry ]")), s"$m: a fused loop that does not jump back")
    }

  test("a record accumulator of an inlined consumer is rebuilt in place (Rule 7.4.b.1)"):
    val src = header + "data B:\n    B(a: u64, b: u64)\n\nfn upto(n: u64) -> List of u64 =\n" +
      "    List.unfold(0, (i) -> if i >= n: List.Nil else: List.Cons(i, i + 1))\n\n" +
      "fn pair(xs: List of u64) -> u64 =\n    let p = xs.fold(B.B(0, 1), (acc, x) -> B.B(acc.a + x, acc.b + 1))\n" +
      "    p.a + p.b\n\nfn main() -> () with Console =\n    Console.printLine(pair(upto(1000)).show())\n"

    /** `pair` is inlined into `main` and fused: the initial `B` and the string are allocated, and
      * each of the 1,000 steps rebuilds the `B` in its cell: by default without a test (the loop
      * owns it alone), after one with `--no-specialise`; no list, so no witness call.
      */
    val counts = check("fusion_record", src, "500501\n", in = modes :+ unfused)
    modes.foreach(m => assertEquals(counts(m)("allocs"), 2L, m))
    assertEquals(sites(counts(Mode.Default)), List(1000L, 0L, 0L, 0L))
    assertEquals(sites(counts(Mode.NoSpecialise)), List(0L, 1000L, 0L, 0L))

  /** Per program of `modes`: the functions that call a fused loop, those that do not, and those
    * inlined wherever they are called, so no longer emitted (consumers, [[Fusion]]). A `handle`
    * subject is a function of its own, so `guarded` and `deep` gone is what shows them fused.
    */
  private val fusing = List(
    (
      "fusion_shapes",
      List("main", "twiceOf", "shape", "labelled", "total", "piped", "nested"),
      List("noisy", "both", "selfish"),
      Nil
    ),
    (
      "fusion_params",
      List("main", "ofList", "ofTree", "captured", "mapped", "chained", "record", "aliased"),
      List("kept", "twiceOf", "selfish", "twice", "again"),
      List("shape", "weighted", "described", "pair", "guarded", "doubled", "both", "deep")
    )
  )

  fusing.foreach { (name, yes, no, gone) =>
    test(s"$name: which functions call a fused loop"):
      val src = java.nio.file.Files.readString(Path.of("compiler", "src", "test", "fixed", "modes", s"$name.fixed"))
      modes.foreach { m =>
        val code = ir(name, src, m)
        val fns = Native.definitions(code)
        val fusing = (f: String) => fns.get(s"@\"fx_u_$f\"").exists(_._2.contains("@\"fx_u_fused."))
        yes.foreach(f => assert(fusing(f), s"$m: $f"))
        no.foreach(f => assert(!fusing(f), s"$m: $f"))
        gone.foreach(f => assert(!code.contains(s"@\"fx_u_$f\""), s"$m: $f"))
      }
  }

  test("every benchmark has its reuse sites and allocations pinned"):
    val bench = programs.collect { case (d, n) if d.endsWith("runtime") => n }.toSet
    assertEquals(bench, reuseSites.keySet)
    assertEquals(bench, allocations.keySet ++ placed.keySet)

  test("hello world"):
    check(
      "hello",
      header + "fn main() -> () with Console =\n    Console.printLine(\"Hello, world!\")\n",
      "Hello, world!\n"
    )

  /** A program's functions but its entry are `internal` (`EmitLLVM.linkage`), so the optimiser
    * deletes one whose every call it inlined, and its name is not in the plain executable; the test
    * build, like `fixed ship --stats`, keeps them external, and an out-of-line copy of each.
    */
  test("a function called once is internal, and absent from the plain executable once inlined"):
    val src = header + "fn once(n: u64) -> u64 =\n    n * 3 + 1\n\n" +
      "fn main() -> () with Console =\n    Console.printLine(once(4).show())\n"
    val _ = check("once", src, "13\n", in = List(Mode.Default))
    val text = ir("once", src, Mode.Default)
    assert(text.contains("\ndefine internal i64 @\"fx_u_once\"(") && text.contains("\ndefine i8 @\"fx_u_main\"("), text)
    val named = (exe: String) =>
      String(java.nio.file.Files.readAllBytes(dir.resolve(exe)), "ISO-8859-1").contains("fx_u_once")
    assert(!named(s"once-${Mode.Default}-plain"), "the plain build keeps the inlined function")
    assert(named(s"once-${Mode.Default}"), "the test build drops the inlined function")

  test("scalar arithmetic, comparisons and show"):
    val src = header +
      """|fn report(a: i64, b: u64) -> () with Console + Overflow =
         |    Console.printLine((a * 6 - 50).show())
         |    Console.printLine((b / 2).show().concat(" ").concat((b % 2).show()))
         |    Console.printLine((2.5 * 4.0).show())
         |    Console.printLine((1.0 / 3.0).show())
         |    Console.printLine((a > 3 && b <= 3).show())
         |    Console.printLine((-a).show())
         |
         |fn main() -> () with Console + Overflow =
         |    report(7, 3)
         |""".stripMargin
    check("arith", src, "-8\n1 1\n10.0\n0.3333333333333333\ntrue\n-7\n")

  test("calls, if, let, strings shared and dropped"):
    val src = header +
      """|fn twice(s: String) -> String =
         |    s.concat(s)
         |
         |fn ignore(s: String) -> u64 =
         |    1
         |
         |fn pick(c: bool, a: String, b: String) -> String =
         |    if c:
         |        a
         |    else:
         |        b.concat("!")
         |
         |fn main() -> () with Console =
         |    let greeting = "hi".concat(" there")
         |    Console.printLine(twice(greeting))
         |    Console.printLine(ignore(greeting).show())
         |    Console.printLine(pick(false, greeting, greeting))
         |    Console.printLine(pick(greeting == "hi there", "yes", "no"))
         |""".stripMargin
    check("strings", src, "hi therehi there\n1\nhi there!\nyes\n")

  test("readLine from standard input"):
    val src = header +
      """|fn greet(name: String) -> () with Console =
         |    Console.printLine("Hello, ".concat(name).concat("!"))
         |
         |fn main() -> () with Console =
         |    let name = Console.readLine()
         |    greet(name)
         |""".stripMargin
    check("stdin", src, "Hello, Ada!\n", stdin = "Ada\n")

  test("&& short-circuits; integer division by zero panics"):
    val src = header +
      """|fn div(a: i64, b: i64) -> i64 with Arithmetic =
         |    a / b
         |
         |fn main() -> () with Console + Arithmetic =
         |    Console.printLine((false && div(1, 0) == 0).show())
         |    Console.printLine(div(1, 0).show())
         |""".stripMargin
    modes.foreach { mode =>
      val (code, out, err) = run("divzero", src, "", mode)
      assertEquals(out, "false\n", mode)
      assertEquals(code, 101, mode)
      assert(err.contains("panic: integer division by zero"), s"$mode: $err")
    }

  test("data, match, tuples, closures with captures, generic instances"):
    val src = header +
      """|data Shape:
         |    Circle(r: f64)
         |    Rect(w: f64, h: f64)
         |    Named(label: String, inner: Shape)
         |
         |fn area(s: Shape) -> f64 =
         |    s.fold((r) -> 3.0 * r * r, (w, h) -> w * h, (_, a) -> a)
         |
         |fn describe(s: Shape) -> String =
         |    match s:
         |        Shape.Named(label, _) => label
         |        _ => "anonymous"
         |
         |fn swap(p: (A, B)) -> (B, A) =
         |    let (a, b) = p
         |    (b, a)
         |
         |fn upto(n: u64) -> List of u64 =
         |    List.unfold(0, (i) -> if i >= n: List.Nil else: List.Cons(i, i + 1))
         |
         |fn main() -> () with Console =
         |    let s = Shape.Named("box", Shape.Rect(2.0, 3.5))
         |    Console.printLine(describe(s).concat(" ").concat(area(s).show()))
         |    let suffix = "!"
         |    upto(3).fold((), (_, i) -> Console.printLine(i.show().concat(suffix)))
         |    let p = swap(("x", 7))
         |    Console.printLine(p.second.concat(p.first.show()))
         |""".stripMargin
    check("data", src, "box 7.0\n0!\n1!\n2!\nx7\n")

  test("abortive effect: the handler catches an abort raised inside a fold callback, and drops run"):
    val src = header +
      """|fn check(n: u64) -> u64 with Fail of String =
         |    if n > 2:
         |        Fail.fail("too big: ".concat(n.show()))
         |    else:
         |        n
         |
         |fn total(xs: List of u64) -> u64 with Fail of String + Overflow =
         |    xs.fold(0, (acc, x) -> acc + check(x))
         |
         |fn run(xs: List of u64) -> String with Overflow =
         |    handle total(xs):
         |        Fail.fail(e) => e
         |        return(v) => v.show()
         |
         |fn main() -> () with Console + Overflow =
         |    Console.printLine(run([1, 2]))
         |    Console.printLine(run([1, 5, 2]))
         |""".stripMargin
    check("abort", src, "3\ntoo big: 5\n")

  test("arguments are evaluated left to right, before the call (spec/quantities.md Rule Q9.2)"):
    val src = header +
      "fn a() -> u64 with Console =\n    Console.printLine(\"a\")\n    1\n" +
      "fn b() -> u64 with Console =\n    Console.printLine(\"b\")\n    2\n" +
      "fn add(x: u64, y: u64) -> u64 with Console + Overflow =\n    Console.printLine(\"call\")\n    x + y\n" +
      "fn main() -> () with Console + Overflow =\n    Console.printLine(add(a(), b()).show())\n"
    check("order", src, "a\nb\ncall\n3\n")

  test("a shared list passed to a reusing function is left intact (shared version, 3.4.M3)"):
    val src = header + "data L:\n    E\n    C(h: u64, t: L)\n\n" +
      "fn bump(xs: L) -> L with Overflow =\n    match xs:\n        L.C(h, t) => L.C(h + 1, t)\n        L.E => L.E\n\n" +
      "fn first(xs: L) -> u64 =\n    match xs:\n        L.C(h, _) => h\n        L.E => 0\n\n" +
      "fn main() -> () with Console + Overflow =\n    let a = L.C(1, L.C(2, L.E))\n    let b = bump(a)\n" +
      "    Console.printLine(first(a).show())\n    Console.printLine(first(b).show())\n"
    val counts = check("shared_bump", src, "1\n2\n")
    modes.foreach(m => assertEquals(sites(counts(m)).init, List(0L, 0L, 1L), m))

  test("past the clone budget the caller calls the shared version (Rule CM5.6)"):
    val src = header + "data L:\n    E\n    C(h: u64, t: L)\n\n" +
      "fn bump(xs: L) -> L with Overflow =\n    match xs:\n        L.C(h, t) => L.C(h + 1, t)\n        L.E => L.E\n\n" +
      "fn first(xs: L) -> u64 =\n    match xs:\n        L.C(h, _) => h\n        L.E => 0\n\n" +
      "fn three(a: L, b: L, c: L) -> u64 with Overflow = first(bump(a)) + first(bump(b)) + first(bump(c))\n\n" +
      "fn drive(a: L, b: L, c: L) -> u64 with Overflow =\n" +
      "    three(a, b, c) + three(a, b, L.E) + three(a, L.E, c) + three(L.E, b, c) + three(L.E, L.E, L.E)\n" +
      "        + first(a) + first(b) + first(c)\n\n" +
      "fn main() -> () with Console + Overflow =\n    Console.printLine(drive(L.C(1, L.E), L.C(2, L.E), L.C(3, L.E)).show())\n"
    check("cap_copy", src, "33\n")

  test("a shared value passed to a fip function is copied by its shared entry, and the copy freed (Rule CM5.5)"):
    val src = header + "data L:\n    E\n    C(h: u64, t: L)\n\n" +
      "fip fn bump(xs: L) -> L with Overflow =\n    match xs:\n        L.C(h, t) => L.C(h + 1, t)\n        L.E => L.E\n\n" +
      "fn first(xs: L) -> u64 =\n    match xs:\n        L.C(h, _) => h\n        L.E => 0\n\n" +
      "fn main() -> () with Console + Overflow =\n    let a = L.C(1, L.C(2, L.E))\n" +
      "    Console.printLine(first(bump(a)).show())\n    Console.printLine(first(a).show())\n"
    check("fip_copy", src, "2\n1\n")

  private val cells = header + "data L:\n    E\n    C(h: u64, t: L)\n\n" +
    "fn bump(xs: L) -> L with Overflow =\n    match xs:\n        L.C(h, t) => L.C(h + 1, t)\n        L.E => L.E\n\n" +
    "fn first(xs: L) -> u64 =\n    match xs:\n        L.C(h, _) => h\n        L.E => 0\n\n" +
    "fn rest(xs: L) -> L =\n    match xs:\n        L.C(_, t) => t\n        L.E => L.E\n\n"

  test("a value and a part of it passed to one call stay intact (3.4.M6, Rule Q9.4)"):
    val src = cells + "fn both(xs: L, ys: L) -> u64 with Overflow = first(bump(xs)) + first(ys)\n\n" +
      "fn main() -> () with Console + Overflow =\n    let a = L.C(1, L.C(5, L.E))\n    Console.printLine(both(a, rest(a)).show())\n"
    check("alias_part", src, "7\n")

  /** `q` dies inside a `match` and `r` inside an `if`, each dropped there: the cells built after
    * them must not reuse theirs. `swap` reuses its own argument's cell.
    */
  test("a cell that dies inside a branch is not reused after it; a generic swap reuses its argument"):
    val src = header + "data Pair of (A, B):\n    P(a: A, b: B)\n\n" +
      "fn swap(p: Pair of (A, B)) -> Pair of (B, A) =\n    match p:\n        Pair.P(x, y) => Pair.P(y, x)\n\n" +
      "fn main() -> () with Console =\n    let q = swap(Pair.P(\"a\".concat(\"b\"), 7))\n" +
      "    match q:\n        Pair.P(n, s) => Console.printLine(s.concat(n.show()))\n" +
      "    let r = Pair.P(\"c\".concat(\"d\"), 8)\n    if \"x\".concat(\"y\") == \"xy\":\n" +
      "        match r:\n            Pair.P(s, n) => Console.printLine(s)\n    else:\n        Console.printLine(\"no\")\n" +
      "    let t = Pair.P(\"e\".concat(\"f\"), 9)\n    match t:\n        Pair.P(s, n) => Console.printLine(s)\n"
    val counts = check("reuse_after_branch", src, "ab7\ncd\nef\n")
    modes.foreach(m =>
      assert(counts(m)("reuse_excl") + counts(m)("reuse_test_pass") >= 1, s"$m: swap reuses no cell: ${counts(m)}")
    )

  test("an exclusive value captured by a closure called twice is not overwritten (3.4.M6)"):
    val src = cells + "fn twice(f: () -> u64) -> u64 with Overflow = f() + f()\n\n" +
      "fn main() -> () with Console + Overflow =\n    let a = L.C(1, L.E)\n" +
      "    Console.printLine(twice(() -> first(bump(a))).show())\n"
    check("closure_twice", src, "4\n")

  /** A self call of a `-> !` function in tail position is a jump in the IR itself, so its depth
    * does not rest on clang's optimiser: binding the call's unit result must not stop it from
    * being a tail call.
    */
  test("a `-> !` self call in tail position is a jump"):
    val src = java.nio.file.Files.readString(Path.of("compiler", "src", "test", "fixed", "modes", "never_branch.fixed"))
    modes.foreach { mode =>
      val count = Native.definitions(ir("never_branch", src, mode)).get("@\"fx_u_count\"").collect { case ("i8", f) =>
        f
      }
        .getOrElse(fail(s"$mode: no fx_u_count in the IR"))
      assert(count.contains(".in, %entry ]") && !count.contains("call i8 @\"fx_u_count\""), s"$mode: $count")
    }

  test("the result of a `-> !` call passed on in dead code is the zero of the parameter's type"):
    val src = java.nio.file.Files.readString(Path.of("compiler", "src", "test", "fixed", "modes", "never_branch.fixed"))
    modes.foreach { mode =>
      val out = ir("never_branch", src, mode)
      assert(out.contains("@\"fx_u_quoted\"(ptr null)"), s"$mode: a user function's argument")
      assert(
        out.contains("@fx_print_line(ptr null)") && !out.contains("@fx_print_line(i8"),
        s"$mode: a runtime argument"
      )
    }

  /** No version of a loop calls itself: a self call in tail position is a jump back to the `loop`
    * block (`EmitLLVM`). A version may call another version of the same loop once (the first step
    * of an exclusive clone, say), so the calls between versions must not form a cycle: the native
    * stack depth is then bounded by the number of versions, whatever the length of the list.
    */
  test("unfold, map, fold, para and length of a list run as loops"):
    val src = java.nio.file.Files.readString(Path.of("compiler", "src", "test", "fixed", "modes", "long_lists.fixed"))
    (Mode.Default.copy(ownership = false) :: modes).foreach { mode =>
      val fns = Native.definitions(ir("long_lists", src, mode)).toList.map { case (n, (_, f)) => n -> f }
      val loops =
        fns.filter((n, _) =>
          List("unfoldLoop", "mapLoop", "reverseOnto", "length", "foldDown", "foldUp", "paraDown", "paraUp")
            .exists(n.contains)
        ).toMap
      val calls =
        loops.map((n, f) => n -> loops.keySet.filter(g => f.dropWhile(_ != '\n').contains(s" $g(")))
      assert(loops.values.exists(_.contains(".in, %entry ]")), s"$mode: no loop jumps back")
      val lengths = loops.filter((n, _) => n.contains("lengthLoop"))
      assert(lengths.nonEmpty && lengths.values.forall(_.contains(".in, %entry ]")), s"$mode: length")
      val folds = loops.filter((n, _) => n.contains("foldDown") || n.contains("foldUp"))
      assert(folds.sizeIs >= 4 && folds.values.forall(_.contains(".in, %entry ]")), s"$mode: fold ${folds.keys}")
      val paras = loops.filter((n, _) => n.contains("paraDown") || n.contains("paraUp"))
      assert(paras.sizeIs >= 6 && paras.values.forall(_.contains(".in, %entry ]")), s"$mode: para ${paras.keys}")
      loops.keys.foreach(n => assert(!calls(n)(n), s"$mode: $n calls itself"))
      def acyclic(n: String, path: Set[String]): Boolean = !path(n) && calls(n).forall(acyclic(_, path + n))
      loops.keys.foreach(n => assert(acyclic(n, Set.empty), s"$mode: a cycle of calls through $n: $calls"))
    }

  test("map over a fresh list reuses its cells; with --no-specialise only after an `rc == 1` test (Rule CM5.7)"):
    val src = header + "fn upto(n: u64) -> List of u64 =\n    List.unfold(0, (i) ->\n        if i >= n:\n" +
      "            List.Nil\n        else:\n            List.Cons(i, i + 1)\n    )\n\n" +
      "fn sum(xs: List of u64) -> u64 with Overflow = xs.fold(0, (a, x) -> a + x)\n\n" +
      "fn main() -> () with Console + Overflow =\n" +
      "    Console.printLine(sum(upto(4).map((x) -> x * 2)).show())\n"

    /** Fused ([[Fusion]]), `sum` is inlined and no list exists; these builds keep the lists. */
    assert(!ir("map_reuse", src, Mode.Default).contains("mapLoop"))
    val (kept, keptPlain) = (unfused, Mode.NoSpecialise.copy(fusion = false))
    val (default, plain) = (ir("map_reuse", src, kept), ir("map_reuse", src, keptPlain))
    assert(default.contains("@\"fx_u_List of u64.mapLoop[u64]#x[") && default.contains("call ptr @fx_reuse_excl("))
    assert(!plain.contains("#x[") && !plain.contains("call ptr @fx_reuse_excl("), plain)
    assert(plain.contains("call ptr @fx_reuse("), plain)

    /** Three loops of four cells each: `unfold`, `map` and the reversal of each. The default mode
      * reuses the cells of both reversals without a test, and those of `map` after a passing one
      * (see VersionSuite, records); the baseline tests every reuse.
      */
    val counts = check("map_reuse", src, "12\n", in = List(kept, keptPlain))
    assertEquals(sites(counts(kept)).init, List(8L, 4L, 0L))
    assertEquals(sites(counts(keptPlain)).init, List(0L, 12L, 0L))

    /** Ownership clones off (and fusion): the clone of the type axis stays, so no witness call; every reuse tests. */
    val typeOnly = kept.copy(ownership = false)
    val off = ir("map_reuse", src, typeOnly)
    assert(
      off.contains("@\"fx_u_List of u64.map[u64]\"") && !off.contains("#x[") && !off.contains("fx_reuse_excl("),
      off
    )
    val (code, out, err) = run("map_reuse_typeonly", src, "", typeOnly)
    assertEquals((code, out), (0, "12\n"), err)
    assertEquals(sites(Native.counters(err)), List(0L, 12L, 0L, 0L))

  /** Every cell is a heap cell, so the derived `clone` returns its receiver with its count raised
    * (`spec/stdlib.md` §4.11): a list of 1,000,000 cells is cloned in one step, directly and, with
    * `--no-specialise`, through a table, and nothing is allocated beyond the program that does not
    * clone. One native frame per cell would overflow the stack.
    */
  test("the derived clone of a list of 1,000,000 cells shares it: no allocation, no frame per cell"):
    def src(clone: String) = header + "fn upto(n: u64) -> List of u64 =\n    List.unfold(0, (i) ->\n" +
      "        if i >= n:\n            List.Nil\n        else:\n            List.Cons(i, i + 1)\n    )\n\n" +
      s"fn again(x: T is Clone) -> T = x$clone\n\nfn main() -> () with Console =\n    let xs = upto(1000000)\n" +
      s"    let ys = xs$clone\n    let zs = again(xs)\n" +
      "    Console.printLine(ys.length().show().concat(\" \").concat(zs.length().show()).concat(\" \").concat(xs.length().show()))\n"
    val out = "1000000 1000000 1000000\n"
    val (cloned, shared) = (check("clone_long", src(".clone()"), out), check("clone_none", src(""), out))
    modes.foreach(m => assertEquals(cloned(m).get("allocs"), shared(m).get("allocs"), m))

  test("one baseline version of a generic function runs at String and at i8, freeing every String (Rule CM3.1)"):
    val src = BaselineSuite.generic
    val counts = check("generic", src, "cd\n-100\nxy-7\n")
    assertEquals(counts(Mode.Default).getOrElse("wops", 0L), 0L)
    assert(counts(Mode.NoSpecialise)("wops") > 0, counts)
    val plain = ir("generic", src, Mode.NoSpecialise)
    assert(plain.contains("call i64 @\"fx_u_last\"(ptr @fx_w_ref,"), plain)
    assert(plain.contains("call i64 @\"fx_u_last\"(ptr @fx_w_imm,"), plain)

  test("with room for one clone, one program runs the clone of a function and its baseline version (Rule CM5.6)"):
    val src = header + "fn pick(xs: List of A, d: A) -> A = xs.fold(d, (acc, x) -> x)\n\n" +
      "fn main() -> () with Console =\n    Console.printLine(pick([\"a\".concat(\"b\")], \"c\"))\n" +
      "    Console.printLine([1, 2].fold(0, (s, i) -> pick([i], s)).show())\n"
    val unit = Compiler.compile(CompilationUnit(SourceFile.fromString("one_clone.fixed", src)))
    val fns = Backend.analyse(unit).fold(ds => fail(s"$ds"), _.fns)
    val one = Mode(fns.find(_.name == "pick").fold(0)(f => Core.lets(f.body).size))
    val (code, out, err) = run("one_clone", src, "", one)
    assertEquals((code, out), (0, "ab\n2\n"), err)
    val counts = Native.counters(err)
    assertEquals(counts.get("allocs"), counts.get("frees"), err)
    assert(counts("wops") > 0, "the String call runs the baseline version")

  test("one baseline version of a Numeric function runs at u8 and at i64; comparisons follow the sign (4.1.M7b)"):
    val src = header + "fn grow(x: N is Numeric) -> N with Overflow = x * 2 + 100\n\n" +
      "fn compare(a: N is Numeric, b: N) -> String =\n" +
      "    let lt = if a < b: \"<\" else: \"\"\n    let le = if a <= b: \"<=\" else: \"\"\n" +
      "    let gt = if a > b: \">\" else: \"\"\n    let ge = if a >= b: \">=\" else: \"\"\n" +
      "    let eq = if a == b: \"==\" else: \"\"\n    let ne = if a != b: \"!=\" else: \"\"\n" +
      "    lt.concat(le).concat(gt).concat(ge).concat(eq).concat(ne)\n\n" +
      "fn arith(a: N is Numeric, b: N) -> N with Arithmetic = -(a / b) + a % b - 1\n\n" +
      "fn shown(x: N is Numeric + Show) -> String with Overflow = (x + 1).show()\n\n" +
      "fn byte(x: u8) -> u8 = x\n\nfn sbyte(x: i8) -> i8 = x\n\n" +
      "fn main() -> () with Console + Arithmetic =\n" +
      "    Console.printLine(grow(byte(70)).show())\n    Console.printLine(grow(100).show())\n" +
      "    Console.printLine(compare(byte(255), byte(1)))\n    Console.printLine(compare(sbyte(-1), sbyte(1)))\n" +
      "    Console.printLine(compare(7, 7))\n" +
      "    Console.printLine(arith(17, 5).show())\n    Console.printLine(arith(byte(3), byte(5)).show())\n" +
      "    Console.printLine(shown(byte(254)))\n    Console.printLine(shown(2.5))\n"
    val _ = check("numeric", src, "240\n300\n>>=!=\n<<=!=\n<=>===\n-2\n2\n255\n3.5\n")
    val plain = ir("numeric", src, Mode.NoSpecialise)
    List("grow", "compare", "arith", "shown").foreach { f =>
      val versions = Native.definitions(plain).keys.filter(n => n == s"@\"fx_u_$f\"" || n.startsWith(s"@\"fx_u_$f["))
      assertEquals(versions.size, 1, s"$f:\n$plain")
    }
    assert(plain.contains("call i64 @\"fx_u_grow\"(ptr @fx_w_imm, ptr @\"fx_t_u8:Numeric\","), plain)
    assert(plain.contains("call i64 @\"fx_u_grow\"(ptr @fx_w_imm, ptr @\"fx_t_i64:Numeric\","), plain)
    assert(plain.contains("@\"fx_t_u8:Show\""), plain)

  test("one baseline version over an anonymous Folding bound runs at List of String, of u8 and of i64 (4.1.M7c)"):
    val src = BaselineSuite.anonymous
    val _ = check("anonymous", src, "2\n3\n250\n300\nxy, z\n")
    val plain = ir("anonymous", src, Mode.NoSpecialise)
    assert(plain.contains("@\"fx_t_List of u8:Folding\""), plain)
    assert(plain.contains("@\"fx_t_List of String:Folding\""), plain)

  /** Without the element type, `shows` would show each element as `()` and drop none. */
  test("a parameter with an anonymous bound passed on to another function: the element type reaches it"):
    val src = header +
      "fn shows(xs: is Folding of (A is Show)) -> String = xs.fold(\"\", (a, x) -> a.concat(x.show()))\n\n" +
      "fn byte(x: u8) -> u8 = x\n\nfn g8(xs: is Folding of u8) -> String = shows(xs)\n\n" +
      "fn gs(xs: is Folding of String) -> String = shows(xs)\n\n" +
      "fn main() -> () with Console =\n    Console.printLine(g8([byte(200), byte(7)]))\n" +
      "    Console.printLine(gs([\"a\".concat(\"b\"), \"c\"]))\n"
    check("anonymous_passed_on", src, "2007\nabc\n")

  /** `Stack` and `List` order their variants differently: read with the other type's tags, a cell
    * of one looks empty to the fold of the other.
    */
  private val stacks = header + "data Stack of A:\n    Bottom\n    Push(top: A, rest: Stack of A)\n\n" +
    "fn byte(x: u8) -> u8 = x\n\nfn id(x: A) -> A = x\n\n" +
    "fn fwd(a: is Folding of (A is Show), b: is Folding of (A is Show)) -> String = two(b, a)\n\n"
  private val stack12 = "Stack.Push(byte(1), Stack.Push(byte(2), Stack.Bottom))"

  test("two parameters with one anonymous bound at two data types keep their own types in the instance"):
    val src = stacks + "fn two(a: is Folding of (A is Show), b: is Folding of (A is Show)) -> String =\n" +
      "    a.fold(\"\", (s, x) -> s.concat(x.show())).concat(\"|\").concat(b.fold(\"\", (s, x) -> s.concat(x.show())))\n\n" +
      s"fn main() -> () with Console =\n    Console.printLine(fwd($stack12, [byte(3), byte(4)]))\n" +
      "    Console.printLine(two([byte(5)], Stack.Push(byte(6), Stack.Bottom)))\n"
    check("anonymous_two", src, "34|12\n5|6\n")

  /** The typer gives each anonymous bound its own type variable (`spec/type_system.md` §5.1), so an
    * expression typed by one of two such parameters (`id(a)`) keeps that parameter's type.
    */
  test("an expression typed by one of two parameters with one anonymous bound keeps that parameter's type"):
    val src = stacks + "fn two(a: is Folding of (A is Show), b: is Folding of (A is Show)) -> String =\n" +
      "    id(a).fold(\"\", (s, x) -> s.concat(x.show())).concat(\"|\").concat(id(b).fold(\"\", (s, x) -> s.concat(x.show())))\n\n" +
      s"fn main() -> () with Console =\n    Console.printLine(two($stack12, [byte(3), byte(4)]))\n"
    check("anonymous_id", src, "12|34\n")

  test("a recursive generic function passes its own witness and table to itself (4.1.M7d)"):
    val src = header +
      "fn rep(x: A, n: u64) -> A with Diverge =\n    if n == 0:\n        x\n    else:\n        rep(x, n - 1)\n\n" +
      "fn spin(d: is Door of Locked, n: u64) -> is Door of Locked with Diverge =\n    if n == 0:\n        Door.new(d.name)\n" +
      "    else:\n        spin(d, n - 1)\n\ncap Locked\n\ncap Door of (State):\n    Self.fn new(name: String) -> Self\n" +
      "    fn name -> String\n\nfn main() -> () with Console + Diverge =\n" +
      "    Console.printLine(rep(\"a\".concat(\"b\"), 3))\n    Console.printLine(rep(7, 2).show())\n" +
      "    Console.printLine(spin(Door.new(\"front\".concat(\"!\")), 2).name)\n"
    val _ = check("recursive", src, "ab\n7\nfront!\n")

  test("a function bounded by Ord runs at String and at i64 through its baseline version"):
    val _ = check("same_at_two", BaselineSuite.sameAtTwo, "true\nfalse\nfalse\n")

  test("a closure in a baseline version captures the witness of a slot it binds"):
    val src = header + "data Pair of (A, B):\n    P(a: A, b: B)\n\n" +
      "fn later(p: Pair of (A, B)) -> () -> u64 =\n    () -> match p:\n        Pair.P(x, y) => 7\n\n" +
      "fn ident(x: A) -> A = x\n\n" +
      "fn shown(x: A is Show) -> String =\n    let y = ident(x)\n    y.show()\n\n" +
      "fn main() -> () with Console =\n" +
      "    Console.printLine(later(Pair.P(\"a\".concat(\"b\"), 3))().show())\n" +
      "    Console.printLine(shown(\"c\".concat(\"d\")))\n"
    val _ = check("captured_witness", src, "7\ncd\n")

  test("an `is Ordering` result is the prelude's Order, folded by variant"):
    val src = header + "fn lo() -> is Ordering = Ordering.lt\n\nfn same() -> is Ordering = Ordering.eq\n\n" +
      "fn hi() -> is Ordering = Ordering.gt\n\nfn main() -> () with Console =\n" +
      "    Console.printLine(lo().fold(() -> \"lt\", () -> \"eq\", () -> \"gt\"))\n" +
      "    Console.printLine(same().fold(() -> \"lt\", () -> \"eq\", () -> \"gt\"))\n" +
      "    Console.printLine(hi().fold(() -> \"lt\", () -> \"eq\", () -> \"gt\"))\n"
    val _ = check("order", src, "lt\neq\ngt\n")

  test("two parameters with one anonymous bound run at u8 with String and at u8 with u8"):
    val _ = check("unshared", BaselineSuite.unshared, "7xy\n12\n")

  test("a failed baseline attempt keeps no callee: the instance that replaces it runs"):
    val _ = check("failed_attempt", BaselineSuite.failedAttempt, "1.5\n")

  /** `P of u8` has a scalar in slot 0 and a reference in slot 1; `P of String` has references in
    * both, and its cell reuses the `P of u8` one. A wrong reference map leaks or frees a scalar.
    * `N` puts every narrow scalar kind in a slot.
    */
  private val slotted = header + "data P of A:\n    P(a: A, s: String)\n\n" +
    "data N:\n    N(a: i8, f: f32, b: bool, c: char, u: u16, s: String, d: i32)\n\n" +
    "fn small(p: P of u8) -> String =\n    match p:\n        P.P(a, s) => a.show().concat(s)\n\n" +
    "fn text(p: P of String) -> String =\n    match p:\n        P.P(a, s) => a.concat(s)\n\n" +
    "fn narrow(n: N) -> String =\n    match n:\n        N.N(a, f, b, c, u, s, d) =>\n" +
    "            a.show().concat(\" \").concat(f.show()).concat(\" \").concat(b.show()).concat(\" \")\n" +
    "                .concat(c.show()).concat(\" \").concat(u.show()).concat(s).concat(d.show())\n\n" +
    "fn main() -> () with Console =\n" +
    "    Console.printLine(small(P.P(255, \"!\".concat(\"?\"))))\n" +
    "    Console.printLine(text(P.P(\"x\".concat(\"y\"), \"s\".concat(\"t\"))))\n" +
    "    Console.printLine(narrow(N.N(-3, 1.5, true, 'z', 65535, \" \".concat(\"s\"), -70000)))\n"

  test("one reference map per instance: P of u8 and P of String, narrow scalars beside references (4.1.M2)"):
    check("slots", slotted, "255!?\nxyst\n-3 1.5 true z 65535 s-70000\n")

  /** A round trip through a slot cannot see how the slot was widened, so these check the IR. */
  test("fields in declaration order; every payload store writes a canonical slot (Rules CM3.3, CM3.4)"):
    assertEquals(Layout.slots(List(CType.Int(8, true), CType.Boxed)), List(0, 1))
    val ir = this.ir("slots", slotted, Mode.Default)
    val stored = "store (\\S+) [^,]+, ptr %st\\.".r.findAllMatchIn(ir).map(_.group(1)).toSet
    assertEquals(stored, Set("i64", "ptr"), ir)
    assert("%wd\\.\\d+ = sext i8 ".r.findFirstIn(ir).isDefined, s"the i8 field is not sign-extended:\n$ir")
    assert("= trunc i64 %\\S+\\.s to i8".r.findFirstIn(ir).isDefined, s"the i8 field is not narrowed:\n$ir")

  /** Closures of every narrow scalar kind, built in `make`, stored in a cell and called from
    * `callAll`, which did not create them; `twice` captures one closure in another. In `scaled` a
    * closure returning an `f32` aborts, so its code widens the zero the abort path returns.
    */
  private val closures = header +
    "data Fns:\n    Fns(neg: i8 -> i8, big: u8 -> u8, half: f32 -> f32, flip: bool -> bool, " +
    "same: char -> char, unit: () -> (), wide: f64 -> f64, mix: (i8, u8, f32, bool, char, ()) -> String)\n\n" +
    "fn make(k: i8) -> Fns with Overflow =\n    let c = 'q'\n" +
    "    Fns.Fns((x) -> x - k, (x) -> x + 100, (x) -> x * 0.5, (b) -> !b, (x) -> c, () -> (), (x) -> x * 2.0,\n" +
    "        (a, b, f, t, ch, u) -> a.show().concat(\" \").concat(b.show()).concat(\" \").concat(f.show())\n" +
    "            .concat(\" \").concat(t.show()).concat(\" \").concat(ch.show()))\n\n" +
    "fn callAll(fs: Fns) -> String =\n    match fs:\n        Fns.Fns(neg, big, half, flip, same, unit, wide, mix) =>\n" +
    "            let twice = (x: i8) -> neg(neg(x))\n            unit()\n" +
    "            mix(twice(-100), big(100), half(-3.0), flip(false), same('a'), ()).concat(\" \").concat(wide(1.25).show())\n\n" +
    "fn check(n: u64) -> f32 with Fail of String =\n    if n > 2:\n        Fail.fail(\"big\")\n    else:\n        1.5\n\n" +
    "fn scaled(xs: List of u64) -> String =\n    handle xs.fold(0.25, (acc, x) -> acc + check(x)):\n" +
    "        Fail.fail(e) => e\n        return(v) => v.show()\n\n" +
    "fn main() -> () with Console + Overflow =\n    Console.printLine(callAll(make(5)))\n" +
    "    Console.printLine(scaled([1, 2]))\n    Console.printLine(scaled([1, 5]))\n"

  test("closures take and return narrow scalars in slots, across functions and through an abort (4.1.M3)"):
    check("closure_slots", closures, "-110 200 -1.5 true q 2.5\n3.25\nbig\n")

  /** Widening and narrowing cancel out in a round trip, so the convention itself is checked here.
    * A closure call names the instructions that widen its argument `i` as `%wd.<call>.<i>`.
    */
  test("a closure's code takes and returns 64-bit slots; the caller widens, the callee narrows (Rule CM3.3(3))"):
    val ir = lowered("closure_slots", closures).fold(ds => fail(s"$ds"), identity)
    val types = (args: String) => args.split(", ").map(_.takeWhile(_ != ' ')).toSet
    val calls =
      "call (\\S+) %code\\.\\d+\\(([^)]*)\\)".r.findAllMatchIn(ir).map(m => (m.group(1), m.group(2), m.matched))
    val defs = Native.definitions(ir).collect {
      case (n, (ret, f)) if n.startsWith("@\"fx_u_lambda") => (ret, f.drop(1).takeWhile(_ != ')'), n)
    }
    assert(calls.nonEmpty && defs.nonEmpty, ir)
    (calls.toList ++ defs).foreach((ret, args, what) =>
      assert((types(args) + ret).subsetOf(Set("i64", "ptr")), s"not a slot convention: $what")
    )
    val (caller, callee) = ("%(\\S+)\\.s = call i64 %code\\.\\d+\\([^)]*\\)\n", "i64 %(\\S+)\\.s\\) \\{\nentry:\n")
    List(
      "%wd\\.\\d+\\.\\d+ = sext i8 " -> "no i8 argument is sign-extended",
      "%wd\\.\\d+\\.\\d+ = zext i8 " -> "no u8 argument is zero-extended",
      "%wd\\.\\d+\\.\\d+ = zext i32 (?!%wb)" -> "no char argument is zero-extended",
      "%wd\\.\\d+\\.\\d+ = zext i1 " -> "no bool argument is widened to 0 or 1",
      "%wb\\.(\\d+\\.\\d+) = bitcast float \\S+ to i32\n  %wd\\.\\1 = zext i32 " ->
        "no f32 argument crosses as its bits",
      "%wd\\.\\d+\\.\\d+ = bitcast double " -> "no f64 argument crosses as its bits",
      "%wd\\.ret = sext i8 " -> "no i8 result is sign-extended",
      caller + "  %\\1 = trunc i64 %\\1\\.s to i8\n" -> "no caller narrows an i8 result",
      callee + "  %\\1 = trunc i64 %\\1\\.s to i8\n" -> "no closure narrows an i8 parameter",
      caller + "  %\\1\\.b = trunc i64 %\\1\\.s to i32\n  %\\1 = bitcast i32 " ->
        "no caller narrows an f32 from its bits",
      callee + "  %\\1\\.b = trunc i64 %\\1\\.s to i32\n  %\\1 = bitcast i32 " ->
        "no closure narrows an f32 from its bits"
    ).foreach((re, what) => assert(re.r.findFirstIn(ir).isDefined, s"$what:\n$ir"))

  /** A data type `W` of `refs` String fields and then a `u64`, built and dropped. */
  private def wide(refs: Int) =
    val fields = (0 until refs).map(i => s"f$i: String") :+ "n: u64"
    val args = (0 until refs).map(i => s"\"a\".concat(\"$i\")") :+ "7"
    val pats = "a" +: List.fill(refs - 2)("_") :+ "z" :+ "n"
    header + s"data W:\n    W(${fields.mkString(", ")})\n\n" +
      s"fn ends(w: W) -> String =\n    match w:\n        W.W(${pats.mkString(", ")}) => a.concat(z).concat(n.show())\n\n" +
      s"fn main() -> () with Console =\n    Console.printLine(ends(W.W(${args.mkString(", ")})))\n"

  /** A closure capturing `refs` Strings, after its two code slots. */
  private def captures(refs: Int) =
    val lets = (0 until refs).map(i => s"    let s$i = \"a\".concat(\"$i\")\n").mkString
    header + "fn call(f: () -> String) -> String = f()\n\n" + "fn main() -> () with Console =\n" + lets +
      s"    Console.printLine(call(() -> ${(0 until refs).map(i => s"s$i").mkString(".concat(")}${")" * (refs - 1)}))\n"

  private val bits = Layout.refMapBits

  test("a cell or closure with references in every slot of its reference map is freed whole (4.1.M2)"):
    check("wide", wide(bits), s"a0a${bits - 1}7\n")
    check(
      "captures",
      captures(bits - Layout.closureCode),
      (0 until bits - Layout.closureCode).map(i => s"a$i").mkString + "\n"
    )

  /** A program's own `cap Show` on `u64` runs its own body, directly and through a table. */
  test("a program's own Show on u64 is never the prelude's: a direct and a table call print `mine`, not `5`"):
    val own = header +
      "cap Show:\n    fn show -> String\nu64 satisfies Show:\n    fn show = \"mine\"\nfn five() -> u64 = 5\n"
    List(
      "direct" -> "fn main() -> () with Console = Console.printLine(five().show())\n",
      "table" ->
        "fn d(x: T is Show) -> String = x.show()\nfn main() -> () with Console = Console.printLine(d(five()))\n"
    ).foreach((name, main) => check(s"own_show_$name", own + main, "mine\n"))

  test("a problem in the prelude's code is reported at its line in the prelude's file"):
    /** An `Optional` without a `Folding.fold` body: the prelude's `join` cannot fold it. The comment
      * makes the program longer than the prelude's offset of that line, where formatting the span
      * in the program's file would show a wrong position rather than fail.
      */
    val opt =
      "data Opt of A:\n    Some(v: A)\n    None\nOpt satisfies Optional:\n    Some as some\n    None as none\n" +
        "    fn foldRight(init: R, f: (Part, R) -> R) = init\n    fn find(pred: Part -> bool) = self\n"
    val src = header + opt + "fn main() -> () with Console = Console.printLine(join(Opt.Some(\"q\"), \"-\"))\n" +
      "// " + "x" * 20000 + "\n"
    val ds = lowered("prelude_problem", src).fold(identity, _ => fail("lowered"))
    val prelude = scala.io.Source.fromResource("stdlib/prelude.fixed").getLines().toList
    val line = prelude.indexWhere(_.startsWith("    parts.fold(")) + 1
    assert(line > 0, "the prelude's join folds its parts")
    val shown = ds.map(fixed.util.Reporter(SourceFile.fromString("prelude_problem.fixed", src)).format)
    assert(shown.exists(_.startsWith(s"stdlib/prelude.fixed:$line:5: error[B005]: member Folding.fold")), shown)

  test("a float literal pattern is B005 at the literal: its equality is bitwise, which the backend does not build"):
    val src = "fn f(x: f64) -> u64 = match x:\n    0.5 => 1\n    _ => 2\nfn main() -> u64 = f(0.5)\n"
    val ds = lowered("float_literal", src).fold(identity, _ => fail("lowered"))
    assertEquals(ds.map(d => (d.code, d.span.start)), List((DiagCode.B005, src.indexOf("0.5 =>"))))

  test("a literal in a `let` pattern is B005, not a binding that ignores it"):
    val src = "fn f(p: (u64, u64)) -> u64 =\n    let (0, b) = p\n    b\nfn main() -> u64 = f((7, 3))\n"
    val ds = lowered("let_literal", src).fold(identity, _ => fail("lowered"))
    assertEquals(ds.map(_.code), List(DiagCode.B005))

  test("a reference beyond the reference map is B005, not a leak (4.1.M2)"):
    List(wide(bits + 1) -> "wide_over", captures(bits - Layout.closureCode + 1) -> "captures_over").foreach {
      (src, name) =>
        val ds = lowered(name, src).fold(identity, _ => fail(s"$name lowered"))
        assert(ds.exists(d => d.code == DiagCode.B005 && d.message.contains(s"payload slot $bits")), ds)
    }

  test("a float literal in an integer instance of a generic function is B005 at the literal, not invalid IR"):
    val src = "fn h(x: N is Numeric) -> N with Overflow = x + 2.5\nfn main() -> u64 with Overflow = h(1)\n"
    modes.foreach { mode =>
      val ds = lowered("float_instance", src, mode).fold(identity, _ => fail("lowered"))
      assertEquals(ds.map(d => (d.code, d.span.start)), List((DiagCode.B005, src.indexOf("2.5"))), mode)
    }

  test("a program's own effect Console is not the runtime's: it lowers to the program's handler"):
    val own = "effect Console:\n    fn printLine(line: String) -> !\n\n" +
      "fn greet() -> u64 with Console = Console.printLine(\"hi\")\n\n" +
      "fn main() -> u64 =\n    handle greet():\n        Console.printLine(_line) => 7\n        return(x) => x\n"
    val io = "use std.io.Console\n\nfn main() -> () with Console = Console.printLine(\"hi\")\n"
    modes.foreach { mode =>
      val code = ir("own_console", own, mode)
      assert(!code.contains("fx_print_line") && code.contains("call void @fx_abort("), mode)
      assert(ir("io_console", io, mode).contains("@fx_print_line"), mode)
    }

  test("nested fns lower as the symbols the typer declared, also where one shadows another (a guard)"):
    val src = "use std.io.Console\n\nfn outer() -> u64 with Overflow =\n    fn twice(x: u64) -> u64 with Overflow =\n" +
      "        fn twice(y: u64) -> u64 with Overflow = y * 3\n        twice(x) + 1\n    twice(10)\n\n" +
      "fn other() -> u64 with Overflow =\n    fn twice(x: u64) -> u64 with Overflow = x * 2\n    twice(21)\n\n" +
      "fn main() -> () with Console + Overflow = Console.printLine(outer().show().concat(other().show()))\n"
    val _ = check("nested_fns", src, "3142\n")

  /** `line:column` of the first `op` in `src`. */
  private def at(src: String, op: String): String =
    val before = src.take(src.indexOf(op))
    s"${before.count(_ == '\n') + 1}:${before.length - before.lastIndexOf('\n')}"

  /** `src` aborts in every mode and in the plain build: status 101, `printed` on standard output and
    * the panic of `spec/effects.md` Rule E3.6.j for `what` at `op`.
    */
  private def aborts(name: String, src: String, printed: String, what: String, op: String): Unit =
    modes.foreach { mode =>
      List(false, true).foreach { plain =>
        val (code, out, err) = run(name, src, "", mode, plain)
        assertEquals((code, out), (101, printed), s"$mode $plain: $err")
        assert(err.contains(s"fixed: panic: $what at $name.fixed:${at(src, op)}\n"), s"$mode $plain: $err")
      }
    }

  test("Rule E3.6.j: an unhandled arithmetic effect ends the program with the operation's position, status 101"):
    val ov = "arithmetic overflow"
    val call = (fn: String, sig: String, body: String, args: String) =>
      header + s"fn $fn$sig = $body\n\nfn main() -> () with Console + ${sig.split(" with ").last} =\n" +
        s"    Console.printLine($fn($args).show())\n"
    aborts("u8_edge", call("add", "(a: u8, b: u8) -> u8 with Overflow", "a + b", "200, 56"), "", ov, "a + b")
    aborts("i8_edge", call("dec", "(a: i8) -> i8 with Overflow", "a - 1", "-128"), "", ov, "a - 1")
    aborts("u32_neg", call("neg", "(a: u32) -> u32 with Overflow", "-a", "1"), "", ov, "-a")
    val min = "-9223372036854775808, -1"
    aborts("min_div", call("q", "(a: i64, b: i64) -> i64 with Arithmetic", "a / b", min), "", ov, "a / b")
    aborts("min_rem", call("r", "(a: i64, b: i64) -> i64 with Arithmetic", "a % b", min), "", ov, "a % b")
    aborts(
      "rem_zero",
      call("r", "(a: u64, b: u64) -> u64 with DivideByZero", "a % b", "7, 0"),
      "",
      "integer division by zero",
      "a % b"
    )
    val folded = header + "fn sum(xs: List of u8) -> u8 with Overflow = xs.fold(0, (a, x) -> a + x)\n\n" +
      "fn main() -> () with Console + Overflow =\n    Console.printLine(sum([100, 100]).show())\n" +
      "    Console.printLine(sum([200, 100]).show())\n"
    aborts("in_fold", folded, "200\n", ov, "a + x")

  test("in generic code the position is the generic operation's, through its table or in a clone"):
    val src = header + "fn twice(x: N is Numeric) -> N with Overflow = x + x\n\n" +
      "fn byte(x: u8) -> u8 = x\n\nfn main() -> () with Console + Overflow =\n" +
      "    Console.printLine(twice(byte(100)).show())\n    Console.printLine(twice(byte(200)).show())\n"
    aborts("generic_add", src, "200\n", "arithmetic overflow", "x + x")
    val lit = header + "fn more(x: N is Numeric) -> N with Overflow = x + 300\n\n" +
      "fn byte(x: u8) -> u8 = x\n\nfn main() -> () with Console + Overflow =\n" +
      "    Console.printLine(more(1).show())\n    Console.printLine(more(byte(1)).show())\n"
    aborts("generic_literal", lit, "301\n", "arithmetic overflow", "300")
    val conv = header + "fn conv(n: i64, x: N is Numeric) -> N with Overflow = N.fromI64(n)\n\n" +
      "fn byte(x: u8) -> u8 = x\n\nfn word(x: u64) -> u64 = x\n\nfn main() -> () with Console + Overflow =\n" +
      "    Console.printLine(conv(255, byte(1)).show())\n    Console.printLine(conv(300, byte(1)).show())\n"
    aborts("narrowing", conv, "255\n", "arithmetic overflow", "N.fromI64(n)")
    val unsigned = conv.replace("conv(300, byte(1))", "conv(-1, word(1))")
    aborts("to_unsigned", unsigned, "255\n", "arithmetic overflow", "N.fromI64(n)")
    val handled = header + "fn twice(x: N is Numeric) -> N with Overflow = x + x\n\n" +
      "fn halves(x: N is Numeric, y: N) -> N with Arithmetic = x / y + x % y\n\n" +
      "fn safeTwice(x: u8) -> u8 =\n    handle twice(x):\n        Overflow.overflow() => 0\n\n" +
      "fn byte(x: u8) -> u8 = x\n\nfn main() -> () with Console + Arithmetic =\n" +
      "    Console.printLine(halves(byte(255), byte(16)).show())\n" +
      "    Console.printLine(safeTwice(byte(100)).show())\n    Console.printLine(safeTwice(byte(200)).show())\n"
    val _ = check("generic_handled", handled, "30\n200\n0\n")

  test("a fused loop's fold function aborts with its position; the loop is fused"):
    val src = header + "fn upto(n: u64) -> List of u64 =\n    List.unfold(0, (i) ->\n        if i >= n:\n" +
      "            List.Nil\n        else:\n            List.Cons(i, i + 1)\n    )\n\n" +
      "fn main() -> () with Console + Overflow =\n" +
      "    Console.printLine(upto(4).fold(1, (a, x) -> a * 4294967296 + x).show())\n"
    aborts("fused_fold", src, "", "arithmetic overflow", "a * 4294967296")
    modes.foreach(m => assert(ir("fused_fold", src, m).contains("@\"fx_u_fused."), m))

  test("a handler turns an arithmetic effect into a value, also inside a fold; no check where proved"):
    val src = header +
      """|fn safe(a: i64, b: i64) -> i64 =
         |    handle a / b:
         |        Overflow.overflow() => -1
         |        DivideByZero.divideByZero() => 0
         |
         |fn total(xs: List of u8) -> u8 =
         |    handle xs.fold(0, (acc, x) -> acc + x):
         |        Overflow.overflow() => 255
         |
         |fn main() -> () with Console =
         |    Console.printLine(safe(7, 2).show())
         |    Console.printLine(safe(1, 0).show())
         |    Console.printLine(safe(-9223372036854775808, -1).show())
         |    Console.printLine(total([1, 2]).show())
         |    Console.printLine(total([200, 100]).show())
         |""".stripMargin
    val _ = check("arith_handled", src, "3\n0\n-1\n3\n255\n")
    val escaped = src.replace("fn main() -> () with Console =", "fn main() -> () with Console + Overflow =") +
      "    Console.printLine((total([1]) + 255).show())\n"
    aborts("arith_escaped", escaped, "3\n0\n-1\n3\n255\n", "arithmetic overflow", "total([1]) + 255")
    val proved = header + "fn dec(n: u64) -> u64 = if n == 0: 0 else: n - 1\n\n" +
      "fn main() -> () with Console = Console.printLine(dec(5).show())\n"
    modes.foreach(m => assert(!ir("arith_proved", proved, m).contains("with.overflow"), m))

  test("Rule 7.4.b.1, condition 4: a step proved in range is fused, one that may overflow is not"):
    val src = header + "fn upto(n: u64) -> List of u64 =\n    List.unfold(0, (i) ->\n        if i >= n:\n" +
      "            List.Nil\n        else:\n            List.Cons(i, i + 1)\n    )\n\n" +
      "fn doubling(n: u64) -> List of u64 with Overflow =\n    List.unfold(1, (i) ->\n        if i >= n:\n" +
      "            List.Nil\n        else:\n            List.Cons(i, i * 2)\n    )\n\n" +
      "fn proved(n: u64) -> u64 with Overflow = upto(n).fold(0, (a, x) -> a + x)\n\n" +
      "fn unproved(n: u64) -> u64 with Overflow = doubling(n).fold(0, (a, x) -> a + x)\n\n" +
      "fn main() -> () with Console + Overflow =\n    Console.printLine(proved(10).show())\n" +
      "    Console.printLine(unproved(100).show())\n"
    val _ = check("fusion_proof", src, "45\n127\n")
    modes.foreach { m =>
      val fns = ir("fusion_proof", src, m).split("\ndefine ").map(f => f.takeWhile(_ != '(') -> f).toMap
      val fusing = (f: String) => fns.find(_._1.endsWith(s"@\"fx_u_$f\"")).exists(_._2.contains("@\"fx_u_fused."))
      assert(fusing("proved") && !fusing("unproved"), m)
    }

  test("wrapping and saturating members at every integer width's edges, through a table (Rule E3.6.i); handlers"):
    val members = List("Add" -> "hi one", "Sub" -> "lo one", "Mul" -> "hi two")
      .flatMap((m, a) => List(s"wrapping$m" -> a, s"saturating$m" -> a)) ++
      List(
        "saturatingMul" -> "lo minus",
        "wrappingNegate" -> "lo",
        "wrappingNegate" -> "hi",
        "saturatingNegate" -> "lo"
      ) ++
      List("wrappingDiv", "saturatingDiv", "wrappingRem").map(_ -> "lo minus")
    val calls = members.map((m, a) =>
      a.split(" ") match
        case Array(r, o) => s"$r.$m($o)"
        case _           => s"$a.$m"
    )
    val widths =
      for s <- List(true, false); b <- List(8, 16, 32, 64) yield
        val lo = if s then -(BigInt(1) << (b - 1)) else BigInt(0)
        (s"${if s then "i" else "u"}$b", lo, if s then -lo - 1 else (BigInt(1) << b) - 1, BigInt(if s then -1 else 1))
    val src = header +
      "fn edges(lo: N is Numeric + Show, hi: N, one: N, two: N, minus: N) -> String with DivideByZero =\n" +
      calls.map(c => s"$c.show()").mkString("    ", ".concat(\" \").concat(", ")" * (calls.size - 1) + "\n\n") +
      widths.map((t, _, _, _) => s"fn as_$t(x: $t) -> $t = x\n\n").mkString +
      "data Res of (E, A):\n    Ok(value: A)\n    Err(error: E)\n\nRes satisfies Result:\n    Ok as ok\n    Err as err\n\n" +
      "fn add8(a: u8, b: u8) -> u8 with Overflow = a + b\n\nfn quot(a: i64, b: i64) -> i64 with Console + DivideByZero =\n" +
      "    let r = a.saturatingDiv(b).wrappingRem(b)\n    Console.printLine(\"after\")\n    r\n\n" +
      "fn main() -> () with Console + DivideByZero =\n" +
      widths.map((t, lo, hi, m) => s"    Console.printLine(edges(as_$t($lo), $hi, 1, 2, $m))\n").mkString +
      "    Console.printLine(arithmeticOrNone(() -> add8(200, 56)).fold((v) -> v.show(), () -> \"none\"))\n" +
      "    Console.printLine(arithmeticOrError(() -> quot(7, 0)).fold((v) -> v.show(), (e) -> e.show()))\n" +
      "    Console.printLine(arithmeticOrError(() -> quot(7, 2)).fold((v) -> v.show(), (e) -> e.show()))\n" +
      "    Console.printLine(2.5.wrappingMul(4.0).saturatingAdd(0.5).show())\n"
    val expected = widths.map { (_, lo, hi, m) =>
      val value = Map("lo" -> lo, "hi" -> hi, "one" -> BigInt(1), "two" -> BigInt(2), "minus" -> m)
      members.map { (name, a) =>
        val vs = a.split(" ").toList.map(value)
        val exact = name.dropWhile(_.isLower) match
          case "Add" => vs(0) + vs(1)
          case "Sub" => vs(0) - vs(1)
          case "Mul" => vs(0) * vs(1)
          case "Div" => vs(0) / vs(1)
          case "Rem" => vs(0) % vs(1)
          case _     => -vs(0)
        if name.startsWith("wrapping") then (exact - lo).mod(hi - lo + 1) + lo else exact.max(lo).min(hi)
      }.mkString("", " ", "\n")
    }.mkString + "none\nDividedByZero\nafter\n1\n10.5\n"
    val _ = check("unchecked_members", src, expected)
