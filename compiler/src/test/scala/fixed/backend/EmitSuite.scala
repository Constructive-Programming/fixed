package fixed.backend

import java.nio.file.Path

import fixed.util.{DiagCode, SourceFile}

/** Programs (examples, benchmarks and small inline ones) through the whole slice pipeline: check, lower, emit, `clang`, run. Each run
  * compares standard output and checks the runtime's counters: every allocation is freed
  * (slice §4.8), and every frame cell released by a reset of its scope. These tests need `clang`
  * and fail, not skip, without it.
  */
class EmitSuite extends munit.FunSuite, EmitHarness:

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
    * A witness call is counted only for a reference: a `dup` or `drop` through an immediate's
    * witness is not called (`EmitLLVM.count`). Every benchmark reads its sizes from its `.input`,
    * one `readSize` per line; with `--no-specialise` each calls `Result.fold` on the parsed line
    * through its table, which drops the parsed value through its witness: a `Parsed of (ParseError,
    * u64)`, 9 bytes, so a cell, whose layout its arguments' witnesses decide in the baseline version
    * ([[Accessors]]). So 2 in the benchmarks whose input has two lines, 1 in `acc_loop`,
    * `bintrees`, `inversions`, `rbset`, `strings`, `temps` and `tree_twice`, and nothing more in any
    * benchmark whose values of parameter type are all immediates.
    *
    * Fused sites ([[Fusion]], Rule 7.4.b.1) build no list, and their loops
    * are built at the site's types in every mode, so they call no witness. A consumer (a function
    * folding its parameter once) called with a fresh `unfold` is inlined and its fold fused:
    * `records`' and `fail_chain`'s `total`, `fresh_map`'s `checksum`, and `generic_chain`'s generic
    * ones in their clones. So `nat_loop`, `list_pipeline`, `temps`, `fail_chain` (its abort's
    * payload, a `Stop` of one `u64`, is an immediate), `fresh_map` and `generic_chain` are fused throughout and reuse nothing (the `map` functions of
    * `list_pipeline` and `fresh_map` are proved in range from their elements' range, Rule E3.6.d,
    * so Rule 7.4.b.1's condition 4 holds). `records` reuses nothing: `discount` is inlined into the
    * step, and the `Order` the step builds and the one `discount` builds from it are only read, so
    * neither is built ([[ScalarReplace]]).
    * `acc_loop`: only `step`'s `Acc` is reused, 2,000,000 times, the same way.
    *
    * A structure that is kept is built by a derived `unfold`. A list is built in order, each cell
    * written into the hole of the one before (F6, `spec/memory_management.md` §7.1): no reversal,
    * so no reuse; with `--no-specialise` its `unfold`, `map` and folds handle its elements through
    * witnesses, which call nothing where the elements are immediates. A tree (`bintrees`, `scratch_tree`: two
    * folds read it, so it is built) is built node first; its `unfold`, whose step is inlined
    * ([[Fusion]]), is built at the tree's types in every mode and makes no witness call, nor do its
    * folds (the tree holds no value).
    * `shared_map`'s `bump_sum(base, i)` is not inlined (`base` is kept, not a fresh producer), so
    * each of the 200 maps fails a test on each cell of the shared `base`, 200 × 10,000.
    * `closures`: its list holds closures, references: 16 calls to build it and 200,000 × 16 (each
    * value folds the list).
    * `points` and `pairs`: per round `map` copies the shared list, a failed test per cell,
    * 200 × 5,000. `tree_twice`: `map` copies the shared tree, a failed test per node, 1,000,000.
    * `strings`: the accumulator tuple rebuilt by each of the 1,000,000 steps, without a test by
    * default. `rbset`: the cells rebuilt on each insertion path (a red node in `ins`, the cells
    * `balL` and `balR` rebuild from the ones they match, the root in `black`), 6,283,039 in all,
    * of which n − 1 are taken without a test by default.
    */
  private val reuseSites = Map(
    "bintrees" -> (List(0L, 0L, 0L, 0L), List(0L, 0L, 0L, 1L)),
    "nat_loop" -> (List(0L, 0L, 0L, 0L), List(0L, 0L, 0L, 2L)),
    "list_pipeline" -> (List(0L, 0L, 0L, 0L), List(0L, 0L, 0L, 2L)),
    "records" -> (List(0L, 0L, 0L, 0L), List(0L, 0L, 0L, 2L)),
    "fail_chain" -> (List(0L, 0L, 0L, 0L), List(0L, 0L, 0L, 2L)),
    "shared_map" -> (List(0L, 0L, 200L * 10000, 0L), List(0L, 0L, 200L * 10000, 2L)),
    "fresh_map" -> (List(0L, 0L, 0L, 0L), List(0L, 0L, 0L, 2L)),
    "generic_chain" -> (List(0L, 0L, 0L, 0L), List(0L, 0L, 0L, 2L)),
    "acc_loop" -> (List(2000000L, 0L, 0L, 0L), List(0L, 2000000L, 0L, 1L)),
    "points" -> (List(0L, 0L, 1000000L, 0L), List(0L, 0L, 1000000L, 2L)),
    "temps" -> (List(0L, 0L, 0L, 0L), List(0L, 0L, 0L, 1L)),
    "scratch_tree" -> (List(0L, 0L, 0L, 0L), List(0L, 0L, 0L, 2L)),
    "closures" -> (List(0L, 0L, 0L, 0L), List(0L, 0L, 0L, 2 + 16L + 200000L * 16)),
    "generic_sum" -> (List(0L, 0L, 0L, 0L), List(0L, 0L, 0L, 2L)),
    "inversions" -> (List(0L, 0L, 0L, 0L), List(0L, 0L, 0L, 1L)),
    "pairs" -> (List(0L, 0L, 1000000L, 0L), List(0L, 0L, 1000000L, 2L)),
    "rbset" -> (List(199999L, 6083040L, 0L, 0L), List(0L, 6283039L, 0L, 1L)),
    "strings" -> (List(1000000L, 0L, 0L, 0L), List(0L, 1000000L, 0L, 1L)),
    "tree_twice" -> (List(0L, 0L, 1000000L, 0L), List(0L, 0L, 1000000L, 1L))
  )

  /** `dup`s and `drop`s, in the default mode and with `--no-specialise`, of the programs whose
    * traversals borrow ([[Consume]], [[Rc.lentFields]]): measured, pinned exactly so that a
    * borrowing lost (more) or a count missing (fewer, which the checks may not see) fails here.
    * `generic_sum`: the folds call their steps directly ([[Steps]]) and count nothing per element;
    * the lists are built in order, with no reversal and no count per cell; with `--no-specialise` the fold is called through
    * the `Folding` table, whose entry owns the list and calls its step through its closure, so each
    * step counts the list's cells and the closure. `closures`: per value and function, a `dup` of
    * the function called, which its code drops. `inversions`: the rest `para` hands its step is
    * owned, so the fold over it counts each cell, 5,000 × 4,999 / 2 of the `dup`s. `bintrees`: the
    * first fold borrows the tree; the second, its last use, owns it and frees each node with both
    * children moved out (Rule PR6.1.a), so nothing is counted. Since that rule and Rule PR3.2.a,
    * no `dup` or `drop` of a static or frame cell, or of a field moved out of a cell taken apart, is
    * counted. `borrow_excl`: `bumpSecond(build(1))` inlines both readers into `main`
    * and builds of the list only its last cell, the first two being only read ([[ScalarReplace]]).
    * `borrow_deep`: its two `Chain`s of 500,000 come from `unfold`, whose
    * layers are frame cells by default ([[Steps]]) and dropped on the heap with `--no-specialise`:
    * 1,000,002 `drop`s more. No list is reversed, so building one counts nothing per cell (F6).
    * By default the `Parsed` of each size is a frame cell ([[placed]]), which is not dropped: one
    * `drop` fewer per line of input than with `--no-specialise`.
    */
  private val traffic = Map(
    "borrow_loops" -> ((23L, 57L), (23L, 57L)),
    "borrow_excl" -> ((18L, 31L), (18L, 31L)),
    "borrow_deep" -> ((4L, 1499012L), (4L, 1499012L)),
    "generic_sum" -> ((0L, 20411L), (16000001L, 16020814L)),
    "rbset" -> ((0L, 2697985L), (0L, 2697986L)),
    "bintrees" -> ((0L, 5L), (0L, 6L)),
    "closures" -> ((3200000L, 3200036L), (3200016L, 3200054L)),
    "inversions" -> ((12497500L, 12502503L), (12497500L, 12502504L)),
    "known_steps" -> ((21L, 53L), (23L, 55L)),
    "fip_moves" -> ((12L, 39L), (12L, 39L)),
    "match_guards" -> ((0L, 40L), (0L, 40L))
  )

  /** Allocations of each benchmark in every mode, heap and frame cells ([[placed]]) together, a
    * fact the design fixes; each ends with its
    * printed string, 1, and reading its sizes costs 2 per line of input (the line and the `Parsed`
    * cell). Fully fused ([[Fusion]]): `nat_loop`, `list_pipeline`, `fail_chain`, `fresh_map` and
    * `generic_chain` allocate nothing else, `acc_loop` its initial `Acc`, reused by every step, and `records` and
    * `temps`, whose records are only read, none ([[ScalarReplace]]): no list, no layer, no closure,
    * no `Order`, no `Box3`. A tree that is kept costs one cell per `Node` (a `Leaf` is static): its
    * `unfold`'s step is inlined and builds no layer ([[Fusion]]): `bintrees` 2^20 − 1, and its line
    * of two numbers, 2 `show`s and 2 `concat`s; `scratch_tree` 20,000 × 63. A list built by `upto(n)` and kept costs per
    * element the `Cons` layer and the cell, and once `upto`'s closure, 2n + 1: `shared_map`'s
    * `base`, 20,001, and its 200 maps, shared so never reused, 200 × 10,000. `points`: its list,
    * 2 × 5,000 + 1, and per round the fresh list of `map`, 200 × 5,000 (a `P` of two `u32` is an
    * immediate, Rule CM3.5: no cell of its own).
    * `closures`: per function a layer, a cell and the closure, and `ops`' closure, 3 × 16 + 1.
    * `generic_sum`: two lists, 2 × 20,001, the closure of `above`, which captures `lim`, in each of
    * its 400 calls, and the printed line, 7 strings; with `--no-specialise` also `total`'s closure,
    * which captures its witness, in each of its 400 calls ([[noSpecialiseExtra]]). `inversions`: the
    * keys, 10,001, and per key a frame of `para`'s stack and the closure of the fold, which captures
    * the key, 2 × 5,000. `pairs`: its list, 2 × 5,000 + 1, and per round the fresh list of `map`,
    * 200 × 5,000: by default a `Tuple of (u32, u32)` and a `Maybe of u32` are immediates
    * ([[Immediates]]: no function `main` reaches takes a witness), as `points`' `P` is. `rbset`: per key its new
    * cell, and a cell for each black node an insertion passes (`balL` and `balR` build theirs after
    * `ins` released the node), 2,497,983: counted, by instrumenting `ins` in `c/rbset.c`, which
    * builds the same tree (a count of its calls on a black node whose key differs). `strings`:
    * per key the number's string and the concatenation, and the initial tuple. `tree_twice`: per
    * node a cell (its step is inlined: no layer, no closure), and per node the copy `map` makes; 4 strings.
    */
  private val allocations = Map(
    "nat_loop" -> 5L,
    "list_pipeline" -> 5L,
    "points" -> (2L * 5000 + 1 + 200L * 5000 + 5),
    "acc_loop" -> 4L,
    "bintrees" -> (((1L << 20) - 1) + 4 + 2),
    "scratch_tree" -> (20000L * 63 + 5),
    "records" -> 5L,
    "fail_chain" -> 5L,
    "shared_map" -> (2L * 10000 + 1 + 200L * 10000 + 5),
    "fresh_map" -> 5L,
    "generic_chain" -> 5L,
    "closures" -> (3L * 16 + 1 + 5),
    "generic_sum" -> (2L * 20001 + 400 + 7 + 4),
    "inversions" -> (10001L + 2 * 5000 + 3),
    "pairs" -> (2L * 5000 + 1 + 200L * 5000 + 5),
    "rbset" -> (200000L + 2497983 + 3),
    "strings" -> (2L * 1000000 + 1 + 3),
    "tree_twice" -> (1000000L + 1000000 + 4 + 2),
    "temps" -> 3L
  )

  /** Allocations a benchmark adds with `--no-specialise`: closures that capture a witness
    * (`generic_sum`, `total`'s in each of its 400 calls). `pairs` adds none: its tuples and
    * `Maybe`s are immediates in the baseline versions too, laid out by their witnesses ([[Accessors]]).
    */
  private val noSpecialiseExtra = Map("generic_sum" -> 400L)

  /** Frame cells ([[Frames]]) of the benchmarks that place some, in the default mode and with
    * `--no-specialise`; every other benchmark places none (`temps`' `Box3`s, which it placed
    * on the fused loop's frame through `make#frame`, are no longer built: [[ScalarReplace]]). A list's derived `unfold` calls the
    * direct copy of its step ([[Steps]]), which bumps the layer it returns in the loop's frame,
    * through `#frame`: one frame cell per element of each list of scalars or immediates kept
    * (`generic_sum` 2 × 10,000, `inversions`, `points` and `pairs` 5,000, `shared_map` 10,000);
    * `closures`' layers hold references and stay on the heap ([[Frames]]: a `#frame` clone's
    * results hold no reference). With `--no-specialise` the
    * layer holds an element of parameter type and stays on the heap: the baseline loop stores the
    * element, a slot that may be a reference, into the cell it builds. A tree's `unfold` has no
    * layer: its step is inlined ([[Fusion]]). By default every benchmark also places, per line of its
    * input, the `Parsed` that `readSize`'s `parse` returns (`parse#frame`): a `Parsed of (ParseError,
    * u64)` holds no reference; with `--no-specialise` it stays on the heap.
    */
  private val placed = Map(
    "generic_sum" -> (2L * 10000, 0L),
    "inversions" -> (5000L, 0L),
    "points" -> (5000L, 0L),
    "pairs" -> (5000L, 0L),
    "shared_map" -> (10000L, 0L)
  )

  programs.foreach { (dir, name) =>
    test(s"$dir/$name prints its expected result"):
      val read = (ext: String) => java.nio.file.Files.readString(dir.resolve(s"$name.$ext"))
      val input = if dir.endsWith("runtime") then read("input") else ""
      val counts = check(name, read("fixed"), read("expected"), input, modes :+ unfused)
      reuseSites.get(name).foreach { (default, plain) =>
        assertEquals(sites(counts(Mode.Default)), default, "default")
        assertEquals(sites(counts(Mode.NoSpecialise)), plain, "--no-specialise")
        val frames = placed.getOrElse(name, (0L, 0L))
        val sizes = input.linesIterator.size.toLong
        assertEquals(counts(Mode.Default)("frame_allocs"), frames._1 + sizes, "default")
        assertEquals(counts(Mode.NoSpecialise)("frame_allocs"), frames._2, "--no-specialise")
      }
      traffic.get(name).foreach { (default, plain) =>
        val counted = (m: Mode) => (counts(m)("dups"), counts(m)("drops"))
        assertEquals(counted(Mode.Default), default, "default")
        assertEquals(counted(Mode.NoSpecialise), plain, "--no-specialise")
      }
      allocations.get(name).foreach { n =>
        val cells = (m: Mode) => counts(m)("allocs") + counts(m)("frame_allocs")
        assertEquals(cells(Mode.Default), n, Mode.Default)
        assertEquals(cells(Mode.NoSpecialise), n + noSpecialiseExtra.getOrElse(name, 0L), Mode.NoSpecialise)
      }
  }

  /** [[Steps]]: a loop given a known closure is copied for its code and calls the code's direct
    * copy, with no call through a code pointer; one that also keeps the closure is not copied.
    */
  test("a loop's known step is a direct call; a loop that keeps its closure is not copied"):
    val src = java.nio.file.Files.readString(Path.of("compiler", "src", "test", "fixed", "modes", "known_steps.fixed"))
    modes.foreach { m =>
      val fns = Native.definitions(ir("known_steps", src, m))
      val copied = (f: String) => fns.filter((n, _) => n.startsWith(s"@\"fx_u_$f@") || n.startsWith(s"@\"fx_u_$f["))
      val copies = List("each", "twice", "swap", "gfold").flatMap(copied).filter(_._1.drop(1).contains("@"))
      assertEquals(copies.size, 5 + 1 + 2 + 5, s"$m: ${fns.keys}")
      copies.foreach { (n, d) =>
        val onward = "@\"fx_u_[^\"]*@".r.findFirstIn(d._2).isDefined
        assert(!d._2.contains("%code.") && onward, s"$m: $n calls neither its step's direct copy nor a copy")
      }
      List("kept", "once").foreach(f => assert(!fns.keys.exists(_.startsWith(s"@\"fx_u_$f@")), s"$m: $f copied"))
    }

  /** `modes/lone_unfold`: its trees are kept, so built, each node one cell: 1,023 + 3 + 100 + 20,
    * and 18 before the step of node 13 fails (a node's cell is built before its subtrees: nodes 0,
    * 2 and 6 on the path to 13, and the subtrees of nodes 1 and 5); 28 strings. Unfused, each step
    * that returns a node also allocates its layer, one per node built; and the closures of `heap`
    * and of `checked`'s two calls are built. Those layers are frame cells: the step's direct copy
    * bumps them in the loop's frame ([[Steps]]).
    */
  test("a tree's unfold that no fold consumes builds no layer cells"):
    val src = java.nio.file.Files.readString(Path.of("compiler", "src", "test", "fixed", "modes", "lone_unfold.fixed"))
    val expected =
      java.nio.file.Files.readString(Path.of("compiler", "src", "test", "fixed", "modes", "lone_unfold.expected"))
    val counts = check("lone_unfold", src, expected, in = modes :+ unfused)
    val nodes = 1023L + 3 + 100 + 20 + 18
    modes.foreach(m => assertEquals((counts(m)("allocs"), counts(m)("frame_allocs")), (nodes + 28, 0L), m))
    val frames = counts(unfused)("frame_allocs")
    assertEquals((counts(unfused)("allocs") + frames, frames), (2 * nodes + 28 + 3, nodes))

  test("a record accumulator of an inlined consumer is rebuilt in place (Rule 7.4.b.1)"):
    val src = header + "data B:\n    B(a: u64, b: u64)\n\nfn upto(n: u64) -> List of u64 =\n" +
      "    List.unfold(0, (i) -> if i >= n: List.Nil else: List.Cons(i, i + 1))\n\n" +
      "fn pair(xs: List of u64) -> u64 with Overflow =\n    let p = xs.fold(B.B(0, 1), (acc, x) -> B.B(acc.a + x, acc.b + 1))\n" +
      "    p.a + p.b\n\nfn main() -> () with Console + Overflow =\n    Console.printLine(pair(upto(1000)).show())\n"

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
      "fusion_generic",
      List("generic", "transformed", "passed", "chained", "mixed", "generics", "built"),
      List("refused", "read"),
      List("bumped", "twice", "later", "span", "through[u64]", "via[u64]", "thrice[u64]", "until[u64]")
    ),
    ("fusion_strings", List("main"), List("shared"), List("both", "stop")),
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

        /** `f` or its copies for the closures it calls ([[Steps]]). */
        val fusing = (f: String) =>
          fns.exists((n, d) =>
            (n == s"@\"fx_u_$f\"" || n.startsWith(s"@\"fx_u_$f@")) && d._2.contains("@\"fx_u_fused.")
          )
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
    val src = header + "fn once(n: u64) -> u64 with Overflow =\n    n * 3 + 1\n\n" +
      "fn main() -> () with Console + Overflow =\n    Console.printLine(once(4).show())\n"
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
    val src = Native.list +
      "fn main() -> () with Console + Overflow =\n    let a = L.C(1, L.C(2, L.E))\n    let b = bump(a)\n" +
      "    Console.printLine(first(a).show())\n    Console.printLine(first(b).show())\n"
    val counts = check("shared_bump", src, "1\n2\n", in = modes ++ cellModes)
    cellModes.foreach(m => assertEquals(sites(counts(m)).init, List(0L, 0L, 1L), m))

    /** With the pass, `bump` and `first` are inlined into `main` and `a` is only read: no cell to reuse. */
    modes.foreach(m => assertEquals(sites(counts(m)).init, List(0L, 0L, 0L), m))

  test("past the clone budget the caller calls the shared version (Rule CM5.6)"):
    val src = Native.list +
      "fn three(a: L, b: L, c: L) -> u64 with Overflow = first(bump(a)) + first(bump(b)) + first(bump(c))\n\n" +
      "fn drive(a: L, b: L, c: L) -> u64 with Overflow =\n" +
      "    three(a, b, c) + three(a, b, L.E) + three(a, L.E, c) + three(L.E, b, c) + three(L.E, L.E, L.E)\n" +
      "        + first(a) + first(b) + first(c)\n\n" +
      "fn main() -> () with Console + Overflow =\n    Console.printLine(drive(L.C(1, L.E), L.C(2, L.E), L.C(3, L.E)).show())\n"

    /** `drive`'s first call uses its arguments again later, so it calls the shared `three` in every
      * mode. At budget 16 only the clones for the last two calls fit, so the middle two call the
      * shared version too. Each list says, per call, whether it calls the shared `three`.
      */
    val tight = Mode(budget = 16)
    val _ = check("cap_copy", src, "33\n", in = modes :+ tight)
    val threes = (m: Mode) =>
      val drive = Native.definitions(ir("cap_copy", src, m))("@\"fx_u_drive\"")._2
      "call i64 @\"fx_u_three([^\"]*)\"".r.findAllMatchIn(drive).map(_.group(1).isEmpty).toList
    assertEquals(threes(Mode.Default), List(true, false, false, false, false))
    assertEquals(threes(tight), List(true, true, true, false, false))

  test("a value a caller keeps goes to the fip fn's borrowing copy with no dup; its last use to the owning body"):
    val src = Native.listData + "fn sz(xs: L) -> u64 with Overflow =\n    match xs:\n        L.E => 0\n" +
      "        L.C(h, t) => h + sz(t)\n\nfip fn g(xs: L) -> u64 with Overflow = sz(xs)\n\n" + Native.bump +
      "fn main() -> () with Console + Overflow =\n    let l = bump(L.C(1, L.C(2, L.E)))\n" +
      "    Console.printLine((g(l) + g(l)).show())\n"
    val counts = check("fip_lend", src, "8\n")
    assertEquals(counts(Mode.Default)("dups"), 0L, "no dup at either call")

  test("a value a program keeps reaches a fip function as a copy it makes itself, and the copy is freed (Rule MM18.3)"):
    val cp = "fn cp(xs: L) -> L =\n    match xs:\n        L.E => L.E\n        L.C(h, t) => L.C(h, cp(t))\n\n"
    val src = Native.listData + "fip " + Native.bump + Native.first + cp +
      "fn main() -> () with Console + Overflow =\n    let a = L.C(1, L.C(2, L.E))\n" +
      "    Console.printLine(first(bump(cp(a))).show())\n    Console.printLine(first(a).show())\n"
    check("fip_copy", src, "2\n1\n")

  private val cells = Native.list +
    "fn rest(xs: L) -> L =\n    match xs:\n        L.C(_, t) => t\n        L.E => L.E\n\n"

  test("a value and a part of it passed to one call stay intact (3.4.M6, Rule Q9.4)"):
    val src = cells + "fn both(xs: L, ys: L) -> u64 with Overflow = first(bump(xs)) + first(ys)\n\n" +
      "fn main() -> () with Console + Overflow =\n    let a = L.C(1, L.C(5, L.E))\n    Console.printLine(both(a, rest(a)).show())\n"
    check("alias_part", src, "7\n")

  /** `q` dies inside a `match` and `r` inside an `if`, each dropped there: the cells built after
    * them must not reuse theirs. `swap` reuses its own argument's cell; with `--no-specialise` its
    * baseline version holds `Pair of (A, B)` by its arguments' witnesses and takes the token only
    * because the witness says cell ([[Accessors]], `fx_reuse_open`).
    */
  test("a cell that dies inside a branch is not reused after it; a generic swap reuses its argument"):
    val src = header + "data Pair of (A, B):\n    P(a: A, b: B)\n\n" +
      "fn swap(p: Pair of (A, B)) -> Pair of (B, A) =\n    match p:\n        Pair.P(x, y) => Pair.P(y, x)\n\n" +
      "fn main() -> () with Console =\n    let q = swap(Pair.P(\"a\".concat(\"b\"), 7))\n" +
      "    match q:\n        Pair.P(n, s) => Console.printLine(s.concat(n.show()))\n" +
      "    let r = Pair.P(\"c\".concat(\"d\"), 8)\n    if \"x\".concat(\"y\") == \"xy\":\n" +
      "        match r:\n            Pair.P(s, n) => Console.printLine(s)\n    else:\n        Console.printLine(\"no\")\n" +
      "    let t = Pair.P(\"e\".concat(\"f\"), 9)\n    match t:\n        Pair.P(s, n) => Console.printLine(s)\n"
    val counts = check("reuse_after_branch", src, "ab7\ncd\nef\n", in = modes ++ cellModes)
    assertEquals(
      sites(counts(cellDefault)),
      List(1L, 0L, 0L, 0L),
      "swap reuses its argument's cell without a test, once"
    )
    assertEquals(
      sites(counts(cellPlain)),
      List(0L, 1L, 0L, 1L),
      "--no-specialise: swap reuses the cell once its rc test passes; 1 call through a witness"
    )

    /** With the pass, by default `swap`'s clone is inlined and every `Pair` is only read: no cell to
      * reuse; with `--no-specialise` `swap` is the baseline, no reader, and reuses as before; 1
      * witness call, the `dup` of the `String` field (the `i64` field's is not called).
      */
    assertEquals(sites(counts(Mode.Default)), List(0L, 0L, 0L, 0L))
    assertEquals(sites(counts(Mode.NoSpecialise)), List(0L, 1L, 0L, 1L))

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
          List("unfoldLoop", "mapLoop", "length", "foldDown", "foldUp", "paraDown", "paraUp")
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

  test("map over a fresh list reuses its cells after an `rc == 1` test, in every mode (F6)"):
    val src = header + "fn upto(n: u64) -> List of u64 =\n    List.unfold(0, (i) ->\n        if i >= n:\n" +
      "            List.Nil\n        else:\n            List.Cons(i, i + 1)\n    )\n\n" +
      "fn sum(xs: List of u64) -> u64 with Overflow = xs.fold(0, (a, x) -> a + x)\n\n" +
      "fn main() -> () with Console + Overflow =\n" +
      "    Console.printLine(sum(upto(4).map((x) -> x % 8 * 2)).show())\n"

    /** Fused ([[Fusion]]), `sum` is inlined and no list exists; these builds keep the lists. */
    assert(!ir("map_reuse", src, Mode.Default).contains("mapLoop"))
    val (kept, keptPlain) = (unfused, Mode.NoSpecialise.copy(fusion = false))
    val (default, plain) = (ir("map_reuse", src, kept), ir("map_reuse", src, keptPlain))
    List(default, plain).foreach(code =>
      assert(code.contains("call ptr @fx_reuse_moved(") && !code.contains("fx_reuse_excl"), code)
    )

    /** Two loops of four cells each, `unfold` and `map`, each building its list in order (F6). `map`
      * reuses the cells of the fresh list after a passing test, in both modes (see VersionSuite,
      * records); the reuses without a test the default mode had were those of the reversals, gone.
      */
    val counts = check("map_reuse", src, "12\n", in = List(kept, keptPlain))
    assertEquals(sites(counts(kept)).init, List(0L, 4L, 0L))
    assertEquals(sites(counts(keptPlain)).init, List(0L, 4L, 0L))

    /** Ownership clones off (and fusion): the clone of the type axis stays, so no witness call; every reuse tests. */
    val typeOnly = kept.copy(ownership = false)
    val off = ir("map_reuse", src, typeOnly)
    assert(
      off.contains("@\"fx_u_List of u64.map[u64]") && !off.contains("#x[") && !off.contains("fx_reuse_excl("),
      off
    )
    val (code, out, err) = run("map_reuse_typeonly", src, "", typeOnly)
    assertEquals((code, out), (0, "12\n"), err)
    assertEquals(sites(Native.counters(err)), List(0L, 4L, 0L, 0L))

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

  test("with room for one clone, one program runs the clone of a function and its baseline version (Rule CM5.6)"):
    val src = header + "fn pick(xs: List of A, d: A) -> A = xs.fold(d, (acc, x) -> x)\n\n" +
      "fn main() -> () with Console =\n    Console.printLine(pick([\"a\".concat(\"b\")], \"c\"))\n" +
      "    Console.printLine([1, 2].fold(0, (s, i) -> pick([i], s)).show())\n"
    val unit = Native.compiled("one_clone.fixed", src)
    val fns = Backend.analyse(unit).fold(ds => fail(s"$ds"), _.fns)
    val one = Mode(fns.find(_.name == "pick").fold(0)(f => Core.lets(f.body).size))
    val (code, out, err) = run("one_clone", src, "", one)
    assertEquals((code, out), (0, "ab\n2\n"), err)
    val counts = Native.counters(err)
    assertEquals(counts.get("allocs"), counts.get("frees"), err)
    assert(counts("wops") > 0, "the String call runs the baseline version")
    val callers = Native.definitions(ir("one_clone", src, one)).filterNot(_._1.startsWith("@\"fx_u_pick"))
    val calls =
      callers.values.flatMap(d => "call \\S+ @\"fx_u_(pick[^\"]*)\"".r.findAllMatchIn(d._2).map(_.group(1))).toSet
    assertEquals(calls, Set("pick", "pick[i64]"), "main's String call goes to the baseline, its i64 calls to the clone")

  test("one baseline version of a Numeric function runs at u8 and at i64; comparisons follow the sign (4.1.M7b)"):
    val src = header + "fn grow(x: N is Numeric) -> N with Overflow = x * 2 + 100\n\n" +
      "fn compare(a: N is Numeric + Ord, b: N) -> String =\n" +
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
    assert(plain.contains("call i64 @\"fx_u_grow\"(ptr @fx_w_imm1, ptr @\"fx_t_u8:Numeric\","), plain)
    assert(plain.contains("call i64 @\"fx_u_grow\"(ptr @fx_w_imm8, ptr @\"fx_t_i64:Numeric\","), plain)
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
    val ir = this.ir("slots", slotted, cellDefault)
    val stored = "store (\\S+) [^,]+, ptr %st\\.".r.findAllMatchIn(ir).map(_.group(1)).toSet
    assertEquals(stored, Set("i64"), ir)
    assert("%wd\\.\\d+ = ptrtoint ptr ".r.findFirstIn(ir).isDefined, s"the String field is not zero-extended:\n$ir")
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

  /** A closure's exclusive and shared code pointers are payload slots 0 and 1, at bytes 16 and 24 of
    * a cell with a header: stored zero-extended to 64 bits where the closure is built, padded to the
    * slot with zeros in a static closure (`() -> ()`), and loaded straight from the slot by a call.
    */
  test("a closure's code pointers are its slots 0 and 1, each a full 64-bit slot (Rules CM3.3, PR5.6)"):
    val ir = lowered("closure_slots", closures).fold(ds => fail(s"$ds"), identity)
    val code = "%fx\\.code \\{ ptr @\"fx_u_lambda[^\"]*\", \\[0 x i64\\] zeroinitializer \\}"
    assert(s"<\\{ i64 -1, i16 -1, i16 0, i32 0, $code, $code \\}>".r.findFirstIn(ir).isDefined, ir)
    val stores =
      ("%(wd\\.cd\\.\\d+) = ptrtoint ptr @\"fx_u_lambda[^\"]*\" to i64\n" +
        "  %(st\\.\\d+) = getelementptr inbounds i8, ptr %\\S+, i64 (\\d+)\n  store i64 %(\\S+), ptr %(\\S+)\n").r
        .findAllMatchIn(ir)
        .map(m => (m.group(3), m.group(1) == m.group(4) && m.group(2) == m.group(5)))
        .toList
    assertEquals(stores.map(_._1).toSet, Set("16", "24"), ir)
    assert(stores.forall(_._2), ir)
    val loads =
      "%code\\.\\d+\\.p = getelementptr inbounds i8, ptr %\\S+, i64 (\\d+)".r.findAllMatchIn(ir).map(_.group(1)).toSet
    assert(loads.contains("24") && loads.subsetOf(Set("8", "16", "24")), s"$loads\n$ir")

  /** Widening and narrowing cancel out in a round trip, so the convention itself is checked here.
    * A closure call names the instructions that widen its argument `i` as `%wd.<call>.<i>`. The
    * direct copy of a closure's code (`@direct`, [[Steps]]) is an ordinary function.
    */
  test("a closure's code takes and returns 64-bit slots; the caller widens, the callee narrows (Rule CM3.3(3))"):
    val ir = lowered("closure_slots", closures).fold(ds => fail(s"$ds"), identity)
    val types = (args: String) => args.split(", ").map(_.takeWhile(_ != ' ')).toSet
    val calls =
      "call (\\S+) %code\\.\\d+\\(([^)]*)\\)".r.findAllMatchIn(ir).map(m => (m.group(1), m.group(2), m.matched))
    val defs = Native.definitions(ir).collect {
      case (n, (ret, f)) if n.startsWith("@\"fx_u_lambda") && !n.contains("@direct") =>
        (ret, f.drop(1).takeWhile(_ != ')'), n)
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
  test("a program's own Show on u64 is never the prelude's: a qualified and a table call print `mine`, not `5`"):
    val own = header +
      "cap Show:\n    fn show -> String\nu64 satisfies Show:\n    fn show = \"mine\"\nfn five() -> u64 = 5\n"
    List(
      "direct" -> "fn main() -> () with Console = Console.printLine(Show.show(five()))\n",
      "table" ->
        "fn d(x: T is Show) -> String = x.show()\nfn main() -> () with Console = Console.printLine(d(five()))\n"
    ).foreach((name, main) => check(s"own_show_$name", own + main, "mine\n"))

  test("a problem in the prelude's code is reported at its line in the prelude's file"):
    /** A program's own `Optional` as the representation of the prelude's `List.head`, whose body the
      * backend cannot build at it. The comment makes the program longer than the prelude's offset of
      * that line, where formatting the span in the program's file would show a wrong position rather
      * than fail.
      */
    val opt =
      "data Opt of A:\n    No\n    Yes(v: A)\nOpt satisfies Optional:\n    Yes as some\n    No as none\n" +
        "Opt satisfies Folding:\n    fn fold(init: R, f: (R, Part) -> R) = init\n" +
        "    fn foldRight(init: R, f: (Part, R) -> R) = init\n    fn find(pred: Part -> bool) = self\n"
    val first = "fn first(xs: List of u64) -> u64 =\n    match xs.head:\n        Opt.Yes(v) => v\n        Opt.No => 0\n"
    val src = header + opt + first + "fn main() -> () with Console = Console.printLine(first([5, 6]).show())\n" +
      "// " + "x" * 20000 + "\n"
    val ds = lowered("prelude_problem", src).fold(identity, _ => fail("lowered"))
    val prelude = scala.io.Source.fromResource("stdlib/prelude.fixed").getLines().toList
    val line = prelude.indexWhere(_.startsWith("    fn head = match self:")) + 1
    assert(line > 0, "the prelude's List satisfies Sequencing with a body for head")
    val shown = ds.map(fixed.util.Reporter(SourceFile.fromString("prelude_problem.fixed", src)).format)
    assert(shown.exists(_.startsWith(s"stdlib/prelude.fixed:$line:5: error[B005]: values of type is Optional")), shown)

  test(
    "a float literal pattern in Ordered.Ordered is B005 at the literal: the backend does not build it"
  ):
    val src = "fn f(o: Ordered of f64) -> u64 = match o:\n    Ordered.Ordered(0.5) => 1\n    _ => 2\n" +
      "fn g(x: f64) -> u64 = x.ordered().fold((o) -> f(o), () -> 3)\nfn main() -> u64 = g(0.5)\n"
    val ds = lowered("float_literal", src).fold(identity, _ => fail("lowered"))
    assertEquals(ds.map(d => (d.code, d.span.start)), List((DiagCode.B005, src.indexOf("0.5)"))))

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
