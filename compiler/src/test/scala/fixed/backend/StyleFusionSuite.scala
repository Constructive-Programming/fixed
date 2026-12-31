package fixed.backend

import java.nio.file.Path

import fixed.driver.CompilationUnit

/** Seed bounds, tail-only fusion, leaf end inlining and direct evidence promotion on the continuation style
  * workloads (`bench/comparison/continuations/styles`), with their runtime counters and exact answers.
  */
class StyleFusionSuite extends munit.FunSuite, EmitHarness:

  final private case class Built(exe: Path, ir: String, unit: CompilationUnit)

  private val builtCache = scala.collection.mutable.Map.empty[String, Built]

  private def built(name: String, source: String): Built =
    builtCache.getOrElseUpdate(
      name, {
        val unit = Native.compiled(s"$name.fixed", source)
        val (_, linkages) = Backend.linkages(unit, Mode.Default).fold(ds => fail(s"lowering failed: $ds"), identity)
        val ir = linkages(false)
        val exe = Backend.ship(ir, dir.resolve(name), checks = true, stats = true).fold(d => fail(d.message), identity)
        Built(exe, ir, unit)
      }
    )

  private def runOn(b: Built, stdin: String): (String, Map[String, Long]) =
    val (code, out, err) = Native.run(b.exe, stdin)
    assertEquals(code, 0, err)
    val counters = Native.counters(err)
    assert(counters.contains("allocs") && counters.contains("frees"), s"no counters: $err")
    assertEquals(counters.get("allocs"), counters.get("frees"), s"leak: $err")
    assertEquals(counters.get("frame_allocs"), counters.get("frame_frees"), s"frame leak: $err")
    (out, counters)

  private def blockOf(ir: String, name: String): String =
    ir.split("\ndefine ").toList.tail.find(_.takeWhile(_ != '(').contains(name)).getOrElse(fail(s"no $name in IR"))

  /** The four assembled style programs, copied from the benchmark sources so the tests run the same shapes. */
  private val corePlain =
    """use std.io.Console


fn step(x: u32) -> u32 =
    x.wrappingMul(25173).wrappingAdd(13849) % 65521

fn indices(n: u64) -> List of u64 =
    List.unfold(0, (i, build) ->
        if i >= n: List.Nil else: List.Cons(i, build(i + 1))
    )

data Branches:
    Answer(value: u32)
    Split(left: Branches, right: Branches)

data Path:
    End(value: u32)
    Frame(value: u32, rest: Path)

fn descent(depth: u32, x: u32) -> Path with Overflow =
    Path.unfoldN(depth.toU64() + 1, (depth, x), Path.End(0), (state, build) ->
        let (remaining, v) = state
        if remaining == 0: Path.End(v)
        else: Path.Frame(v, build((remaining - 1, step(v))))
    )

fn chain(x: u32) -> u32 =
    indices(256).fold(x, (v, _) -> step(v))

fn unwind(depth: u32, x: u32) -> u32 with Overflow =
    descent(depth, x).fold((v) -> step(v), (v, a) -> (step(a) + v) % 65521)

fn search(x: u32, prune: bool) -> u32 with Overflow =
    Branches.unfoldN(13, (12 is u32, x), Branches.Answer(0), (state, build) ->
        let (remaining, v) = state
        if remaining == 0: Branches.Answer(v)
        else:
            if prune && v % 7 == 0: Branches.Answer(0)
            else:
                let y = step(v)
                Branches.Split(build((remaining - 1, y)), build((remaining - 1, (y + 1) % 65521)))
    ).fold((v) -> v, (a, b) -> (a + b) % 65521)

fn replay(x: u32) -> (u32, u32) with Overflow =
    descent(128, x).fold((v) -> (v, (v + 1) % 65521), (v, pair) ->
        let (a, b) = pair
        ((step(a) + v) % 65521, (step(b) + v) % 65521)
    )

fn batch(mode: u32, x: u32) -> u32 with Overflow =
    match mode:
        1 => chain(x)
        2 => step(unwind(64, x))
        5 =>
            let (a, b) = replay(x)
            (a + 3 * b) % 65521
        _ => search(x, mode == 4)

fn main() -> () with Console + Decode + Overflow =
    let input = u32.parse(Console.readLine()).fold((v) -> v, (_) -> 0)
    let mode = input % 10
    let answer = indices((input / 10).toU64()).fold(17 is u32, (v, i) ->
        (batch(mode, v) + i.toU32() + 1) % 65521
    )
    Console.printLine(answer.show())
"""

  private val extPlain =
    """use std.io.Console


fn step(x: u32) -> u32 =
    x.wrappingMul(25173).wrappingAdd(13849) % 65521

fn indices(n: u64) -> List of u64 =
    List.unfold(0, (i, build) ->
        if i >= n: List.Nil else: List.Cons(i, build(i + 1))
    )

data Branches:
    Answer(value: u32)
    Split(left: Branches, right: Branches)

data Path:
    End(value: u32)
    Frame(value: u32, rest: Path)

fn descent(depth: u32, x: u32) -> Path with Overflow =
    Path.unfoldN(depth.toU64() + 1, (depth, x), Path.End(0), (state, build) ->
        let (remaining, v) = state
        if remaining == 0: Path.End(v)
        else: Path.Frame(v, build((remaining - 1, step(v))))
    )

fn generate(x: u32) -> u32 with Overflow =
    let (last, sum) = indices(128).fold((x, 0 is u32), (state, _) ->
        let (v, total) = state
        (step(v), (total + v) % 65521)
    )
    (sum + last) % 65521

fn batch(mode: u32, depth: u32, x: u32) -> u32 with Overflow =
    match mode:
        2 => indices(16).fold(x, (v, _) -> step(v))
        3 => generate(x)
        4 => step(descent(depth, x).fold((v) -> step(v), (v, a) -> (step(a) + v) % 65521))
        5 => indices(8).fold(0 is u32, (sum, i) -> sum + step((x + i.toU32()) % 65521)) % 65521
        _ => indices(64).fold(x, (v, _) -> step((step(v) + 1) % 65521))

fn countTrees(n: u32) -> u32 with Overflow =
    Branches.unfoldN(35, (n, 1 is u32), Branches.Answer(0), (state, build) ->
        let (keys, slots) = state
        if keys == 0: Branches.Answer(1)
        else:
            if slots == 0: Branches.Answer(0)
            else: Branches.Split(build((keys - 1, slots + 1)), build((keys, slots - 1)))
    ).fold((v) -> v, (a, b) -> a + b)

fn column(b: u32) -> u32 with Arithmetic =
    queens(12, b, b * 2, b / 2)

fn capture(n: u64, write: bool) -> u32 with Overflow + OutOfBounds =
    let a = allocate(n)
    branch(a, 1, write) + branch(a, 2, write) + branch(a, 3, write) + branch(a, 4, write)

data Moves:
    Done(count: u32)
    Forced(next: Moves)
    Either(take: Moves, pass: Moves)

fn queens(rows: u32, cols: u32, left: u32, right: u32) -> u32 with Arithmetic =
    Moves.unfoldN(171, Board.State(rows, cols, left, right, 1), Moves.Done(0), (s, build) ->
        if s.rows == 0: Moves.Done(1)
        else:
            if s.bit == 8192: Moves.Done(0)
            else:
                if available(s): Moves.Either(build(place(s)), build(skip(s)))
                else: Moves.Forced(build(skip(s)))
    ).fold((v) -> v, (v) -> v, (a, b) -> a + b)

data Board:
    State(rows: u32, cols: u32, left: u32, right: u32, bit: u32)

fn available(s: Board) -> bool with Arithmetic =
    (s.cols / s.bit) % 2 == 0 && (s.left / s.bit) % 2 == 0 && (s.right / s.bit) % 2 == 0

fn place(s: Board) -> Board with Arithmetic =
    Board.State(s.rows - 1, s.cols + s.bit, (s.left + s.bit) * 2, (s.right + s.bit) / 2, 1)

fn skip(s: Board) -> Board with Arithmetic =
    Board.State(s.rows, s.cols, s.left, s.right, s.bit * 2)

type Words = RandomAccess of (u32, u64) + Updating of (u32, u64)

fn fib(n: u32) -> u32 =
    Branches.unfoldN(n.toU64() + 1, n, Branches.Answer(0), (k, build) ->
        if k < 2: Branches.Answer(k)
        else: Branches.Split(build(k - 1), build(k - 2))
    ).fold((v) -> v, (a, b) -> a.wrappingAdd(b))

fn power(n: u32, x: u64) -> u64 with Overflow =
    indices(n.toU64()).fold(x, (v, _) -> v * 2)

fn shard(first: u32, stride: u32) -> u32 with Arithmetic =
    indices(13).fold(0 is u32, (sum, i) ->
        if i.toU32() % stride == first: sum + column(power(i.toU32(), 1).toU32())
        else: sum
    )

fn digest(a: is RandomAccess of (u32, u64), seed: u32) -> u32 with Overflow + OutOfBounds =
    indices(a.size()).fold(seed, (h, i) -> (step(h) + a.at(i)) % 65521)

fn branch(a: Words, k: u32, write: bool) -> u32 with Overflow + OutOfBounds =
    let index = a.size() / 2 + k.toU64()
    let b = if write: (if index < a.size(): a.set(index, k) else: OutOfBounds.outOfBounds()) else: a
    digest(b, k)

fn allocate(n: u64) -> Words with Overflow =
    Updating.tabulate(n, (i) -> step(i.toU32() % 65521))

fn run(mode: u32, n: u32) -> u32 with Arithmetic + OutOfBounds =
    match mode:
        1 => fib(n)
        7 => countTrees(n)
        8 => shard(n / 100, n % 100)
        9 => capture(power(n, 1), false)
        10 => capture(power(n, 1), true)
        _ =>
            let count = if mode == 4: 32768 else: n
            indices(count.toU64()).fold(17 is u32, (v, i) ->
                (batch(mode, n, v) + i.toU32() + 1) % 65521
            )

fn main() -> () with Console + Decode + Arithmetic + OutOfBounds =
    let input = u32.parse(Console.readLine()).fold((v) -> v, (_) -> 0)
    Console.printLine(run(input % 100, input / 100).show())

"""

  private val coreHandlers =
    """use std.io.Console


fn step(x: u32) -> u32 =
    x.wrappingMul(25173).wrappingAdd(13849) % 65521

fn indices(n: u64) -> List of u64 =
    List.unfold(0, (i, build) ->
        if i >= n: List.Nil else: List.Cons(i, build(i + 1))
    )

data Branches:
    Answer(value: u32)
    Split(left: Branches, right: Branches)

data Path:
    End(value: u32)
    Frame(value: u32, rest: Path)

fn descent(depth: u32, x: u32) -> Path with Overflow =
    Path.unfoldN(depth.toU64() + 1, (depth, x), Path.End(0), (state, build) ->
        let (remaining, v) = state
        if remaining == 0: Path.End(v)
        else: Path.Frame(v, build((remaining - 1, step(v))))
    )

linear effect Tick:
    fn advance(x: u32) -> u32

affine effect Pause:
    fn suspend(x: u32) -> u32

multishot effect Choice:
    fn choose -> bool

effect Search:
    linear fn advance(x: u32) -> u32
    multishot fn choose -> bool
    fn prune -> !

fn chain(n: u32, x: u32) -> u32 with Tick =
    indices(n.toU64()).fold(x, (v, _) -> Tick.advance(v))

fn unwind(depth: u32, x: u32) -> u32 with Pause + Overflow =
    descent(depth, x).fold((v) -> Pause.suspend(v), (v, a) -> (step(a) + v) % 65521)

fn fork(depth: u32, x: u32) -> u32 with Choice + Overflow =
    indices(depth.toU64()).fold(x, (v, _) ->
        let y = step(v)
        if Choice.choose(): y else: (y + 1) % 65521
    )

fn pruned(depth: u32, x: u32) -> u32 with Search + Overflow =
    indices(depth.toU64()).fold(x, (v, _) ->
        if v % 7 == 0: Search.prune()
        else:
            let y = Search.advance(v)
            if Search.choose(): y else: (y + 1) % 65521
    )

fn replay(depth: u32, x: u32) -> u32 with Choice + Overflow =
    descent(depth, x).fold((v) -> if Choice.choose(): v else: (v + 1) % 65521,
        (v, a) -> (step(a) + v) % 65521)
fn searchBatch(mode: u32, x: u32) -> u32 with Overflow =
    if mode == 1:
        handle chain(256, x):
            Tick.advance(v) => resume(step(v))
    else:
        if mode == 2:
            handle unwind(64, x):
                Pause.suspend(v) => step(resume(step(v)))
        else:
            if mode == 3:
                handle fork(12, x):
                    Choice.choose() =>
                        let a = resume(true)
                        let b = resume(false)
                        (a + b) % 65521
            else:
                handle pruned(12, x):
                    Search.advance(v) => resume(step(v))
                    Search.prune() => 0
                    Search.choose() =>
                        let a = resume(true)
                        let b = resume(false)
                        (a + b) % 65521

fn batch(mode: u32, x: u32) -> u32 with Overflow =
    if mode == 5:
        handle replay(128, x):
            Choice.choose() =>
                let a = resume(true)
                let b = resume(false)
                (a + 3 * b) % 65521
    else: searchBatch(mode, x)


fn main() -> () with Console + Decode + Overflow =
    let input = u32.parse(Console.readLine()).fold((v) -> v, (_) -> 0)
    let mode = input % 10
    let answer = indices((input / 10).toU64()).fold(17 is u32, (v, i) ->
        (batch(mode, v) + i.toU32() + 1) % 65521
    )
    Console.printLine(answer.show())
"""

  private val extHandlers =
    """use std.io.Console


fn step(x: u32) -> u32 =
    x.wrappingMul(25173).wrappingAdd(13849) % 65521

fn indices(n: u64) -> List of u64 =
    List.unfold(0, (i, build) ->
        if i >= n: List.Nil else: List.Cons(i, build(i + 1))
    )

data Branches:
    Answer(value: u32)
    Split(left: Branches, right: Branches)

data Path:
    End(value: u32)
    Frame(value: u32, rest: Path)

fn descent(depth: u32, x: u32) -> Path with Overflow =
    Path.unfoldN(depth.toU64() + 1, (depth, x), Path.End(0), (state, build) ->
        let (remaining, v) = state
        if remaining == 0: Path.End(v)
        else: Path.Frame(v, build((remaining - 1, step(v))))
    )

effect Stop:
    fn stop(x: u64) -> !

affine effect Stream:
    fn emit(x: u32) -> ()

affine effect Pause:
    fn suspend(x: u32) -> u32

multishot effect Index:
    fn index -> u32

multishot effect Choice:
    fn choose -> bool

linear effect Inner:
    fn advance(x: u32) -> u32

linear effect Outer:
    fn advance(x: u32) -> u32

fn abortLoop(n: u32, x: u32) -> u32 with Overflow + Stop =
    descent(n, x).fold((v) -> Stop.stop(v.toU64()), (_, a) -> step(a))

fn generate(n: u32, x: u32) -> u32 with Stream =
    indices(n.toU64()).fold(x, (v, _) ->
        Stream.emit(v)
        step(v)
    )

fn unwind(depth: u32, x: u32) -> u32 with Overflow + Pause =
    descent(depth, x).fold((v) -> Pause.suspend(v), (v, a) -> (step(a) + v) % 65521)

fn repeated(x: u32) -> u32 with Overflow + Index =
    step((x + Index.index()) % 65521)

fn nested(n: u32, x: u32) -> u32 with Inner + Outer =
    indices(n.toU64()).fold(x, (v, _) -> Outer.advance(Inner.advance(v)))

fn innerLoop(x: u32) -> u32 with Overflow + Outer =
    handle nested(64, x):
        Inner.advance(v) => resume(step(v))

fn batch(mode: u32, depth: u32, x: u32) -> u32 with Overflow =
    match mode:
        2 =>
            handle abortLoop(16, x):
                Stop.stop(v) => v.toU32()
        3 =>
            handle generate(128, x):
                Stream.emit(v) => (v + resume(())) % 65521
        4 =>
            handle unwind(depth, x):
                Pause.suspend(v) => step(resume(step(v)))
        5 =>
            handle repeated(x):
                Index.index() =>
                    let a = resume(0) + resume(1) + resume(2) + resume(3)
                    let b = resume(4) + resume(5) + resume(6) + resume(7)
                    (a + b) % 65521
        _ =>
            handle innerLoop(x):
                Outer.advance(v) => resume(step(v.wrappingAdd(1) % 65521))

fn trees(n: u32) -> u32 with Overflow + Choice =
    Branches.unfoldN(35, (n, 1 is u32), Branches.Answer(0), (state, build) ->
        let (keys, slots) = state
        if keys == 0: Branches.Answer(1)
        else:
            if slots == 0: Branches.Answer(0)
            else:
                if Choice.choose(): build((keys - 1, slots + 1))
                else: build((keys, slots - 1))
    ).fold((v) -> v, (a, b) -> a + b)

fn countTrees(n: u32) -> u32 with Overflow =
    handle trees(n):
        Choice.choose() => resume(true) + resume(false)

fn chooseBoard(start: Board) -> u32 with Arithmetic + Choice =
    Branches.unfoldN(171, start, Branches.Answer(0), (s, build) ->
        if s.rows == 0: Branches.Answer(1)
        else:
            if s.bit == 8192: Branches.Answer(0)
            else:
                if available(s) && Choice.choose(): build(place(s))
                else: build(skip(s))
    ).fold((v) -> v, (a, b) -> a + b)

fn queens(rows: u32, cols: u32, left: u32, right: u32) -> u32 with Arithmetic =
    handle chooseBoard(Board.State(rows, cols, left, right, 1)):
        Choice.choose() => resume(true) + resume(false)

fn column(b: u32) -> u32 with Arithmetic =
    queens(12, b, b * 2, b / 2)

// Allocate before the choice so every resume starts with the same array.
fn captured(n: u64, write: bool) -> u32 with Overflow + OutOfBounds + Index =
    let a = allocate(n)
    let k = Index.index()
    branch(a, k, write)

fn capture(n: u64, write: bool) -> u32 with Overflow + OutOfBounds =
    handle captured(n, write):
        Index.index() => resume(1) + resume(2) + resume(3) + resume(4)


data Board:
    State(rows: u32, cols: u32, left: u32, right: u32, bit: u32)

fn available(s: Board) -> bool with Arithmetic =
    (s.cols / s.bit) % 2 == 0 && (s.left / s.bit) % 2 == 0 && (s.right / s.bit) % 2 == 0

fn place(s: Board) -> Board with Arithmetic =
    Board.State(s.rows - 1, s.cols + s.bit, (s.left + s.bit) * 2, (s.right + s.bit) / 2, 1)

fn skip(s: Board) -> Board with Arithmetic =
    Board.State(s.rows, s.cols, s.left, s.right, s.bit * 2)

type Words = RandomAccess of (u32, u64) + Updating of (u32, u64)

fn fib(n: u32) -> u32 =
    Branches.unfoldN(n.toU64() + 1, n, Branches.Answer(0), (k, build) ->
        if k < 2: Branches.Answer(k)
        else: Branches.Split(build(k - 1), build(k - 2))
    ).fold((v) -> v, (a, b) -> a.wrappingAdd(b))

fn power(n: u32, x: u64) -> u64 with Overflow =
    indices(n.toU64()).fold(x, (v, _) -> v * 2)

fn shard(first: u32, stride: u32) -> u32 with Arithmetic =
    indices(13).fold(0 is u32, (sum, i) ->
        if i.toU32() % stride == first: sum + column(power(i.toU32(), 1).toU32())
        else: sum
    )

fn digest(a: is RandomAccess of (u32, u64), seed: u32) -> u32 with Overflow + OutOfBounds =
    indices(a.size()).fold(seed, (h, i) -> (step(h) + a.at(i)) % 65521)

fn branch(a: Words, k: u32, write: bool) -> u32 with Overflow + OutOfBounds =
    let index = a.size() / 2 + k.toU64()
    let b = if write: (if index < a.size(): a.set(index, k) else: OutOfBounds.outOfBounds()) else: a
    digest(b, k)

fn allocate(n: u64) -> Words with Overflow =
    Updating.tabulate(n, (i) -> step(i.toU32() % 65521))

fn run(mode: u32, n: u32) -> u32 with Arithmetic + OutOfBounds =
    match mode:
        1 => fib(n)
        7 => countTrees(n)
        8 => shard(n / 100, n % 100)
        9 => capture(power(n, 1), false)
        10 => capture(power(n, 1), true)
        _ =>
            let count = if mode == 4: 32768 else: n
            indices(count.toU64()).fold(17 is u32, (v, i) ->
                (batch(mode, n, v) + i.toU32() + 1) % 65521
            )

fn main() -> () with Console + Decode + Arithmetic + OutOfBounds =
    let input = u32.parse(Console.readLine()).fold((v) -> v, (_) -> 0)
    Console.printLine(run(input % 100, input / 100).show())

"""

  private val soundness =
    """use std.io.Console

effect Outer:
    fn ping -> u32

fn indices(n: u64) -> List of u64 =
    List.unfold(0, (i, build) ->
        if i >= n: List.Nil else: List.Cons(i, build(i + 1))
    )

fn withOuter(f: u32 -> u32 with Outer + Overflow, n: u32) -> u32 with Outer + Overflow =
    indices(n.toU64()).fold(0 is u32, (a, i) -> a + f(i.toU32()))

fn main() -> () with Console + Overflow =
    let result = handle withOuter((x) -> Outer.ping() + x, 4):
        Outer.ping() => resume(7)
    Console.printLine(result.show())
"""

  test("ext-plain BST: countTrees(16) fuses, allocates at most 4 heap cells and no frame cells"):
    val b = built("style_ext_plain", extPlain)
    val (out, c) = runOn(b, "1607\n")
    assertEquals(out, "35357670\n")
    assert(c("allocs") <= 4L, c)
    assertEquals(c("frame_allocs"), 0L)
    val fns = blockOf(b.ir, "fused.")
    assert(fns.nonEmpty)
    assert(!b.ir.contains("@\"fx_u_Branches.unfoldN"), "plain BST still calls the unfused unfoldN")

  test("ext-plain Queens: unfused Moves.unfoldN keeps no frame cells and the memory report names the blocker"):
    val b = built("style_ext_plain", extPlain)
    val (out, c) = runOn(b, "108\n")
    assertEquals(out, "73712\n")
    assertEquals(c("frame_allocs"), 0L)
    val a = Backend.analyse(b.unit, Mode.Default.budget).fold(ds => fail(s"lowering failed: $ds"), identity)
    val report = MemoryReport.text(b.unit, a)
    assert(
      report.contains("a step or `map` function has an effect in its row (condition 4): unproved Overflow at"),
      report
    )
    val line = extPlain.linesIterator.indexWhere(_.contains("build(place(s))")) + 1
    assert(report.contains(s"unproved Overflow at $line:"), report)

  test("plain affine, depth, fib, fork, prune and replay keep no frame cells and exact answers"):
    val ext = built("style_ext_plain", extPlain)
    val core = built("style_core_plain", corePlain)
    val cases = List(
      (ext, "3701\n", "24157817\n", "fib"),
      (ext, "51204\n", "40956\n", "depth"),
      (core, "3000002\n", "31735\n", "affine"),
      (core, "120003\n", "2285\n", "fork"),
      (core, "480004\n", "47053\n", "prune"),
      (core, "1500005\n", "21264\n", "replay")
    )
    cases.foreach { (b, input, expected, name) =>
      val (out, c) = runOn(b, input)
      assertEquals(out, expected, name)
      assertEquals(c("frame_allocs"), 0L, name)
    }

  test("core-handlers fork: direct evidence promotion removes the bracket and halves heap allocations"):
    val b = built("style_core_handlers", coreHandlers)
    val (out, c) = runOn(b, "120003\n")
    assertEquals(out, "2285\n")
    assert(c("frame_allocs") > 0L && c("frame_allocs") == c("frame_frees"), c)
    assert(c("allocs") <= 98300000L, c)
    assert(!b.ir.contains("fx_ev_enter"), "bracket enter remains")
    assert(!b.ir.contains("fx_ev_put"), "bracket put remains")
    assert(!b.ir.contains("fx_ev_get"), "bracket get remains")
    val fork = blockOf(b.ir, "fx_u_fork")
    assert(!fork.contains("fx_ev_leave"), fork)

  test("ext-handlers generator: direct evidence promotion removes fx_ev_* and halves heap allocations"):
    val b = built("style_ext_handlers", extHandlers)
    val (out, c) = runOn(b, "20000003\n")
    assertEquals(out, "3860\n")
    assert(c("frame_allocs") > 0L && c("frame_allocs") == c("frame_frees"), c)
    assert(c("allocs") <= 51300000L, c)
    assert(!b.ir.contains("fx_ev_enter"), "bracket enter remains")
    assert(!b.ir.contains("fx_ev_put"), "bracket put remains")
    assert(!b.ir.contains("fx_ev_get"), "bracket get remains")
    val generate = blockOf(b.ir, "fx_u_generate")
    assert(!generate.contains("fx_ev_leave"), generate)

  test(
    "ext-handlers trees: tail-only fusion and promotion cut heap allocations fourfold with local fx_kframe continuations"
  ):
    val b = built("style_ext_handlers", extHandlers)
    val (out, c) = runOn(b, "1607\n")
    assertEquals(out, "35357670\n")
    assert(c("frame_allocs") > 0L && c("frame_allocs") == c("frame_frees"), c)
    assert(c("allocs") <= 97600000L, c)

  test(
    "ext-handlers chooseBoard: tail-only fusion and promotion cut heap allocations fourfold with local fx_kframe continuations"
  ):
    val b = built("style_ext_handlers", extHandlers)
    val (out, c) = runOn(b, "108\n")
    assertEquals(out, "73712\n")
    assert(c("frame_allocs") > 0L && c("frame_allocs") == c("frame_frees"), c)
    assert(c("allocs") <= 9400000L, c)

  test("handlers abort keeps no frame cells"):
    val b = built("style_ext_handlers", extHandlers)
    val (out, c) = runOn(b, "200000002\n")
    assertEquals(out, "57814\n")
    assertEquals(c("frame_allocs"), 0L)

  test("direct evidence is not promoted across an opaque callee that reads an outer effect"):
    val b = built("style_soundness", soundness)
    val (out, c) = runOn(b, "\n")
    assertEquals(out, "34\n")
    assertEquals(c("allocs"), c("frees"))
    assert(b.ir.contains("fx_ev_get"), "the outer effect lookup through an opaque closure was stripped")
    assert(b.ir.contains("fx_ev_enter"), "the bracket around the opaque callee was stripped")

  test("direct evidence promotion refuses a fused call after fx_ev_leave"):
    val i64 = CType.Int(64, signed = true)
    val i32 = CType.Int(32, signed = false)
    val unit = CType.Unit
    val now: Atom.Var = Atom.Var("now", i64)
    val saved: Atom.Var = Atom.Var("saved", i64)
    val rest: Atom.Var = Atom.Var("rest", i64)
    val put: Atom.Var = Atom.Var("put", unit)
    val left: Atom.Var = Atom.Var("left", unit)
    val result: Atom.Var = Atom.Var("result", i32)
    val clause: Atom.Var = Atom.Var("clause", CType.Boxed)
    val body =
      Expr.Let(
        now,
        Rhs.Call("fx_ev_now", Nil, true),
        Expr.Let(
          saved,
          Rhs.Call("fx_ev_enter", List(now), true),
          Expr.Let(
            rest,
            Rhs.Call("fx_ev_now", Nil, true),
            Expr.Let(
              put,
              Rhs.Call("fx_ev_put", List(Atom.IntC(1, i64), Atom.IntC(2, i64), clause, rest), true),
              Expr.Let(
                left,
                Rhs.Call("fx_ev_leave", List(saved), true),
                Expr.Let(result, Rhs.Call("fused.demo", Nil, false), Expr.Ret(result))
              )
            )
          )
        )
      )
    val caller = Fn("caller", Nil, i32, body)
    val target = Fn("fused.demo", Nil, i32, Expr.Ret(Atom.IntC(0, i32)))
    val fns = scala.collection.mutable.Map("caller" -> caller, "fused.demo" -> target)
    DirectEvidence.promote(fns)
    assertEquals(fns("caller"), caller)
    assertEquals(fns("fused.demo"), target)
