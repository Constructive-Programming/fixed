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
    FoldingSequence.indices(n.toU64()).fold(x, (v, _) -> v * 2)

fn shard(first: u32, stride: u32) -> u32 with Arithmetic =
    FoldingSequence.indices(13).fold(0 is u32, (sum, i) ->
        if i.toU32() % stride == first: sum + column(power(i.toU32(), 1).toU32())
        else: sum
    )

fn digest(a: is RandomAccess of (u32, u64), seed: u32) -> u32 with Overflow + OutOfBounds =
    FoldingSequence.indices(a.size()).fold(seed, (h, i) -> (step(h) + a.at(i)) % 65521)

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
            FoldingSequence.indices(count.toU64()).fold(17 is u32, (v, i) ->
                (batch(mode, n, v) + i.toU32() + 1) % 65521
            )

fn main() -> () with Console + Decode + Arithmetic + OutOfBounds =
    let input = u32.parse(Console.readLine()).fold((v) -> v, (_) -> 0)
    Console.printLine(run(input % 100, input / 100).show())
