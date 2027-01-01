fn generate(x: u32) -> u32 with Overflow =
    let (last, sum) = FoldingSequence.indices(128).fold((x, 0 is u32), (state, _) ->
        let (v, total) = state
        (step(v), (total + v) % 65521)
    )
    (sum + last) % 65521

fn batch(mode: u32, depth: u32, x: u32) -> u32 with Overflow =
    match mode:
        2 => FoldingSequence.indices(16).fold(x, (v, _) -> step(v))
        3 => generate(x)
        4 => step(descent(depth, x).fold((v) -> step(v), (v, a) -> (step(a) + v) % 65521))
        5 => FoldingSequence.indices(8).fold(0 is u32, (sum, i) -> sum + step((x + i.toU32()) % 65521)) % 65521
        _ => FoldingSequence.indices(64).fold(x, (v, _) -> step((step(v) + 1) % 65521))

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
