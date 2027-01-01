fn chain(x: u32) -> u32 =
    FoldingSequence.indices(256).fold(x, (v, _) -> step(v))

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
