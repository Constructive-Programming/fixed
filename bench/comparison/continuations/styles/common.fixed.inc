use std.io.Console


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
