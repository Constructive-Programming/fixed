fn step(x: u32) -> u32 with Overflow =
    (x * 25173 + 13849) % 65521

data Euclid:
    Done(value: u32)
    Next(rest: Euclid)

fn gcd(x: u32, y: u32) -> u32 =
    Euclid.unfoldN(32, (x, y), Euclid.Done(0), (state, build) ->
        let (a, b) = state
        if b == 0: Euclid.Done(a) else: build((b, a % b))
    ).fold((v) -> v, (v) -> v)

fn main() -> () with Console + Decode + Overflow =
    let input = u32.parse(Console.readLine()).fold((v) -> v, (_) -> 0)
    let n = (input / 10).toU64()
    let mode = input % 10
    if mode == 1:
        Console.printLine(FoldingSequence.indices(n).fold(17 is u32, (x, _) -> step(x)).show())
    else:
        let (_, answer) = FoldingSequence.indices(n).fold((17 is u32, 0 is u32), (state, _) ->
            let (x, total) = state
            let y = step(x)
            let v = if mode == 2: gcd(x, y) else: u32.parse("1".concat(y.show())).fold((a) -> a, (_) -> 0)
            (y, (total + v) % 1000000007)
        )
        Console.printLine(answer.show())
