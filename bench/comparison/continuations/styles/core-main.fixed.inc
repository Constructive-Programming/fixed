fn main() -> () with Console + Decode + Overflow =
    let input = u32.parse(Console.readLine()).fold((v) -> v, (_) -> 0)
    let mode = input % 10
    let answer = FoldingSequence.indices((input / 10).toU64()).fold(17 is u32, (v, i) ->
        (batch(mode, v) + i.toU32() + 1) % 65521
    )
    Console.printLine(answer.show())
