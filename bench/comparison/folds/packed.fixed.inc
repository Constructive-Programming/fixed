type Words = RandomAccess of (u64, u64) + Updating of (u64, u64)

fn reserve(n: u64) -> Words = Updating.tabulate(n, (_) -> 0)

fn main() -> () with Console + Overflow + OutOfBounds =
    let stack = FoldingSequence.indices(4000000).fold(reserve(4000000), (a, i) ->
        if i < a.size(): a.set(i, i) else: OutOfBounds.outOfBounds()
    )
    let total = FoldingSequence.indices(stack.size()).fold(0 is u64, (sum, i) ->
        sum.wrappingAdd(stack.at(stack.size() - 1 - i))
    )
    Console.printLine(total.show())
