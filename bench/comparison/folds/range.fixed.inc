type Words = RandomAccess of (u64, u64) + Updating of (u64, u64)

fn collect(n: u64) -> Words = Updating.tabulate(n, (i) -> i)

fn main() -> () with Console + Overflow + OutOfBounds =
    let values = collect(4000000)
    let total = FoldingSequence.indices(values.size()).fold(0 is u64, (sum, i) ->
        sum.wrappingAdd(values.at(values.size() - 1 - i))
    )
    Console.printLine(total.show())
