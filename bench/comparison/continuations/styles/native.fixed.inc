fn prefix(slot: u64) -> u32 with Arithmetic =
    let id = (slot * 137) % 256
    let i = (id / 16).toU32()
    let j = (id % 16).toU32()
    if i >= 13 || j >= 13: 0
    else:
        let a = power(i, 1).toU32()
        let b = power(j, 1).toU32()
        if a == b || a * 2 == b || a / 2 == b: 0
        else: queens(11, a + b, (a * 2 + b) * 2, (a / 2 + b) / 2)

fn boards() -> Words with Arithmetic =
    Updating.tabulate(256, (id) -> prefix(id))

fn main() -> () with Console + Arithmetic + OutOfBounds =
    let counts = boards()
    let total = FoldingSequence.indices(counts.size()).fold(0 is u32, (sum, i) -> sum + counts.at(i))
    Console.printLine(total.show())
