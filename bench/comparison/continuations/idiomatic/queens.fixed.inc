// Alternate entry point for either extended Fixed source. The build inserts
// solvePrefix from the direct or handler variant of column.
fn prefix(slot: u64) -> u32 with Arithmetic =
    let id = (slot * 137) % 256
    let i = (id / 16).toU32()
    let j = (id % 16).toU32()
    if i >= 13 || j >= 13: 0
    else:
        let a = power(i, 1).toU32()
        let b = power(j, 1).toU32()
        if a == b || a * 2 == b || a / 2 == b: 0
        else: solvePrefix(a + b, (a * 2 + b) * 2, (a / 2 + b) / 2)

fn boards() -> Words with Arithmetic =
    Updating.tabulate(256, (id) -> prefix(id))

rec fn totalBoards(a: is RandomAccess of (u32, u64), n: u64, total: u32) -> u32 with Overflow + OutOfBounds =
    if n == 0: total
    else: totalBoards(a, n - 1, total + a.at(n - 1))

fn main() -> () with Console + Arithmetic + OutOfBounds =
    let counts = boards()
    Console.printLine(totalBoards(counts, counts.size(), 0).show())
