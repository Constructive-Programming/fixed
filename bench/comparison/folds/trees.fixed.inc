data Tree:
    Leaf
    Branch(left: Tree, right: Tree)

fn make(depth: u64) -> Tree =
    Tree.unfold(depth, (d, build) ->
        if d == 0: Tree.Leaf else: Tree.Branch(build(d - 1), build(d - 1))
    )

fn check(tree: Tree) -> u64 with Overflow =
    tree.fold(() -> 1, (a, b) -> 1 + a + b)

fn main() -> () with Console + Overflow =
    Console.printLine(check(make(18)).show())
    let retained = make(17)
    let _ = FoldingSequence.indices(7).fold(131072 is u64, (iterations, i) ->
        let depth = 4 + 2 * i
        Console.printLine(iterations.show())
        Console.printLine(depth.show())
        let checksum = FoldingSequence.indices(iterations).fold(0 is u64, (sum, _) -> sum + check(make(depth)))
        Console.printLine(checksum.show())
        iterations / 4
    )
    Console.printLine(check(retained).show())
