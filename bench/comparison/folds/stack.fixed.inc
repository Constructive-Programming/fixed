fn main() -> () with Console =
    let stack = FoldingSequence.indices(4000000).fold(List.Nil is List of u64, (tail, i) -> List.Cons(i, tail))
    Console.printLine(stack.fold(0 is u64, (sum, i) -> sum.wrappingAdd(i)).show())
