fn main() -> () with Console + Overflow + OutOfBounds =
    let keys = generate(4194304)
    let bins = FoldingSequence.indices(keys.size()).fold(zeros(), (counts, i) ->
        let k = keys.at(i).toU64()
        if k < counts.size(): counts.set(k, counts.at(k).wrappingAdd(1))
        else: OutOfBounds.outOfBounds()
    )
    let digest = FoldingSequence.indices(bins.size()).fold(0 is u32, (h, i) ->
        xor32(h.wrappingMul(2654435761), bins.at(i))
    )
    Console.printLine(digest.show())
