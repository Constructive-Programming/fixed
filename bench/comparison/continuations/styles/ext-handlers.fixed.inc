effect Stop:
    fn stop(x: u64) -> !

affine effect Stream:
    fn emit(x: u32) -> ()

affine effect Pause:
    fn suspend(x: u32) -> u32

multishot effect Index:
    fn index -> u32

multishot effect Choice:
    fn choose -> bool

linear effect Inner:
    fn advance(x: u32) -> u32

linear effect Outer:
    fn advance(x: u32) -> u32

fn abortLoop(n: u32, x: u32) -> u32 with Overflow + Stop =
    descent(n, x).fold((v) -> Stop.stop(v.toU64()), (_, a) -> step(a))

fn generate(n: u32, x: u32) -> u32 with Stream =
    FoldingSequence.indices(n.toU64()).fold(x, (v, _) ->
        Stream.emit(v)
        step(v)
    )

fn unwind(depth: u32, x: u32) -> u32 with Overflow + Pause =
    descent(depth, x).fold((v) -> Pause.suspend(v), (v, a) -> (step(a) + v) % 65521)

fn repeated(x: u32) -> u32 with Overflow + Index =
    step((x + Index.index()) % 65521)

fn nested(n: u32, x: u32) -> u32 with Inner + Outer =
    FoldingSequence.indices(n.toU64()).fold(x, (v, _) -> Outer.advance(Inner.advance(v)))

fn innerLoop(x: u32) -> u32 with Overflow + Outer =
    handle nested(64, x):
        Inner.advance(v) => resume(step(v))

fn batch(mode: u32, depth: u32, x: u32) -> u32 with Overflow =
    match mode:
        2 =>
            handle abortLoop(16, x):
                Stop.stop(v) => v.toU32()
        3 =>
            handle generate(128, x):
                Stream.emit(v) => (v + resume(())) % 65521
        4 =>
            handle unwind(depth, x):
                Pause.suspend(v) => step(resume(step(v)))
        5 =>
            handle repeated(x):
                Index.index() =>
                    let a = resume(0) + resume(1) + resume(2) + resume(3)
                    let b = resume(4) + resume(5) + resume(6) + resume(7)
                    (a + b) % 65521
        _ =>
            handle innerLoop(x):
                Outer.advance(v) => resume(step(v.wrappingAdd(1) % 65521))

fn trees(n: u32) -> u32 with Overflow + Choice =
    Branches.unfoldN(35, (n, 1 is u32), Branches.Answer(0), (state, build) ->
        let (keys, slots) = state
        if keys == 0: Branches.Answer(1)
        else:
            if slots == 0: Branches.Answer(0)
            else:
                if Choice.choose(): build((keys - 1, slots + 1))
                else: build((keys, slots - 1))
    ).fold((v) -> v, (a, b) -> a + b)

fn countTrees(n: u32) -> u32 with Overflow =
    handle trees(n):
        Choice.choose() => resume(true) + resume(false)

fn chooseBoard(start: Board) -> u32 with Arithmetic + Choice =
    Branches.unfoldN(171, start, Branches.Answer(0), (s, build) ->
        if s.rows == 0: Branches.Answer(1)
        else:
            if s.bit == 8192: Branches.Answer(0)
            else:
                if available(s) && Choice.choose(): build(place(s))
                else: build(skip(s))
    ).fold((v) -> v, (a, b) -> a + b)

fn queens(rows: u32, cols: u32, left: u32, right: u32) -> u32 with Arithmetic =
    handle chooseBoard(Board.State(rows, cols, left, right, 1)):
        Choice.choose() => resume(true) + resume(false)

fn column(b: u32) -> u32 with Arithmetic =
    queens(12, b, b * 2, b / 2)

// Allocate before the choice so every resume starts with the same array.
fn captured(n: u64, write: bool) -> u32 with Overflow + OutOfBounds + Index =
    let a = allocate(n)
    let k = Index.index()
    branch(a, k, write)

fn capture(n: u64, write: bool) -> u32 with Overflow + OutOfBounds =
    handle captured(n, write):
        Index.index() => resume(1) + resume(2) + resume(3) + resume(4)
