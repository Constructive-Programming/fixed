linear effect Tick:
    fn advance(x: u32) -> u32

affine effect Pause:
    fn suspend(x: u32) -> u32

multishot effect Choice:
    fn choose -> bool

effect Search:
    linear fn advance(x: u32) -> u32
    multishot fn choose -> bool
    fn prune -> !

fn chain(n: u32, x: u32) -> u32 with Tick =
    FoldingSequence.indices(n.toU64()).fold(x, (v, _) -> Tick.advance(v))

fn unwind(depth: u32, x: u32) -> u32 with Pause + Overflow =
    descent(depth, x).fold((v) -> Pause.suspend(v), (v, a) -> (step(a) + v) % 65521)

fn fork(depth: u32, x: u32) -> u32 with Choice + Overflow =
    FoldingSequence.indices(depth.toU64()).fold(x, (v, _) ->
        let y = step(v)
        if Choice.choose(): y else: (y + 1) % 65521
    )

fn pruned(depth: u32, x: u32) -> u32 with Search + Overflow =
    FoldingSequence.indices(depth.toU64()).fold(x, (v, _) ->
        if v % 7 == 0: Search.prune()
        else:
            let y = Search.advance(v)
            if Search.choose(): y else: (y + 1) % 65521
    )

fn replay(depth: u32, x: u32) -> u32 with Choice + Overflow =
    descent(depth, x).fold((v) -> if Choice.choose(): v else: (v + 1) % 65521,
        (v, a) -> (step(a) + v) % 65521)
fn searchBatch(mode: u32, x: u32) -> u32 with Overflow =
    if mode == 1:
        handle chain(256, x):
            Tick.advance(v) => resume(step(v))
    else:
        if mode == 2:
            handle unwind(64, x):
                Pause.suspend(v) => step(resume(step(v)))
        else:
            if mode == 3:
                handle fork(12, x):
                    Choice.choose() =>
                        let a = resume(true)
                        let b = resume(false)
                        (a + b) % 65521
            else:
                handle pruned(12, x):
                    Search.advance(v) => resume(step(v))
                    Search.prune() => 0
                    Search.choose() =>
                        let a = resume(true)
                        let b = resume(false)
                        (a + b) % 65521

fn batch(mode: u32, x: u32) -> u32 with Overflow =
    if mode == 5:
        handle replay(128, x):
            Choice.choose() =>
                let a = resume(true)
                let b = resume(false)
                (a + 3 * b) % 65521
    else: searchBatch(mode, x)
