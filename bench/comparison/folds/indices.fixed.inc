use std.io.Console

fn indices(n: u64) -> List of u64 =
    List.unfold(0, (i, build) ->
        if i >= n: List.Nil else: List.Cons(i, build(i + 1))
    )
