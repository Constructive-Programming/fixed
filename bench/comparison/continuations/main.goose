import std;
import os;

fn step(x: u32) -> u32 { (x * 25173 + 13849) % 65521 }

recursive fn unwind(depth: u32, x: u32) -> u32 {
    if depth == 0 { return step(x); }
    return (step(unwind(depth - 1, step(x))) + x) % 65521;
}

recursive fn replay(depth: u32, x: u32) -> u32, u32 {
    if depth == 0 { return x, (x + 1) % 65521; }
    let a, b = replay(depth - 1, step(x));
    return (step(a) + x) % 65521, (step(b) + x) % 65521;
}

recursive fn search(depth: u32, x: u32, prune: bool) -> u32 {
    if depth == 0 { return x; }
    if prune && x % 7 == 0 { return 0; }
    let y = step(x);
    let a = search(depth - 1, y, prune);
    let b = search(depth - 1, (y + 1) % 65521, prune);
    return (a + b) % 65521;
}

fn main() {
    var line: u8[>..] = [];
    if !read_line(line) { return; }
    let input, ok = parse_uint(line);
    if !ok { return; }
    let n = (input / 10) as i64;
    let mode = input % 10;
    var x: u32 = 17;
    for i in 0..n {
        if mode == 1 {
            for j in 0..256 { x = step(x); }
        } else if mode == 2 {
            x = step(unwind(64, x));
        } else if mode == 5 {
            let a, b = replay(128, x);
            x = (a + 3 * b) % 65521;
        } else {
            x = search(12, x, mode == 4);
        }
        x = (x + (i as u32) + 1) % 65521;
    }
    print(x);
}
