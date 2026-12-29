import std;
import os;

fn step(x: u32) -> u32 { (x * 25173 + 13849) % 65521 }

recursive fn descend(depth: u32, x: u32) -> u32 {
    guard depth > 0 else { return x from exit_batch; }
    return step(descend(depth - 1, step(x)));
}

fn exit_batch(x: u32) -> u32 { descend(16, x) }

coro fn values(seed: u32) -> u32 yield u32 {
    var x = seed;
    for i in 0..128 {
        yield x;
        x = step(x);
    }
    return x;
}

fn generator(seed: u32) -> u32 {
    var stream = values { seed };
    var total: u32 = 0;
    loop {
        let v, more = resume(stream);
        guard more else { break; }
        total = (total + v) % 65521;
    }
    return (total + result(stream)) % 65521;
}

fn main() {
    var line: u8[>..] = [];
    if !read_line(line) { return; }
    let input, ok = parse_uint(line);
    if !ok { return; }
    var x: u32 = 17;
    for i in 0..((input / 100) as i64) {
        let y = if input % 100 == 2 { exit_batch(x) } else { generator(x) };
        x = (y + (i as u32) + 1) % 65521;
    }
    print(x);
}
