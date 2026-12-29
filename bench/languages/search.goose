// Recursion, a generator, and copies of an array that several branches hold.
// Standard input is 100 * n + workload, numbered as in run.py.
import std;
import os;

fn step(x: u32) -> u32 { (x * 25173 + 13849) % 65521 }

recursive fn fib(n: u32) -> u32 {
    if n < 2 { return n; }
    return fib(n - 1) + fib(n - 2);
}

recursive fn trees(keys: u32, slots: u32) -> u32 {
    if keys == 0 { return 1; }
    if slots == 0 { return 0; }
    return trees(keys - 1, slots + 1) + trees(keys, slots - 1);
}

recursive fn queens(rows: u32, cols: u32, left: u32, right: u32) -> u32 {
    if rows == 0 { return 1; }
    var total: u32 = 0;
    var b: u32 = 1;
    for i in 0..13 {
        if ((cols | left | right) & b) == 0 {
            total += queens(rows - 1, cols + b, (left + b) * 2, (right + b) / 2);
        }
        b *= 2;
    }
    return total;
}

fn digest(a: u32[:], seed: u32) -> u32 {
    var h = seed;
    for &v in a { h = (step(h) + v) % 65521; }
    return h;
}

fn snapshots(log: u32) -> u32 {
    let len: i64 = 1 << log;
    var base: u32[>..] = [];
    for i in 0..len { base.push(step((i as u32) % 65521)); }
    var total: u32 = 0;
    for k in 1..5 {
        var branch: u32[>..] = [];
        branch.append(base);
        branch[len / 2 + k] = k as u32;
        total += digest(branch, k as u32);
    }
    return total;
}

fn generator(n: u32) -> u32 {
    var x: u32 = 17;
    for i in 0..(n as i64) {
        var sum: u32 = 0;
        for j in 0..128 {
            sum = (sum + x) % 65521;
            x = step(x);
        }
        x = ((sum + x) % 65521 + (i as u32) + 1) % 65521;
    }
    return x;
}

fn run(mode: u32, n: u32) -> u32 {
    if mode == 1 { return fib(n); }
    if mode == 3 { return generator(n); }
    if mode == 7 { return trees(n, 1); }
    if mode == 10 { return snapshots(n); }
    var b: u32 = 1;
    var total: u32 = 0;
    for i in 0..13 {
        if (i as u32) % (n % 100) == n / 100 { total += queens(12, b, b * 2, b / 2); }
        b *= 2;
    }
    return total;
}

fn main() {
    var line: u8[>..] = [];
    if !read_line(line) { return; }
    let input, ok = parse_uint(line);
    if !ok { return; }
    print(run((input % 100) as u32, (input / 100) as u32));
}
