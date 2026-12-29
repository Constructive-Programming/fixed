import std;
import os;

recursive fn ways(weights: u64[:], left: u64) -> u64 {
    if weights.len == 0 { return if left == 0 { 1 } else { 0 }; }
    let w = weights[0];
    let rest = weights[1..];
    if w > left { return ways(rest, left); }
    return ways(rest, left - w) + ways(rest, left);
}

fn main() {
    var line: u8[>..] = [];
    if !read_line(line) { return; }
    let n, ok = parse_uint(line);
    if !ok { return; }
    var weights: u64[>..] = [];
    for i in 0..(n as i64) { weights.push((i + 1) as u64); }
    print(ways(weights[..], n * (n + 1) / 4));
}
