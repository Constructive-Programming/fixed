import std;
import os;

fn step(x: u32) -> u32 { (x * 25173 + 13849) % 65521 }

fn gcd(a: u32, b: u32) -> u32 {
    var x = a;
    var y = b;
    while y != 0 {
        let r = x % y;
        x = y;
        y = r;
    }
    return x;
}

fn main() {
    var line: u8[>..] = [];
    if !read_line(line) { return; }
    let input, ok = parse_uint(line);
    if !ok { return; }
    let n = (input / 10) as i64;
    let mode = input % 10;
    var x: u32 = 17;
    var total: u32 = 0;
    if mode == 1 {
        for i in 0..n { x = step(x); }
        total = x;
    } else if mode == 2 {
        for i in 0..n {
            let y = step(x);
            total = (total + gcd(x, y)) % 1000000007;
            x = y;
        }
    } else {
        for i in 0..n {
            x = step(x);
            let text = str("1", x);
            let v, valid = parse_uint(text);
            if valid { total = (total + (v as u32)) % 1000000007; }
        }
    }
    print(total);
}
