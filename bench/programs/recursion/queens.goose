import std;
import os;

// Retain each row's remaining candidates in a small worker-local stack.
fn prefix(n: i64, slot: i64) -> u32 {
    let id = (slot * 137) % 256;
    let full: u32 = (1 << n) - 1;
    let a: u32 = 1 << (id >> 4);
    let b: u32 = 1 << (id & 15);
    if (a | b) > full || (a | (a << 1) | (a >> 1)) & b != 0 { return 0; }
    var cols: u32[14] = [0; 14];
    var left: u32[14] = [0; 14];
    var right: u32[14] = [0; 14];
    var free: u32[14] = [0; 14];
    cols[2] = a | b;
    left[2] = ((a << 1) | b) << 1;
    right[2] = ((a >> 1) | b) >> 1;
    free[2] = full & ~(cols[2] | left[2] | right[2]);
    var row: i64 = 2;
    var total: u32 = 0;
    while row >= 2 {
        let candidates = free[row];
        if candidates == 0 { row--; continue; }
        let rest = candidates & (candidates - 1);
        let bit = rest ^ candidates;
        free[row] = rest;
        if row + 1 == n { total++; continue; }
        cols[row + 1] = cols[row] | bit;
        left[row + 1] = (left[row] | bit) << 1;
        right[row + 1] = (right[row] | bit) >> 1;
        row++;
        free[row] = full & ~(cols[row] | left[row] | right[row]);
    }
    return total;
}

fn main() {
    var line: u8[>..] = [];
    if !read_line(line) { return; }
    let n, ok = parse_int(line);
    if !ok || n < 2 || n > 13 { return; }
    var counts: u32[256] = [0; 256];
    par for i in 256 { counts[i] = prefix(n, i); }
    var total: u32 = 0;
    for v in counts { total += v; }
    print(total);
}
