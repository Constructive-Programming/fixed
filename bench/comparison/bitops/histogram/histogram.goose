import std;

// 2^24 keys written in parallel, then counted by one thread, as histogram_native.fixed.
let KEYS = 16777216;

fn mix(x: u32) -> u32 {
    let a = x ^ (x << 13);
    let b = a ^ (a >> 17);
    return b ^ (b << 5);
}

fn key(i: i64) -> u32 {
    let seed = (i as! u32 + 1) * 2654435761 + 7;
    return mix(mix(seed)) & 255;
}

fn fill(keys: u32[:]) {
    par for &k, i in keys { k = key(i); }
}

fn main() {
    var keys: u32[>..] = [];
    keys.resize(KEYS, 0);
    fill(keys);
    var bins: u32[256] = [0; 256];
    for k in keys { bins[k]++; }
    var h: u32 = 0;
    for n in bins { h = (h * 2654435761) ^ n; }
    print(h);
}
