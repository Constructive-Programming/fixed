use rayon::prelude::*;
use std::io;

fn count(full: u32, cols: u32, left: u32, right: u32) -> u32 {
    if cols == full {
        return 1;
    }
    let mut free = full & !(cols | left | right);
    let mut total = 0;
    while free != 0 {
        let bit = free & free.wrapping_neg();
        free &= free - 1;
        total += count(full, cols | bit, (left | bit) << 1, (right | bit) >> 1);
    }
    total
}

fn prefix(full: u32, slot: u32) -> u32 {
    let id = (slot * 137) % 256;
    let a = 1 << (id >> 4);
    let b = 1 << (id & 15);
    if (a | b) & !full != 0 || (a | (a << 1) | (a >> 1)) & b != 0 {
        return 0;
    }
    count(full, a | b, ((a << 1) | b) << 1, ((a >> 1) | b) >> 1)
}

fn main() {
    let mut line = String::new();
    io::stdin().read_line(&mut line).unwrap();
    let n: u32 = line.trim().parse().unwrap();
    assert!((2..=13).contains(&n));
    let full = (1 << n) - 1;
    let total: u32 = (0..256u32).into_par_iter().map(|id| prefix(full, id)).sum();
    println!("{total}");
}
