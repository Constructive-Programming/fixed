// 13 queens on several threads: 256 two-column prefixes, handed out by a counter.
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

const FULL: u32 = (1 << 13) - 1;

fn count(cols: u32, left: u32, right: u32) -> u32 {
    if cols == FULL {
        return 1;
    }
    let mut free = FULL & !(cols | left | right);
    let mut total = 0;
    while free != 0 {
        let bit = free & free.wrapping_neg();
        free &= free - 1;
        total += count(cols | bit, (left | bit) << 1, (right | bit) >> 1);
    }
    total
}

fn prefix(slot: u32) -> u32 {
    let id = (slot * 137) % 256;
    let (a, b) = (1 << (id >> 4), 1 << (id & 15));
    if (a | b) & !FULL != 0 || (a | (a << 1) | (a >> 1)) & b != 0 {
        return 0;
    }
    count(a | b, ((a << 1) | b) << 1, ((a >> 1) | b) >> 1)
}

fn main() {
    let threads: usize = std::env::var("THREADS").map_or(1, |s| s.parse().unwrap());
    let next = AtomicU32::new(0);
    let work = || {
        let mut total = 0;
        loop {
            let slot = next.fetch_add(1, Relaxed);
            if slot >= 256 {
                return total;
            }
            total += prefix(slot);
        }
    };
    let total: u32 = std::thread::scope(|s| {
        let helpers: Vec<_> = (1..threads).map(|_| s.spawn(work)).collect();
        work() + helpers.into_iter().map(|h| h.join().unwrap()).sum::<u32>()
    });
    println!("{total}");
}
