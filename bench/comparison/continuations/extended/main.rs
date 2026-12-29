use std::io;
use std::sync::Arc;

fn step(x: u32) -> u32 {
    (25173 * x + 13849) % 65521
}

fn fib(n: u32) -> u32 {
    if n < 2 {
        n
    } else {
        fib(n - 1) + fib(n - 2)
    }
}

// Each nonempty node consumes a key and opens two ordered child slots.
fn trees(keys: u32, slots: u32) -> u32 {
    if keys == 0 {
        return 1;
    }
    if slots == 0 {
        return 0;
    }
    trees(keys - 1, slots + 1) + trees(keys, slots - 1)
}

fn queens(rows: u32, cols: u32, left: u32, right: u32) -> u32 {
    if rows == 0 {
        return 1;
    }
    let mut total = 0;
    for i in 0..13 {
        let b = 1 << i;
        if (cols | left | right) & b == 0 {
            total += queens(rows - 1, cols + b, (left + b) * 2, (right + b) / 2);
        }
    }
    total
}

fn unwind(d: u32, x: u32) -> u32 {
    if d == 0 {
        step(x)
    } else {
        (step(unwind(d - 1, step(x))) + x) % 65521
    }
}

fn capture(log: u32, write: bool) -> u32 {
    let len = 1usize << log;
    let base = Arc::new((0..len).map(|i| step(i as u32 % 65521)).collect::<Vec<_>>());
    let mut total = 0;
    for k in 1..=4 {
        let mut branch = Arc::clone(&base);
        if write {
            Arc::make_mut(&mut branch)[len / 2 + k] = k as u32;
        }
        let hash = branch.iter().fold(k as u32, |h, v| (step(h) + v) % 65521);
        total += hash;
    }
    total
}

fn batch(mode: u32, x: u32, depth: u32) -> u32 {
    match mode {
        2 => (0..16).fold(x, |v, _| step(v)),
        3 => {
            let mut value = x;
            let mut sum = 0;
            for _ in 0..128 {
                sum = (sum + value) % 65521;
                value = step(value);
            }
            (sum + value) % 65521
        }
        4 => step(unwind(depth, x)),
        5 => (0..8).map(|i| step((x + i) % 65521)).sum::<u32>() % 65521,
        6 => (0..64).fold(x, |v, _| step((step(v) + 1) % 65521)),
        _ => unreachable!(),
    }
}

fn main() {
    let mut line = String::new();
    io::stdin().read_line(&mut line).unwrap();
    let input: u32 = line.trim().parse().unwrap();
    let (mode, n) = (input % 100, input / 100);
    let result = match mode {
        1 => fib(n),
        7 => trees(n, 1),
        8 => (n / 100..13)
            .step_by((n % 100) as usize)
            .map(|i| {
                let b = 1 << i;
                queens(12, b, b * 2, b / 2)
            })
            .sum(),
        9 | 10 => capture(n, mode == 10),
        _ => (0..if mode == 4 { 32768 } else { n })
            .fold(17, |x, i| (batch(mode, x, n) + i + 1) % 65521),
    };
    println!("{result}");
}
