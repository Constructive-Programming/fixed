use std::io;

fn step(x: u32) -> u32 { (25173 * x + 13849) % 65521 }

fn unwind(depth: u32, x: u32) -> u32 {
    if depth == 0 { return step(x); }
    (step(unwind(depth - 1, step(x))) + x) % 65521
}

fn replay(depth: u32, x: u32) -> (u32, u32) {
    if depth == 0 { return (x, (x + 1) % 65521); }
    let (a, b) = replay(depth - 1, step(x));
    ((step(a) + x) % 65521, (step(b) + x) % 65521)
}

fn search(depth: u32, x: u32, prune: bool) -> u32 {
    if depth == 0 { return x; }
    if prune && x % 7 == 0 { return 0; }
    let y = step(x);
    let a = search(depth - 1, y, prune);
    let b = search(depth - 1, (y + 1) % 65521, prune);
    (a + b) % 65521
}

fn main() {
    let mut line = String::new();
    io::stdin().read_line(&mut line).unwrap();
    let input: u32 = line.trim().parse().unwrap();
    let mut x = 17;
    for i in 0..input / 10 {
        x = match input % 10 {
            1 => (0..256).fold(x, |v, _| step(v)),
            2 => step(unwind(64, x)),
            5 => {
                let (a, b) = replay(128, x);
                (a + 3 * b) % 65521
            }
            mode => search(12, x, mode == 4),
        };
        x = (x + i + 1) % 65521;
    }
    println!("{x}");
}
