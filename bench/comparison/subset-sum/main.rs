use std::io;

fn ways(weights: &[u64], left: u64) -> u64 {
    match weights {
        [] => (left == 0) as u64,
        [w, rest @ ..] if *w > left => ways(rest, left),
        [w, rest @ ..] => ways(rest, left - w) + ways(rest, left),
    }
}

fn main() {
    let mut line = String::new();
    io::stdin().read_line(&mut line).unwrap();
    let n: u64 = line.trim().parse().unwrap();
    let weights: Vec<u64> = (1..=n).collect();
    println!("{}", ways(&weights, n * (n + 1) / 4));
}
