use std::{io, iter, rc::Rc};

fn step(x: u32) -> u32 {
    (25173 * x + 13849) % 65521
}

fn descend(depth: u32, x: u32) -> Result<u32, u32> {
    if depth == 0 {
        return Err(x);
    }
    Ok(step(descend(depth - 1, step(x))?))
}

fn generator(seed: u32) -> u32 {
    iter::successors(Some(seed), |&x| Some(step(x)))
        .take(129)
        .fold(0, |sum, x| (sum + x) % 65521)
}

fn capture(log: u32, write: bool) -> u32 {
    let len = 1usize << log;
    let base = Rc::new((0..len).map(|i| step(i as u32 % 65521)).collect::<Vec<_>>());
    (1..=4)
        .map(|k| {
            let mut branch = Rc::clone(&base);
            if write {
                Rc::make_mut(&mut branch)[len / 2 + k] = k as u32;
            }
            branch.iter().fold(k as u32, |h, v| (step(h) + v) % 65521)
        })
        .sum()
}

fn main() {
    let mut line = String::new();
    io::stdin().read_line(&mut line).unwrap();
    let input: u32 = line.trim().parse().unwrap();
    let (mode, n) = (input % 100, input / 100);
    let result = match mode {
        2 => (0..n).fold(17, |x, i| {
            (descend(16, x).unwrap_or_else(|v| v) + i + 1) % 65521
        }),
        3 => (0..n).fold(17, |x, i| (generator(x) + i + 1) % 65521),
        9 | 10 => capture(n, mode == 10),
        _ => unreachable!(),
    };
    println!("{result}");
}
