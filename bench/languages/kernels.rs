use std::io;

fn step(x: u32) -> u32 {
    (x * 25173 + 13849) % 65521
}

fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn main() {
    let mut line = String::new();
    io::stdin().read_line(&mut line).unwrap();
    let input: u32 = line.trim().parse().unwrap();
    let n = input / 10;
    let mut x = 17;
    let mut total = 0;
    match input % 10 {
        1 => {
            for _ in 0..n {
                x = step(x);
            }
            total = x;
        }
        2 => {
            for _ in 0..n {
                let y = step(x);
                total = (total + gcd(x, y)) % 1000000007;
                x = y;
            }
        }
        _ => {
            for _ in 0..n {
                x = step(x);
                let v = format!("1{x}").parse::<u32>().unwrap_or(0);
                total = (total + v) % 1000000007;
            }
        }
    }
    println!("{total}");
}
