use std::io;

fn main() -> io::Result<()> {
    println!("What is your name?");
    let mut name = String::new();
    io::stdin().read_line(&mut name)?;
    println!("Hello, {}!\n", name.trim_end_matches(['\r', '\n']));
    println!("First 20 Fibonacci numbers:");
    let (mut a, mut b) = (0u64, 1);
    for i in 0..20 {
        println!("fib({i}) = {a}");
        (a, b) = (b, a + b);
    }
    Ok(())
}
