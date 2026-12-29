fn compute(input: &str) -> Result<u64, std::num::ParseIntError> {
    Ok(input.parse::<u64>()? * 2 / 3)
}

fn main() {
    match compute("42") {
        Ok(v) => println!("Result: {v}"),
        Err(e) => println!("Error: {e}"),
    }
}
