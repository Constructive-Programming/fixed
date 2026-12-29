import std;

fn compute(input: u8[:]) -> u64, bool {
    let n, ok = parse_uint(input);
    if !ok { return 0, false; }
    return n * 2 / 3, true;
}

fn main() {
    let result, ok = compute("42");
    if ok { print("Result: ", result); }
    else { print("Error: invalid integer"); }
}
