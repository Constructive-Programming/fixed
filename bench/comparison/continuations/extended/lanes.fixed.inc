// Alternate main for direct.fixed and effects.fixed. Each column has
// its own handler in the effectful program. A par call accepts 2–8 lanes.
fn sum6(a: u32, b: u32, c: u32, d: u32, e: u32, f: u32) -> u32 with Overflow =
    a + b + c + d + e + f

fn sum7(a: u32, b: u32, c: u32, d: u32, e: u32, f: u32, g: u32) -> u32 with Overflow =
    a + b + c + d + e + f + g

fn evenColumns() -> u32 with Arithmetic =
    par sum7(column(1), column(4), column(16), column(64), column(256), column(1024), column(4096))

fn oddColumns() -> u32 with Arithmetic =
    par sum6(column(2), column(8), column(32), column(128), column(512), column(2048))

fn combine(a: u32, b: u32) -> u32 with Overflow = a + b

fn main() -> () with Console + Arithmetic =
    let count = par combine(evenColumns(), oddColumns())
    Console.printLine(count.show())
