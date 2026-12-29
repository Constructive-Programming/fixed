import std;
import os;

fn main() {
    print("What is your name?");
    var name: u8[>..] = [];
    if !read_line(name) { return; }
    print("Hello, ", name, "!\n");
    print("First 20 Fibonacci numbers:");
    var a = 0;
    var b = 1;
    for i in 0..20 {
        print("fib(", i, ") = ", a);
        let next = a + b;
        a = b;
        b = next;
    }
}
