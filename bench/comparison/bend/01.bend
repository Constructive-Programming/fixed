import Base

def fib(left: Nat, +i: U32, +a: U32, +b: U32) -> IO(Unit):
  match left:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+n:
      do IO<Unit>:
        IO.print("fib(" ++ U32.show(i) ++ ") = " ++ U32.show(a))
        fib(n, (i + 1 : U32), b, (a + b : U32))

def greet(pair: File & Result<&1, &1, U32 & String, String>) -> IO(Unit):
  (f, r) = pair
  do IO<Unit>:
    File.close(f)
    name : String <- IO.pass(String, r)
    IO.print("Hello, " ++ String.trim_end(name) ++ "!\n")
    IO.print("First 20 Fibonacci numbers:")
    fib(20n, 0, 0, 1)

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("What is your name?")
    f : File <- IO.try(File, File.open("/dev/stdin", "r"))
    line : File & Result<&1, &1, U32 & String, String> <- File.read_line(f, 65536)
    greet(line)
