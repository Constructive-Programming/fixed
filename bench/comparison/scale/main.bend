import Base

def step(x: U32) -> U32:
  U32.mod(U32.add(U32.mul(x, 25173), 13849), 65521)

def recurrence(n: Nat, x: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      recurrence(p, step(x))

def gcd(fuel: Nat, a: U32, +b: U32, done: Bool) -> U32:
  match fuel done:
    case 0n _:
      a
    case 1n+p True{}:
      a
    case 1n+p False{}:
      +r = U32.mod(a, b)
      gcd(p, b, r, U32.is_zero(r))

def pairs(n: Nat, +x: U32, total: U32) -> U32:
  match n:
    case 0n:
      total
    case 1n+p:
      +y = step(x)
      g = gcd(32n, x, y, U32.is_zero(y))
      pairs(p, y, U32.mod(U32.add(total, g), 1000000007))

def value(m: Maybe<&2, U32>) -> U32:
  match m:
    case Some{v}:
      v
    case None{}:
      0

def decimal(n: Nat, x: U32, total: U32) -> U32:
  match n:
    case 0n:
      total
    case 1n+p:
      +y = step(x)
      v = value(U32.read("1" ++ U32.show(y)))
      decimal(p, y, U32.mod(U32.add(total, v), 1000000007))

def kernel(n: Nat, one: Bool, two: Bool) -> U32:
  match one two:
    case True{} _:
      recurrence(n, 17)
    case False{} True{}:
      pairs(n, 17, 0)
    case False{} False{}:
      decimal(n, 17, 0)

def run_line(pair: File & Result<&1, &1, U32 & String, String>) -> IO(Unit):
  (f, r) = pair
  do IO<Unit>:
    File.close(f)
    line : String <- IO.pass(String, r)
    +input : U32 = value(U32.read(String.trim_end(line)))
    +mode : U32 = U32.mod(input, 10)
    n : Nat = U32.to_nat(U32.div(input, 10))
    IO.print(U32.show(kernel(n, U32.is_eq(mode, 1), U32.is_eq(mode, 2))))

def main() -> IO(Unit):
  do IO<Unit>:
    f : File <- IO.try(File, File.open("/dev/stdin", "r"))
    line : File & Result<&1, &1, U32 & String, String> <- File.read_line(f, 32)
    run_line(line)
