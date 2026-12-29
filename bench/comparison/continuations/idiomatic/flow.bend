import Base

def step(x: U32) -> U32:
  U32.mod(U32.add(U32.mul(x, 25173), 13849), 65521)

def after(r: Result<&1, &1, U32, U32>) -> Result<&1, &1, U32, U32>:
  match r:
    case Fail{x}:
      Fail{x}
    case Done{x}:
      Done{step(x)}

def descend(n: Nat, x: U32) -> Result<&1, &1, U32, U32>:
  match n:
    case 0n:
      Fail{x}
    case 1n+p:
      after(descend(p, step(x)))

def finish(r: Result<&1, &1, U32, U32>) -> U32:
  match r:
    case Fail{x}:
      x
    case Done{x}:
      x

def loop(n: Nat, x: U32, +i: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      y = finish(descend(16n, x))
      loop(p, U32.mod(U32.add(y, i), 65521), U32.inc(i))

def value(m: Maybe<&2, U32>) -> U32:
  match m:
    case Some{v}:
      v
    case None{}:
      0

def run_line(pair: File & Result<&1, &1, U32 & String, String>) -> IO(Unit):
  (f, r) = pair
  do IO<Unit>:
    File.close(f)
    line : String <- IO.pass(String, r)
    +input : U32 = value(U32.read(String.trim_end(line)))
    IO.print(U32.show(loop(U32.to_nat(U32.div(input, 100)), 17, 1)))

def main() -> IO(Unit):
  do IO<Unit>:
    f : File <- IO.try(File, File.open("/dev/stdin", "r"))
    line : File & Result<&1, &1, U32 & String, String> <- File.read_line(f, 32)
    run_line(line)
