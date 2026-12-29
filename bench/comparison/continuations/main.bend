import Base

def step(x: U32) -> U32:
  U32.mod(U32.add(U32.mul(x, 25173), 13849), 65521)

def recurrence(n: Nat, x: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      recurrence(p, step(x))

def unwind(depth: Nat, +x: U32) -> U32:
  match depth:
    case 0n:
      step(x)
    case 1n+p:
      y = unwind(p, step(x))
      U32.mod(U32.add(step(y), x), 65521)

def stop(prune: Bool, x: U32) -> Bool:
  match prune:
    case True{}:
      U32.is_zero(U32.mod(x, 7))
    case False{}:
      False{}

def search(depth: Nat, x: U32, +prune: Bool, skip: Bool) -> U32:
  match depth skip:
    case 0n _:
      x
    case 1n+p True{}:
      0
    case 1n++p False{}:
      +y = step(x)
      +z = U32.mod(U32.add(y, 1), 65521)
      a = search(p, y, prune, stop(prune, y))
      b = search(p, z, prune, stop(prune, z))
      U32.mod(U32.add(a, b), 65521)

def restore(pair: U32 & U32, +x: U32) -> U32 & U32:
  (a, b) = pair
  (U32.mod(U32.add(step(a), x), 65521), U32.mod(U32.add(step(b), x), 65521))

def replay(depth: Nat, +x: U32) -> U32 & U32:
  match depth:
    case 0n:
      (x, U32.mod(U32.add(x, 1), 65521))
    case 1n+p:
      restore(replay(p, step(x)), x)

def combine(pair: U32 & U32) -> U32:
  (a, b) = pair
  U32.mod(U32.add(a, U32.mul(3, b)), 65521)

def batch(+x: U32, one: Bool, two: Bool, +prune: Bool, five: Bool) -> U32:
  match one two five:
    case True{} _ _:
      recurrence(256n, x)
    case False{} True{} _:
      step(unwind(64n, x))
    case False{} False{} True{}:
      combine(replay(128n, x))
    case False{} False{} False{}:
      search(12n, x, prune, stop(prune, x))

def loop(n: Nat, x: U32, +mode: U32, +i: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      loop(p, U32.mod(U32.add(batch(x, U32.is_eq(mode, 1), U32.is_eq(mode, 2), U32.is_eq(mode, 4), U32.is_eq(mode, 5)), i), 65521), mode, U32.add(i, 1))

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
    +mode : U32 = U32.mod(input, 10)
    n : Nat = U32.to_nat(U32.div(input, 10))
    IO.print(U32.show(loop(n, 17, mode, 1)))

def main() -> IO(Unit):
  do IO<Unit>:
    f : File <- IO.try(File, File.open("/dev/stdin", "r"))
    line : File & Result<&1, &1, U32 & String, String> <- File.read_line(f, 32)
    run_line(line)
