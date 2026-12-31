import Base

def one(filled: Bool) -> U32:
  match filled:
    case True{}:
      1
    case False{}:
      0

# `n` weights from `w` on; `over` when the last one taken was more than what was left.
def ways(n: Nat, +w: U32, +left: U32, over: Bool) -> U32:
  match n over:
    case 0n True{}:
      0
    case 0n False{}:
      one(U32.is_zero(left))
    case 1n+p True{}:
      0
    case 1n++p False{}:
      +next = U32.add(w, 1)
      a = ways(p, next, U32.sub(left, w), U32.is_lt(left, w))
      b = ways(p, next, left, False{})
      U32.add(a, b)

def solve(+n: U32) -> U32:
  ways(U32.to_nat(n), 1, U32.div(U32.mul(n, U32.add(n, 1)), 4), False{})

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
    IO.print(U32.show(solve(value(U32.read(String.trim_end(line))))))

def main() -> IO(Unit):
  do IO<Unit>:
    f : File <- IO.try(File, File.open("/dev/stdin", "r"))
    line : File & Result<&1, &1, U32 & String, String> <- File.read_line(f, 32)
    run_line(line)
