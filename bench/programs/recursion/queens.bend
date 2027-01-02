import Base

def available(full: U32, cols: U32, l: U32, r: U32) -> U32:
  U32.and(full, U32.not(U32.or(cols, U32.or(l, r))))

# The remaining candidates shrink on a sibling call and the board
# loses a row on a child call. Fuel bounds both along any one path.
def count(fuel: Nat, +full: U32, +cols: U32, +l: U32, +r: U32, +free: U32, done: Bool, empty: Bool) -> U32:
  match fuel done empty:
    case 0n _ _:
      0
    case 1n+p True{} _:
      1
    case 1n+p False{} True{}:
      0
    case 1n++p False{} False{}:
      +bit = U32.and(free, U32.sub(0, free))
      +rest = U32.sub(free, bit)
      +c = U32.or(cols, bit)
      +ll = U32.shl(U32.or(l, bit))
      +rr = U32.shr(U32.or(r, bit))
      +next = available(full, c, ll, rr)
      a = count(p, full, c, ll, rr, next, U32.is_eq(c, full), U32.is_zero(next))
      b = count(p, full, cols, l, r, rest, False{}, U32.is_zero(rest))
      U32.add(a, b)

def seed(+full: U32, +cols: U32, +l: U32, +r: U32, outside: Bool, legal: Bool) -> U32:
  match outside legal:
    case True{} _:
      0
    case False{} False{}:
      0
    case False{} True{}:
      +free = available(full, cols, l, r)
      count(170n, full, cols, l, r, free, U32.is_eq(cols, full), U32.is_zero(free))

def prefix(+full: U32, slot: U32) -> U32:
  +id = U32.mod(U32.mul(slot, 137), 256)
  +a = U32.shln(1, U32.to_nat(U32.div(id, 16)))
  +b = U32.shln(1, U32.to_nat(U32.mod(id, 16)))
  +cols = U32.or(a, b)
  +l = U32.shl(a)
  +r = U32.shr(a)
  legal = U32.is_zero(U32.and(b, U32.or(a, U32.or(l, r))))
  seed(full, cols, U32.shl(U32.or(l, b)), U32.shr(U32.or(r, b)), U32.is_lt(full, cols), legal)

def split(+depth: Nat, +full: U32, +start: U32) -> U32:
  match depth:
    case 0n:
      prefix(full, start)
    case 1n+p:
      a b = split(p, full, start) split(p, full, U32.add(start, U32.shln(1, p)))
      U32.add(a, b)

def solve(n: Nat) -> U32:
  split(8n, U32.sub(U32.shln(1, n), 1), 0)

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
    IO.print(U32.show(solve!(U32.to_nat(U32.mod(input, 16)))))

def main() -> IO(Unit):
  do IO<Unit>:
    f : File <- IO.try(File, File.open("/dev/stdin", "r"))
    line : File & Result<&1, &1, U32 & String, String> <- File.read_line(f, 32)
    run_line(line)
