import Base

def step(x: U32) -> U32:
  U32.mod(U32.add(U32.mul(x, 25173), 13849), 65521)

def recurrence(n: Nat, x: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      recurrence(p, step(x))

def fib(n: Nat) -> U32:
  match n:
    case 0n:
      0
    case 1n:
      1
    case 2n++p:
      U32.add(fib(p), fib(1n+p))

def trees(fuel: Nat, +keys: U32, +slots: U32, empty: Bool, full: Bool) -> U32:
  match fuel empty full:
    case 0n _ _:
      0
    case 1n+p True{} _:
      1
    case 1n+p False{} True{}:
      0
    case 1n++p False{} False{}:
      +k = U32.sub(keys, 1)
      +s = U32.sub(slots, 1)
      a = trees(p, k, U32.inc(slots), U32.is_zero(k), False{})
      b = trees(p, keys, s, False{}, U32.is_zero(s))
      U32.add(a, b)

def free(c: U32, l: U32, r: U32, b: U32) -> Bool:
  U32.is_zero(U32.and(b, U32.or(c, U32.or(l, r))))

def queens(fuel: Nat, +rows: U32, +c: U32, +l: U32, +r: U32, +b: U32, done: Bool, end: Bool, ok: Bool) -> U32:
  match fuel done end ok:
    case 0n _ _ _:
      0
    case 1n+p True{} _ _:
      1
    case 1n+p False{} True{} _:
      0
    case 1n+p False{} False{} False{}:
      +j = U32.shl(b)
      queens(p, rows, c, l, r, j, False{}, U32.is_eq(j, 8192), free(c, l, r, j))
    case 1n++p False{} False{} True{}:
      +j = U32.shl(b)
      +cc = U32.add(c, b)
      +ll = U32.shl(U32.add(l, b))
      +rr = U32.shr(U32.add(r, b))
      +rest = U32.sub(rows, 1)
      a = queens(p, rest, cc, ll, rr, 1, U32.is_zero(rest), False{}, free(cc, ll, rr, 1))
      z = queens(p, rows, c, l, r, j, False{}, U32.is_eq(j, 8192), free(c, l, r, j))
      U32.add(a, z)

def column(+i: Nat, take: Bool) -> U32:
  match take:
    case False{}:
      0
    case True{}:
      +b = U32.shln(1, i)
      +l = U32.shl(b)
      +r = U32.shr(b)
      queens(170n, 12, b, l, r, 1, False{}, False{}, free(b, l, r, 1))

def shard(n: Nat, +start: U32, +stride: U32) -> U32:
  match n:
    case 0n:
      0
    case 1n++p:
      take = U32.is_eq(U32.mod(U32.from_nat(p), stride), start)
      U32.add(column(p, take), shard(p, start, stride))

def emit(n: Nat, +x: U32, acc: U32) -> U32:
  match n:
    case 0n:
      U32.mod(U32.add(x, acc), 65521)
    case 1n+p:
      emit(p, step(x), U32.mod(U32.add(acc, x), 65521))

def repeat8(n: Nat, +x: U32) -> U32:
  match n:
    case 0n:
      0
    case 1n++p:
      y = step(U32.mod(U32.add(x, U32.from_nat(p)), 65521))
      U32.add(y, repeat8(p, x))

def nested(n: Nat, x: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      nested(p, step(U32.mod(U32.inc(step(x)), 65521)))

def unwind(depth: Nat, +x: U32) -> U32:
  match depth:
    case 0n:
      step(x)
    case 1n+p:
      y = unwind(p, step(x))
      U32.mod(U32.add(step(y), x), 65521)

def batch(mode: Nat, depth: Nat, x: U32) -> U32:
  match mode:
    case 0n:
      x
    case 1n:
      x
    case 2n:
      recurrence(16n, x)
    case 3n:
      emit(128n, x, 0)
    case 4n:
      step(unwind(depth, x))
    case 5n:
      U32.mod(repeat8(8n, x), 65521)
    case 6n+p:
      nested(64n, x)

def loop(n: Nat, +mode: Nat, +depth: Nat, x: U32, +i: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      y = batch(mode, depth, x)
      loop(p, mode, depth, U32.mod(U32.add(y, i), 65521), U32.inc(i))

def fill(n: Nat, a: Array<U32>, +i: U32) -> Array<U32>:
  match n:
    case 0n:
      a
    case 1n+p:
      fill(p, Array.set(U32, a, i, step(U32.mod(i, 65521))), U32.inc(i))

def absorb(pair: Array<U32> & U32, h: U32) -> Array<U32> & U32:
  (a, v) = pair
  (a, U32.mod(U32.add(step(h), v), 65521))

def scan(n: Nat, pair: Array<U32> & U32, +i: U32) -> Array<U32> & U32:
  match n:
    case 0n:
      pair
    case 1n+p:
      (a, h) = pair
      scan(p, absorb(Array.get(U32, a, i), h), U32.inc(i))

def read_hash(pair: Array<U32> & U32) -> U32:
  (a, h) = pair
  h

def plus(pair: Array<U32> & U32, total: U32) -> Array<U32> & U32:
  (a, h) = pair
  (a, U32.add(h, total))

def updated(pair: Array<U32> & Array<U32>, +len: U32, +k: U32) -> Array<U32> & U32:
  (base, a) = pair
  b = Array.set(U32, a, U32.add(U32.shr(len), k), k)
  h = scan(U32.to_nat(len), (b, k), 0)
  (base, read_hash(h))

def branch(write: Bool, a: Array<U32>, len: U32, k: U32) -> Array<U32> & U32:
  match write:
    case True{}:
      updated(Array.clone(U32, a), len, k)
    case False{}:
      scan(U32.to_nat(len), (a, k), 0)

def add_branch(pair: Array<U32> & U32, +write: Bool, len: U32, k: U32, total: U32) -> Array<U32> & U32:
  (a, h) = pair
  plus(branch(write, a, len, k), U32.add(total, h))

def capture(+d: Nat, +write: Bool) -> U32:
  +len = U32.shln(1, d)
  a = fill(U32.to_nat(len), Array.new(U32, d, 0), 0)
  b = branch(write, a, len, 1)
  c = add_branch(b, write, len, 2, 0)
  e = add_branch(c, write, len, 3, 0)
  read_hash(add_branch(e, write, len, 4, 0))

def run(mode: Nat, +n: U32) -> U32:
  match mode:
    case 0n:
      0
    case 1n:
      fib(U32.to_nat(n))
    case 2n:
      loop(U32.to_nat(n), 2n, 0n, 17, 1)
    case 3n:
      loop(U32.to_nat(n), 3n, 0n, 17, 1)
    case 4n:
      loop(32768n, 4n, U32.to_nat(n), 17, 1)
    case 5n:
      loop(U32.to_nat(n), 5n, 0n, 17, 1)
    case 6n:
      loop(U32.to_nat(n), 6n, 0n, 17, 1)
    case 7n:
      trees(34n, n, 1, U32.is_zero(n), False{})
    case 8n:
      shard(13n, U32.div(n, 100), U32.mod(n, 100))
    case 9n:
      capture(U32.to_nat(n), False{})
    case 10n+p:
      capture(U32.to_nat(n), True{})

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
    IO.print(U32.show(run(U32.to_nat(U32.mod(input, 100)), U32.div(input, 100))))

def main() -> IO(Unit):
  do IO<Unit>:
    f : File <- IO.try(File, File.open("/dev/stdin", "r"))
    line : File & Result<&1, &1, U32 & String, String> <- File.read_line(f, 32)
    run_line(line)
