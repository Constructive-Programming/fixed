import Base

# The Benchmarks Game's binary trees, as trees.fixed: one tree of depth 18,
# one of depth 17 that lives through the run, and many short-lived ones.

type Tree is Data:
  Leaf{}
  Branch{l: Tree, r: Tree}

def make(+depth: Nat) -> Tree:
  match depth:
    case 0n:
      Leaf{}
    case 1n+p:
      Branch{make(p), make(p)}

def check(t: Tree) -> U32:
  match t:
    case Leaf{}:
      1
    case Branch{l, r}:
      a = check(l)
      b = check(r)
      (1 + a + b : U32)

def repeat(n: Nat, +depth: Nat, +total: U32) -> U32:
  match n:
    case 0n:
      total
    case 1n+p:
      repeat(p, depth, (total + check(make(depth)) : U32))

# n levels from depth d, 2^e trees at the first and a quarter of that at each next one.
def levels(n: Nat, +d: Nat, +e: Nat) -> IO(Unit):
  match n:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+p:
      +count = U32.shln(1, e)
      do IO<Unit>:
        IO.print(U32.show(count))
        IO.print(U32.show(U32.from_nat(d)))
        IO.print(U32.show(repeat(U32.to_nat(count), d, 0)))
        levels(p, Nat.add(d, 2n), Nat.sub(e, 2n))

def run(kept: Tree) -> IO(Unit):
  do IO<Unit>:
    levels(7n, 4n, 17n)
    IO.print(U32.show(check(kept)))

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print(U32.show(check(make(18n))))
    run(make(17n))
