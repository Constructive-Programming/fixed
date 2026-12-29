import Base

# Binary trees: build many short-lived complete trees, measure each twice, drop it.

type Tree is Data:
  Leaf{}
  Branch{l: Tree, r: Tree}

def make(depth: Nat) -> Tree:
  match depth:
    case 0n:
      Leaf{}
    case 1n++p:
      Branch{make(p), make(p)}

def check(t: Tree) -> U32:
  match t:
    case Leaf{}:
      1
    case Branch{l, r}:
      U32.add(1, U32.add(check(l), check(r)))

def height(t: Tree) -> U32:
  match t:
    case Leaf{}:
      0
    case Branch{l, r}:
      U32.inc(U32.max(height(l), height(r)))

def measure(+t: Tree) -> U32:
  U32.add(check(t), height(t))

def repeat(n: Nat, +depth: Nat, total: U32) -> U32:
  match n:
    case 0n:
      total
    case 1n+p:
      repeat(p, depth, U32.add(total, measure(make(depth))))

def level(+n: U32, +depth: U32) -> IO(Unit):
  do IO<Unit>:
    IO.print(U32.show(n))
    IO.print(U32.show(depth))
    IO.print(U32.show(repeat(U32.to_nat(n), U32.to_nat(depth), 0)))

def finish(retained: Tree) -> IO(Unit):
  do IO<Unit>:
    IO.print(U32.show(measure(make(18n))))
    level(131072, 4)
    level(32768, 6)
    level(8192, 8)
    level(2048, 10)
    level(512, 12)
    level(128, 14)
    level(32, 16)
    IO.print(U32.show(measure(retained)))

def main() -> IO(Unit):
  finish(make(17n))
