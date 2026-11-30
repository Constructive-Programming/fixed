package fixed.backend

/** Programs over the sum of capabilities, built and run (`spec/type_system.md` §6.2). */
class CapabilitySumRunSuite extends munit.FunSuite, EmitHarness:

  test(
    "Rule 6.2: a type parameter's member is the one its bound names on a type with two of that name; a restated member's body serves both tables"
  ):
    val src = header + "cap Stack:\n    fn push(v: u8) -> Self\n    fn top -> u8\n" +
      "cap TaskQueue:\n    fn push(v: u8) -> Self\n    fn front -> u8\n" +
      "cap Base:\n    fn get -> u8\ncap Sub extends Base:\n    fn get -> u8\n" +
      "data Q:\n    Q(a: u8, b: u8)\n" +
      "Q satisfies Stack:\n    fn push(v: u8) = Q.Q(v, self.b)\n    fn top = self.a\n" +
      "Q satisfies TaskQueue:\n    fn push(v: u8) = Q.Q(self.a, v)\n    fn front = self.b\n" +
      "Q satisfies Sub:\n    fn get = self.a\n" +
      "fn viaStack(x: T is Stack) -> u8 = x.push(7).top\nfn viaQueue(x: T is TaskQueue) -> u8 = x.push(9).front\n" +
      "fn viaSub(x: T is Sub) -> u8 = x.get\nfn viaBase(x: T is Base) -> u8 = x.get\n" +
      "fn main() -> () with Console =\n    Console.printLine(viaStack(Q.Q(1, 2)).show())\n" +
      "    Console.printLine(viaQueue(Q.Q(1, 2)).show())\n    Console.printLine(viaSub(Q.Q(3, 2)).show())\n" +
      "    Console.printLine(viaBase(Q.Q(4, 2)).show())\n"
    check("capability_sum", src, "7\n9\n3\n4\n")

  test("Rule 6.2.e: qualified calls run the member they name, on a bound and on a concrete type"):
    val src = header + "cap Stack:\n    fn push(v: u8) -> Self\n    fn top -> u8\n" +
      "cap TaskQueue:\n    fn push(v: u8) -> Self\n    fn front -> u8\n" +
      "data Q:\n    Q(a: u8, b: u8)\n" +
      "Q satisfies Stack:\n    fn push(v: u8) = Q.Q(v, self.b)\n    fn top = self.a\n" +
      "Q satisfies TaskQueue:\n    fn push(v: u8) = Q.Q(self.a, v)\n    fn front = self.b\n" +
      "fn both(x: T is Stack + TaskQueue) -> (u8, u8) =\n" +
      "    (Stack.top(Stack.push(x, 7)), TaskQueue.front(TaskQueue.push(x, 9)))\n" +
      "fn main() -> () with Console =\n    let (a, b) = both(Q.Q(1, 2))\n    Console.printLine(a.show())\n" +
      "    Console.printLine(b.show())\n    Console.printLine(TaskQueue.front(TaskQueue.push(Q.Q(1, 2), 5)).show())\n"
    check("qualified_calls", src, "7\n9\n5\n")

  test("Rule 6.2.f: a member reached through an alias or a short form runs; an excluded one leaves the other"):
    val src = header + "cap Stack:\n    fn push(v: u8) -> Self\n    fn top -> u8\n    fn depth -> u8\n" +
      "cap TaskQueue:\n    fn push(v: u8) -> Self\n    fn front -> u8\n    fn depth -> u8\ncap One:\n    fn only -> u8\n" +
      "data Q:\n    Q(a: u8, b: u8)\n" +
      "Q satisfies Stack:\n    fn push(v: u8) = Q.Q(v, self.b)\n    fn top = self.a\n    fn depth = 1\n" +
      "Q satisfies TaskQueue:\n    fn push(v: u8) = Q.Q(self.a, v)\n    fn front = self.b\n    fn depth = 2\n" +
      "Q satisfies One:\n    fn only = 42\n" +
      "fn both(x: T is Stack + {TaskQueue push -> enqueue, -depth}) -> (u8, (u8, u8)) =\n" +
      "    (x.push(7).top, (x.enqueue(9).front, x.depth))\n" +
      "fn short(x: T is {One -> single}) -> u8 = x.single\n" +
      "fn main() -> () with Console =\n    let (a, (b, c)) = both(Q.Q(1, 2))\n    Console.printLine(a.show())\n" +
      "    Console.printLine(b.show())\n    Console.printLine(c.show())\n    Console.printLine(short(Q.Q(1, 2)).show())\n"
    check("blocks", src, "7\n9\n1\n42\n")

  test("Rule 6.2.f: a prelude member through an alias, and a body written under an extends block's name, run"):
    val src = header + "cap Sized:\n    fn size -> u8\ncap C extends {Sized size -> count}\ndata Q:\n    Q(n: u8)\n" +
      "Q satisfies C:\n    fn count = self.n\nfn counted(x: T is C) -> u8 = x.count\nfn sized(x: T is Sized) -> u8 = x.size\n" +
      "fn stripped(s: T is {Text trim -> strip}) -> T = s.strip\n" +
      "fn main() -> () with Console =\n    Console.printLine(counted(Q.Q(3)).show())\n" +
      "    Console.printLine(sized(Q.Q(4)).show())\n    Console.printLine(stripped(\"  a  \"))\n"
    check("extends_block", src, "3\n4\na\n")

  test("Rules 6.2.g, 6.2.c: a merged member runs, and a restated member with two equivalent bodies runs one"):
    val src = header + "cap Sized:\n    fn size -> u64\ncap Buffer:\n    fn size -> u64\n" +
      "cap Counted:\n    fn count -> u64\ncap Tally extends Counted:\n    fn count -> u64\n" +
      "data Ring:\n    Ring(n: u64)\n" +
      "Ring satisfies Sized:\n    fn size = self.n\nRing satisfies Buffer:\n    fn size = self.n\n    prop size == Sized.size\n" +
      "Ring satisfies Tally:\n    fn count = self.n\n    prop count == Counted.count\nRing satisfies Counted:\n    fn count = self.n\n" +
      "fn total(x: T is Sized + {Buffer size == Sized.size}) -> u64 = x.size\n" +
      "fn tally(x: T is Tally) -> u64 = x.count\n" +
      "fn main() -> () with Console =\n    Console.printLine(total(Ring.Ring(7)).show())\n" +
      "    Console.printLine(tally(Ring.Ring(5)).show())\n"
    check("merge", src, "7\n5\n")
