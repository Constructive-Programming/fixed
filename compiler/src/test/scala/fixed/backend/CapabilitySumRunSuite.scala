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
