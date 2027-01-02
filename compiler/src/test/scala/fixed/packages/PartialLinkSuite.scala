package fixed.packages

/** A release link that compiles a program as one, but for the functions that it cannot compile: those it calls as their
  * packages compiled them (`spec/compilation_model.md` Rules CM7.3, CM8.7).
  */
class PartialLinkSuite extends fixed.SlowTests, LinkedPackages:

  private val lists = """pub fn upto(n: u64) -> List of u64 =
    List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i + 1)))

"""

  /** A thousand numbers that one package makes and another adds: 1,000 cells where that does not fuse. */
  private val added = "upto(1000).fold(0, (a, x) -> a.wrappingAdd(x))"

  /** Beside `added`, the program calls `what` of a library by `call`. */
  private def program(
      what: String,
      lib: String,
      names: String,
      call: String,
      out: String,
      app: String = "",
      fuses: Boolean = true
  ): Unit =
    dir.test(s"Rule CM8.7: $what ${
        if fuses then "stays as compiled, and the rest is one program"
        else "leaves every package as compiled"
      }"): at =>
      compile(at, "lib", s"use std.io.Console\n\n$lists$lib")()
      val main =
        s"fn main() -> () with Console + Diverge =\n    Console.printLine($added.show())\n    Console.printLine($call)\n"
      compile(at, "app", s"use lib.{upto, $names}\nuse std.io.Console\n\n$app$main", List("lib"))()
      val (got, counts) = ran(at, List("app", "lib"))
      val (same, before) = ran(at, List("app", "lib"), "--dev")
      assertEquals((got, same), (s"499500\n$out\n", s"499500\n$out\n"))
      val saved = before("allocs") + before("frame_allocs") - counts("allocs") - counts("frame_allocs")
      assertEquals(saved >= 1000, fuses, s"$saved cells fewer")

  program("a `fip fn`", "pub fip fn same(x: u64) -> u64 = x\n", "same", "same(7).show()", "7")
  program(
    "what calls a private `fip fn`",
    "fip fn same(x: u64) -> u64 = x\n\nfn twice(x: u64) -> u64 = same(x).wrappingAdd(same(x))\n\n" +
      "pub fn four(x: u64) -> u64 = twice(twice(x))\n",
    "four",
    "four(7).show()",
    "28"
  )
  private val lanes = "rec fn count(n: u64, a: u64) -> u64 = if n == 0: a else: count(n - 1, a.wrappingAdd(n))\n\n" +
    "pub fn both(n: u64) -> u64 =\n    let (a, b) = par (count(n, 0), count(n, 1))\n    a.wrappingAdd(b)\n"
  program("a function with lanes", lanes, "both", "both(10).show()", "111")
  program(
    "a generic function that gets a function and a value of the program",
    "fip fn same(x: u64) -> u64 = x\n\n" +
      "pub fn applied(x: A, f: (A, u64) -> B) -> B = f(x, same(2))\n",
    "applied",
    "applied(\"a\", (s, n) -> s.concat(n.show())).concat(applied(3, (k, n) -> k.wrappingAdd(n)).show())",
    "a25"
  )
  program(
    "a function with a table of the program",
    "fip fn same(x: u64) -> u64 = x\n\npub cap Named:\n    fn named -> String\n\n" +
      "pub fn told(x: is Named) -> String = x.named().concat(same(2).show())\n",
    "told, Named",
    "told(Dog.Dog(5))",
    "dog 5: 2",
    app = "data Dog:\n    Dog(age: u64)\n\nDog satisfies Named:\n" +
      "    fn named -> String = match self:\n        Dog.Dog(n) => \"dog \".concat(n.show()).concat(\": \")\n\n"
  )
  program(
    "a function that aborts to a handler of the program",
    "fip fn same(x: u8) -> u8 = x\n\npub fn grown(x: u8) -> u8 with Overflow = same(x) + 100\n",
    "grown",
    "safe(1).show().concat(\" \").concat(safe(200).show())",
    "101 0",
    app = "fn safe(x: u8) -> u8 =\n    handle grown(x):\n        Overflow.overflow() => 0\n        return(n) => n\n\n"
  )
  program(
    "a function that runs one of the program which aborts",
    "fip fn same(x: u64) -> u64 = x\n\npub fn twice(f: u64 -> u64 with E) -> u64 with E =\n" +
      "    let a = f(same(1))\n    let b = f(same(2))\n    a.wrappingAdd(b)\n",
    "twice",
    "stopped().show()",
    "5",
    app = "effect Stop:\n    fn stop(at: u64) -> !\n\n" +
      "fn stopped() -> u64 =\n    handle twice((x) -> if x == 1: Stop.stop(5) else: unreachable):\n" +
      "        Stop.stop(at) => at\n        return(x) => x\n\n"
  )
  program(
    "a function that gives a function, and data of a type of the program,",
    "fip fn same(x: u64) -> u64 = x\n\npub data Two of A:\n    Two(first: A, next: List of A, run: A -> A)\n\n" +
      "pub fn made(a: A, b: A) -> Two of A = Two.Two(a, List.Cons(b, List.Cons(a, List.Nil)), (x) -> if same(1) == 1: x else: a)\n",
    "made, Two",
    "shown(made(Spot.Spot(1, \"x\"), Spot.Spot(2, \"y\")))",
    "1x 2y1x 3z",
    app = "data Spot:\n    Spot(at: u64, name: String)\n\n" +
      "fn text(s: Spot) -> String = match s:\n    Spot.Spot(n, t) => n.show().concat(t)\n\n" +
      "fn shown(t: Two of Spot) -> String = match t:\n    Two.Two(a, xs, f) =>\n" +
      "        text(a).concat(\" \").concat(xs.fold(\"\", (s, x) -> s.concat(text(x)))).concat(\" \")" +
      ".concat(text(f(Spot.Spot(3, \"z\"))))\n\n"
  )
  program(
    "a function that performs an operation handled in the program",
    "pub effect Ask:\n    linear fn ask(n: u64) -> u64\n\nfip fn same(x: u64) -> u64 = x\n\n" +
      "pub fn asked(n: u64) -> u64 with Ask = Ask.ask(same(n)).wrappingAdd(Ask.ask(1))\n",
    "asked, Ask",
    "told(5).show()",
    "60",
    app = "fn told(k: u64) -> u64 =\n    handle asked(k):\n        Ask.ask(n) => resume(n.wrappingMul(10))\n" +
      "        return(x) => x\n\n"
  )
  program(
    "a handler that captures",
    "effect Ask:\n    multishot fn ask() -> u64\n\nfn asked() -> u64 with Ask = Ask.ask().wrappingAdd(Ask.ask())\n\n" +
      "pub fn all() -> u64 =\n    handle asked():\n        Ask.ask() => resume(1).wrappingAdd(resume(2))\n" +
      "        return(x) => x\n",
    "all",
    "all().show()",
    "12",
    fuses = false
  )
  program(
    "what prints a value of the program by its witness",
    "pub fn seen(x: A) -> A = inspect(x)\n",
    "seen",
    "seen(4).show()",
    "4",
    fuses = false
  )

  dir.test("Rule CM8.7: a function of the program's own package stays as compiled, and calls a third package"): at =>
    compile(at, "base", s"$lists$lanes")()
    compile(
      at,
      "mid",
      "use base.{both}\n\nfip fn same(x: u64) -> u64 = x\n\n" +
        "pub fn more(n: u64) -> u64 = both(same(n)).wrappingAdd(1)\n",
      List("base")
    )()
    compile(
      at,
      "app",
      "use base.{upto}\nuse mid.{more}\nuse std.io.Console\n\nfip fn same(x: u64) -> u64 = x\n\n" +
        "pub fn mine(n: u64) -> u64 = more(same(n))\n\n" +
        s"fn main() -> () with Console =\n    Console.printLine($added.show())\n" +
        "    Console.printLine(mine(10).show())\n",
      List("base", "mid")
    )()
    for order <- List(List("app", "mid", "base"), List("base", "mid", "app")) do
      val (out, counts) = ran(at, order)
      assertEquals(out, "499500\n112\n")
      assert(counts("allocs") + counts("frame_allocs") < 100, counts.toString)
