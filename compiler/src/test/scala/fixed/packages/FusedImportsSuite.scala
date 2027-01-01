package fixed.packages

import java.nio.file.Files

/** `fixed compile --fuse-imports` (`spec/compilation_model.md` Rule CM7.3.a): a package with copies of the functions of
  * another by which a list fuses. [[FusedListsSuite]] has the forms; here are the programs that a release link does not
  * compile as one, which packages a copy may come from, and when a copy is stale.
  */
class FusedImportsSuite extends fixed.SlowTests, LinkedPackages:

  private val lib = """use std.io.Console

fn counted(n: u64, by: u64) -> List of u64 =
    List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i.wrappingMul(by), build(i + 1)))

pub fn upto(n: u64) -> List of u64 = counted(n, 1)

pub fn sumBy(xs: List of A, f: A -> u64 with E) -> u64 with E =
    xs.fold(0, (a, x) -> a.wrappingMul(3).wrappingAdd(f(x)))

pub fn sum(xs: List of u64) -> u64 = xs.fold(0, (a, x) -> a.wrappingMul(3).wrappingAdd(x))

pub fn other(n: u64) -> u64 = n.wrappingAdd(1)
"""

  private val uses = "use lib.{other, sum, sumBy, upto}\nuse std.io.Console\n"
  private val flag = List("--fuse-imports")

  private def cells(r: (String, Map[String, Long])): Long = r._2("allocs") + r._2("frame_allocs")

  /** A program that prints `out` and builds 100 cells less where it has copies, however it is linked; or only in a link
    * for development, where a release link `joins` the packages.
    */
  private def fuses(what: String, out: String, app: String, joins: Boolean = false): Unit =
    dir.test(s"Rule CM7.3.a: $what: a list fuses in the importer"): at =>
      compile(at, "lib", lib)()
      compile(at, "app", uses + app, List("lib"))()
      compile(at, "copies", uses + app, List("lib"), flag)()
      for flags <- List(Nil, List("--dev")) do
        val (plain, copied) = (ran(at, List("app", "lib"), flags*), ran(at, List("copies", "lib"), flags*))
        assertEquals((plain._1, copied._1), (out, out))
        assert(cells(copied) + (if joins && flags.isEmpty then 0 else 100) <= cells(plain), s"$flags: $plain $copied")

  fuses(
    "a handler that captures",
    "15453\n",
    """
effect Coin:
    fn flip() -> bool

fn tossed(n: u64) -> u64 with Coin =
    let all = upto(n).fold(0, (a, x) -> a.wrappingAdd(x))
    if Coin.flip(): all.wrappingAdd(3) else: 0

fn main() -> () with Console =
    let t = handle tossed(101):
        Coin.flip() => resume(true).wrappingMul(3).wrappingAdd(294)
        return(x) => x
    Console.printLine(t.show())
"""
  )

  fuses(
    "a handler that resumes twice in the fold's function",
    "3\n",
    """
multishot effect Coin:
    fn flip() -> bool

fn tossed(n: u64) -> u64 with Coin =
    upto(n).fold(0, (a, x) -> if x == 7: (if Coin.flip(): 1 else: 2) else: a)

fn main() -> () with Console =
    let t = handle tossed(101):
        Coin.flip() => resume(true).wrappingAdd(resume(false))
        return(x) => x
    Console.printLine(t.show())
"""
  )

  fuses(
    "lanes",
    "5050 10\n",
    """
fn two(n: u64) -> u64 =
    let (a, b) = par (n.wrappingMul(2), n.wrappingAdd(0))
    a.wrappingAdd(b).wrappingAdd(1)

fn main() -> () with Console =
    Console.printLine(upto(101).fold(0, (a, x) -> a.wrappingAdd(x)).show().concat(" ").concat(two(3).show()))
"""
  )

  fuses(
    "a `fip fn`",
    "5050 4\n",
    """
fip fn same(x: u64) -> u64 = x

fn main() -> () with Console =
    Console.printLine(upto(101).fold(0, (a, x) -> a.wrappingAdd(same(x))).show().concat(" ").concat(same(4).show()))
"""
  )

  fuses(
    "a resource",
    "open\n5050\nclose\n",
    """
data Handle:
    Handle(id: u64)

Handle satisfies Resource of Console:
    fn release = Console.printLine("close")

fn opened() -> Handle with Console =
    Console.printLine("open")
    Handle.Handle(1)

fn main() -> () with Console =
    let h = opened()
    Console.printLine(upto(101).fold(0, (a, x) -> a.wrappingAdd(x)).show())
"""
  )

  fuses(
    "a fold's function that prints, and one that leaves it",
    "3\n4\n5\n5\n",
    """
effect Stop:
    fn stop(at: u64) -> !

fn seen(x: u64) -> u64 with Console + Stop =
    if x == 6: Stop.stop(5)
    else: if x > 2: told(x)
    else: x

fn told(x: u64) -> u64 with Console =
    Console.printLine(x.show())
    x

fn main() -> () with Console =
    let n = handle sumBy(upto(101), (x) -> seen(x)):
        Stop.stop(at) => at
        return(x) => x
    Console.printLine(n.show())
""",
    joins = true
  )

  fuses(
    "a function of the importer between",
    "5050\n",
    """
fn total(xs: List of u64) -> u64 = xs.fold(0, (a, x) -> a.wrappingAdd(x))
fn all(n: u64) -> List of u64 = upto(n)

fn main() -> () with Console = Console.printLine(total(all(101)).show())
""",
    joins = true
  )

  private val prints = "\nfn main() -> () with Console = Console.printLine(sum(upto(101)).show())\n"

  dir.test("Rule CM7.3.a: a copied body that changed makes the importer stale, another does not"): at =>
    compile(at, "lib", lib)()
    compile(at, "app", uses + prints, List("lib"))()
    compile(at, "copies", uses + prints, List("lib"), flag)()
    val (before, _) = ran(at, List("copies", "lib"), "--dev")
    compile(
      at,
      "lib",
      "use std.io.Console\n\npub fn first(x: u64) -> u64 = upto(x).fold(x, (a, y) -> a.wrappingMul(y))\n" +
        lib.stripPrefix("use std.io.Console\n").replace("n.wrappingAdd(1)", "n.wrappingMul(7).wrappingAdd(2)")
    )()
    assertEquals(ran(at, List("copies", "lib"), "--dev")._1, before)

    /** The body is that of a private function, which the copied one calls. */
    compile(at, "lib", lib.replace("i.wrappingMul(by)", "i.wrappingMul(by).wrappingAdd(1)"))()
    for flags <- List(Nil, List("--dev")) do
      val (code, errors) = link(at, List("copies", "lib"), flags*)
      assertEquals(code, 17, errors)
      assert(errors.contains("`body of upto` has changed since copies was compiled"), errors)
      assertNotEquals(ran(at, List("app", "lib"), flags*)._1, before)
    compile(at, "copies", uses + prints, List("lib"), flag)()
    assertEquals(ran(at, List("copies", "lib"), "--dev")._1, ran(at, List("app", "lib"))._1)

  dir.test("Rule CM7.3.a: copies through a package between, and of none that ships no bodies"): at =>
    val mid =
      "use lib.{sum, upto}\n\npub fn ends(n: u64) -> List of u64 = upto(n)\npub fn all(n: u64) -> u64 = sum(upto(n))\n"
    val app = "use mid.{all, ends}\nuse std.io.Console\n\nfn main() -> () with Console =\n" +
      "    Console.printLine(ends(101).fold(0, (a, x) -> a.wrappingMul(3).wrappingAdd(x)).wrappingAdd(all(101)).show())\n"
    compile(at, "lib", lib)()
    compile(at, "mid", mid, List("lib"), flag)()
    compile(at, "app", app, List("mid", "lib"), flag)()
    val all = List("app", "mid", "lib")
    val (out, counts) = ran(at, all, "--dev")
    assert(counts("allocs") < 20, counts)
    assertEquals(ran(at, all)._1, out)
    compile(at, "lib", lib)(ships = false)
    compile(at, "mid", mid, List("lib"), flag)()
    compile(at, "app", app, List("mid", "lib"), flag)()
    val (same, built) = ran(at, all, "--dev")
    assertEquals(same, out)
    assert(built("allocs") > 200, built)

  dir.test("Rule CM7.3.a: an importer with no list to fuse is as without the option"): at =>
    val app = uses + "\nfn main() -> () with Console = Console.printLine(other(upto(3).size()).show())\n"
    compile(at, "lib", lib)()
    val made = List(Nil, flag).map { flags =>
      compile(at, "app", app, List("lib"), flags)()
      List("interface.json", "body.json", "package.ll").map(f => Files.readString(at.resolve("app").resolve(f)))
    }
    assertEquals(made.head, made.last)
