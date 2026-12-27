package fixed.backend

import java.nio.file.Path

import fixed.util.DiagCode

/** Records as the words of their fields (`spec/compilation_model.md` Rule CM3.9; [[FlatValues]]), behind
  * `--flat-values` until `docs/plans/flat-values.md` is done: programs of the corpus print the same and free what they
  * build, and code that does not know a record's type is refused.
  */
class FlatValuesSuite extends munit.FunSuite, EmitHarness:

  private val flat = Mode.Default.copy(flat = true)

  private val programs = Path.of("compiler", "src", "test", "fixed", "modes")

  /** Records in every place a value goes, two fields that are one value, cells on the frame, lists that a loop builds in
    * order with a record in each node, a call that a proof keeps after another, and what lanes give back.
    */
  List(
    "flat_records",
    "excl_alias",
    "excl_branch",
    "fusion_order",
    "held_parts",
    "frame_imm",
    "forks_known",
    "par_keeps",
    "par_rebuilt",
    "json_array"
  ).foreach { name =>
    test(s"Rule CM3.9: $name prints the same with records as words"):
      val read = (kind: String) => java.nio.file.Files.readString(programs.resolve(s"$name.$kind"))
      check(name, read("fixed"), read("expected"), "", List(flat))
  }

  private val wave = "data Wave:\n    Wave(re: f64, im: f64)\n\n"

  test("Rule CM3.9: a record of two numbers is never a cell"):
    val turn = "fn turn(w: Wave, n: u64) -> Wave = if n == 0: w else: turn(Wave.Wave(w.im, w.re), n - 1)\n\n"
    val main = "fn main() -> () with Console = Console.printLine(turn(Wave.Wave(1.5, 2.5), 7).re.show())\n"
    val src = "use std.io.Console\n\n" + wave + turn + main
    val text = (mode: Mode) => ir("flat_wave", src, mode)
    assert(text(Mode.Default).contains("@\"fx_u_turn\"(ptr"), "without the flag a cell is passed")
    assert(text(flat).contains("define internal { double, double } @\"fx_u_turn\"(double"), text(flat))

  private def refused(src: String, specialised: Boolean = true): List[(DiagCode, String)] =
    val unit = Native.compiled("<unit>", "use std.io.Console\n\n" + src)
    val budget = if specialised then Versions.budget else 0
    Backend.analyse(unit, budget = budget, flat = true).fold(_.map(d => d.code -> d.message), _ => Nil)

  test("part 2c: a record in code that does not know its type is refused, not guessed"):
    val deep = "data Two of A:\n    Two(a: A, b: A)\n\nfn deep(x: T is Show, n: u64) -> String with Diverge =\n" +
      "    if n == 0: x.show() else: deep(Two.Two(x, x), n - 1)\n\n"
    val main = "fn main() -> () with Console + Diverge = Console.printLine(deep(1, 2))\n"
    val found = refused(deep + main)
    assertEquals(found.map(_._1).distinct, List(DiagCode.B005), found)

  private val chain = "data Pair of A:\n    Pair(a: A, n: u64)\n\ndata Chain of A:\n    Done\n" +
    "    Link(head: A, rest: Chain of A)\n\n"

  /** The type parameter is a number, so its witness is right; the record built from it is a cell to the generic code only. */
  List(
    "in a closure with a type parameter of its own" ->
      ("fn main() -> () with Console =\n    let first = (p: Pair of (is Show)) -> p.n\n" +
        "    Console.printLine(first(Pair.Pair(true, 3)).show())\n"),
    "in a list a closure takes" ->
      ("fn main() -> () with Console =\n    let first = (xs: Chain of (Pair of (is Show))) -> match xs:\n" +
        "        Chain.Done => 0\n        Chain.Link(p, rest) => p.n\n" +
        "    Console.printLine(first(Chain.Link(Pair.Pair(true, 3), Chain.Done)).show())\n"),
    "in a list a baseline version takes" ->
      ("fn last(xs: Chain of (Pair of T), n: u64) -> u64 =\n    match xs:\n        Chain.Done => n\n" +
        "        Chain.Link(p, rest) => last(rest, p.n)\n\nfn main() -> () with Console =\n" +
        "    Console.printLine(last(Chain.Link(Pair.Pair(1.5, 3), Chain.Done), 0).show())\n"),
    "in the argument of a function a baseline version takes" ->
      ("fn feed(x: T, n: u64, f: (Pair of T) -> u64) -> u64 with Diverge =\n" +
        "    if n == 0: f(Pair.Pair(x, 7)) else: feed(x, n - 1, f)\n\nfn main() -> () with Console + Diverge =\n" +
        "    Console.printLine(feed(1.5, 3, (p) -> p.n).show())\n")
  ).foreach { (where, src) =>
    test(s"part 2c: a record built from a type parameter is refused $where"):
      val found = refused(chain + src, specialised = false)
      assertEquals(found.map(_._1).distinct, List(DiagCode.B005), found)
      assert(found.forall(_._2.contains("`Pair of ")), found)
  }
