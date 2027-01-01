package fixed.backend

import java.nio.file.Path

/** Records as the words of their fields (`spec/compilation_model.md` Rule CM3.9; [[FlatValues]]): programs of the
  * corpus print the same with records as cells (`--no-flat-values`), and code that does not know a record's type takes it.
  */
class FlatValuesSuite extends munit.FunSuite, EmitHarness:

  private val flat = Mode.Default
  private val cells = Mode.Default.copy(flat = false)

  private val programs = Path.of("compiler", "src", "test", "fixed", "modes")

  /** Records in every place a value goes, two fields that are one value, cells on the frame, lists that a loop builds in
    * order with a record in each node, a call that a proof keeps after another, what lanes give back, and a cell that an
    * operation gives back.
    */
  List(
    "flat_records",
    "flat_variants",
    "flat_generic",
    "flat_unfold",
    "flat_handlers",
    "flat_escapes",
    "excl_alias",
    "excl_branch",
    "fusion_order",
    "held_parts",
    "frame_imm",
    "forks_known",
    "par_keeps",
    "par_rebuilt",
    "json_array",
    "parallel_shapes",
    "resumed_cells"
  ).foreach { name =>
    test(s"Rule CM3.9: $name prints the same with records as cells"):
      val read = (kind: String) => java.nio.file.Files.readString(programs.resolve(s"$name.$kind"))
      check(name, read("fixed"), read("expected"), "", List(cells))
  }

  private val wave = "data Wave:\n    Wave(re: f64, im: f64)\n\n"

  test("Rule CM3.9: a record of two numbers is never a cell"):
    val turn = "rec fn turn(w: Wave, n: u64) -> Wave = if n == 0: w else: turn(Wave.Wave(w.im, w.re), n - 1)\n\n"
    val main = "fn main() -> () with Console = Console.printLine(turn(Wave.Wave(1.5, 2.5), 7).re.show())\n"
    val src = "use std.io.Console\n\n" + wave + turn + main
    val text = (mode: Mode) => ir("flat_wave", src, mode)
    assert(text(cells.copy(internal = false)).contains("@\"fx_u_turn\"(ptr"), "with the flag a cell is passed")
    assert(text(flat).contains("define internal { double, double } @\"fx_u_turn\"(double"), text(flat))

  test("Rule CM3.9: a function that takes a record is called directly in the loop it is given to, as any other"):
    val sum =
      "fn sum(ws: List of Wave, by: f64) -> f64 with Rounding = ws.fold(0.0, (s, w) -> s + w.re * by + w.im)\n\n"
    val main = "fn main() -> () with Console + Rounding = Console.printLine(sum([Wave.Wave(1.5, 2.5)], 2.0).show())\n"
    val a = Backend.analyse(Native.compiled("<unit>", "use std.io.Console\n\n" + wave + sum + main))
      .fold(ds => fail(s"$ds"), identity)
    assertEquals(a.fns.map(_.name).filter(Dispatch.calls), Nil)

  /** What `fip` says of `fn`, a function of the data type `Ends`, two strings: the messages, none if it is accepted. */
  private def fip(fn: String): List[String] =
    val ends = "data Ends:\n    Ends(l: String, r: String)\n\n"
    val main = "fn main() -> () with Console + Rounding = Console.printLine(f(Ends.Ends(1.show(), 2.show())).r)\n"
    Backend
      .linkages(Native.compiled("<unit>", s"use std.io.Console\n\n${ends}fip(strict) $fn\n\n$main"), flat)
      .fold(_.map(_.message), _ => Nil)

  test("Rule MM18.2: to build a record of known size allocates nothing, and each of its words is counted for itself"):
    assertEquals(fip("fn f(b: Ends) -> Ends = Ends.Ends(b.r, b.l)"), Nil)
    fip("fn f(b: Ends) -> Ends = Ends.Ends(b.r, b.r)") match
      case List(drop, dup) =>
        assert(dup.contains("the field `r` of `b`") && drop.contains("the field `l` of `b`"), dup + drop)
      case other => fail(s"$other")

  private val chain = "data Pair of A:\n    Pair(a: A, n: u64)\n\ndata Chain of A:\n    Done\n" +
    "    Link(head: A, rest: Chain of A)\n\n"

  /** Code that knows no type gets the record in a slot, whose witness counts its words. */
  List(
    "in polymorphic recursion" -> "Two(Two(2, 2), Two(2, 2))" ->
      ("data Two of A:\n    Two(a: A, b: A)\n\nrec fn deep(x: T is Show, n: u64) -> String with Diverge =\n" +
        "    if n == 0: x.show() else: deep(Two.Two(x, x), n - 1)\n\n" +
        "fn main() -> () with Console + Diverge = Console.printLine(deep(2, 2))\n"),
    "in a closure with a type parameter of its own" -> "3" ->
      ("fn main() -> () with Console =\n    let first = (p: Pair of (is Show)) -> p.n\n" +
        "    Console.printLine(first(Pair.Pair(true, 3)).show())\n"),
    "in a list a closure takes" -> "3" ->
      ("fn main() -> () with Console =\n    let first = (xs: Chain of (Pair of (is Show))) -> match xs:\n" +
        "        Chain.Done => 0\n        Chain.Link(p, rest) => p.n\n" +
        "    Console.printLine(first(Chain.Link(Pair.Pair(true, 3), Chain.Done)).show())\n"),
    "in a list a baseline version takes" -> "3" ->
      ("rec fn last(xs: Chain of (Pair of T), n: u64) -> u64 =\n    match xs:\n        Chain.Done => n\n" +
        "        Chain.Link(p, rest) => last(rest, p.n)\n\nfn main() -> () with Console =\n" +
        "    Console.printLine(last(Chain.Link(Pair.Pair(1.5, 3), Chain.Done), 0).show())\n"),
    "in the argument of a function a baseline version takes" -> "7" ->
      ("rec fn feed(x: T, n: u64, f: (Pair of T) -> u64) -> u64 with Diverge =\n" +
        "    if n == 0: f(Pair.Pair(x, 7)) else: feed(x, n - 1, f)\n\nfn main() -> () with Console + Diverge =\n" +
        "    Console.printLine(feed(1.5, 3, (p) -> p.n).show())\n")
  ).zipWithIndex.foreach { case (((where, out), src), i) =>
    test(s"Rule CM3.8: a record of unknown size $where"):
      check(s"flat_open_$i", "use std.io.Console\n\n" + chain + src, s"$out\n", "", List(flat, flat.copy(budget = 0)))
  }

  /** At the second budget `taken` has a clone and `kept` has none. */
  test("Rule PR5.6.a: a closure in a record that only its maker does not know the type of reaches its call"):
    val src = """use std.io.Console
                |
                |data Held of A:
                |    Full(value: A)
                |    Empty
                |
                |fn kept(a: A, b: bool) -> Held of A = if b: Held.Full(a) else: Held.Empty
                |fn taken(s: Held of A, other: A) -> A = match s:
                |    Held.Full(a) => a
                |    Held.Empty => other
                |
                |fn main() -> () with Console + Overflow =
                |    let full = taken(kept((x) -> x % 51, true), (x) -> x % 52)
                |    let empty = taken(kept((x) -> x % 53, false), (x) -> x % 54)
                |    Console.printLine((full(100) * 100 + empty(100)).show())
                |""".stripMargin
    check("flat_held_closure", src, "4946\n", "", List(flat, flat.copy(budget = 3), flat.copy(budget = 0)))
