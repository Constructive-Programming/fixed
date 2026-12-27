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

  test("part 2c: a record in code that does not know its type is refused, not guessed"):
    val deep = "data Two of A:\n    Two(a: A, b: A)\n\nfn deep(x: T is Show, n: u64) -> String with Diverge =\n" +
      "    if n == 0: x.show() else: deep(Two.Two(x, x), n - 1)\n\n"
    val main = "fn main() -> () with Console + Diverge = Console.printLine(deep(1, 2))\n"
    val unit = Native.compiled("<unit>", "use std.io.Console\n\n" + deep + main)
    val found = Backend.analyse(unit, flat = true).fold(_.map(d => d.code -> d.message), _ => Nil)
    assertEquals(found.map(_._1).distinct, List(DiagCode.B005), found)
