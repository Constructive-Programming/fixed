package fixed.packages

import java.nio.file.Path

/** Lists and other data that one package builds and another folds (`spec/type_system.md` Rule 7.4.b.1,
  * `spec/compilation_model.md` Rule CM8.7): a release link builds none where the sources of one unit build none, and gives
  * the same result where it has to build one.
  */
class FusedListsSuite extends fixed.SlowTests, LinkedPackages:

  private val lib = """pub fn upto(n: u64) -> List of u64 =
    List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i + 1)))

pub fn sum(xs: List of u64) -> u64 = xs.fold(0, (a, x) -> a.wrappingMul(3).wrappingAdd(x))

pub fn sumBy(xs: List of A, f: A -> u64) -> u64 = xs.fold(0, (a, x) -> a.wrappingMul(3).wrappingAdd(f(x)))

pub fn tripled(xs: List of u64) -> List of u64 = xs.map((x) -> x.wrappingMul(3))

pub fn each(xs: List of A, f: A -> B) -> List of B = xs.map(f)

pub fn copies(n: u64, x: A) -> List of A =
    List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(x, build(i + 1)))

pub fn bounded(n: u64) -> List of u64 =
    List.unfoldN(n, 1, List.Nil, (i, build) -> List.Cons(i, build(i.wrappingMul(3))))

pub fn ending(n: u64) -> List of u64 =
    List.unfoldN(n, 1, List.Cons(5, List.Nil), (i, build) -> List.Cons(i, build(i.wrappingMul(3))))

pub data Tree of A:
    Leaf
    Node(left: Self, item: A, right: Self)

pub fn tree(d: u64) -> Tree of u64 =
    Tree.unfold(d, (k, build) -> if k == 0: Tree.Leaf else: Tree.Node(build(k - 1), k, build(k / 2)))

pub fn collatz(n: u64) -> List of u64 with Diverge =
    List.unfold(n, (i, build) ->
        if i <= 1: List.Nil
        else: List.Cons(i, build(if i % 2 == 0: i / 2 else: i.wrappingMul(3).wrappingAdd(1))))

pub data Tally:
    Zero
    More(rest: Self)

pub fn tally(n: u64) -> Tally = Tally.unfold(0, (i, build) -> if i >= n: Tally.Zero else: Tally.More(build(i + 1)))

pub fn height(t: Tally) -> u64 = t.fold(() -> 0, (n) -> n.wrappingAdd(1))

pub fn twice(xs: List of u64) -> u64 = sum(xs).wrappingAdd(sum(xs))

pub fn risky(n: u64) -> List of u64 =
    List.unfold(0, (i, build) -> if i >= n: List.Nil else: if i == 9: unreachable else: List.Cons(i, build(i + 1)))

pub fn loud(n: u64) -> List of u64 with Console =
    List.unfold(0, (i, build) ->
        if i >= n: List.Nil
        else:
            Console.printLine("made")
            List.Cons(i, build(i + 1)))
"""

  private val names =
    "bounded, collatz, copies, each, ending, height, loud, risky, sum, sumBy, tally, tree, tripled, twice, upto"

  private def app(e: String): String =
    s"\nfn main() -> () with Console + Diverge = Console.printLine(($e).show())\n"

  /** The output, and the cells on the heap and in frames, of `e` in a package of its own, linked for release and for
    * development, of the sources as one unit, and of the package compiled with `--fuse-imports`, linked for development.
    */
  private def three(at: Path, e: String): List[(String, Long)] =
    def cells(r: (String, Map[String, Long])) = (r._1, r._2("allocs") + r._2("frame_allocs"))
    compile(at, "lib", s"use std.io.Console\n$lib")()
    compile(at, "app", s"use lib.{$names}\nuse std.io.Console\n${app(e)}", List("lib"))()
    compile(at, "one", s"use std.io.Console\n${lib.replace("pub ", "")}${app(e)}")()
    val packages = List("app", "lib")
    compile(at, "copies", s"use lib.{$names}\nuse std.io.Console\n${app(e)}", List("lib"), List("--fuse-imports"))()
    List(
      cells(ran(at, packages)),
      cells(ran(at, packages, "--dev")),
      cells(ran(at, List("one"))),
      cells(ran(at, List("copies", "lib"), "--dev"))
    )

  private def fuses(what: String, e: String): Unit =
    dir.test(s"Rules CM8.7, 7.4.b.1: $what: no list, as in one unit"): at =>
      val List(release, dev, one, copies) = three(at, e).runtimeChecked
      assertEquals(List(release._1, dev._1, copies._1), List(one._1, one._1, one._1))
      assertEquals(release._2, one._2, "the cells of one unit")
      assert(dev._2 >= release._2 + 100, s"$dev $release")
      assert(copies._2 <= release._2 + 5, s"Rule CM7.3.a: $copies $release")

  private def builds(what: String, e: String): Unit =
    dir.test(s"Rules CM8.7, 7.4.b.1: $what: the list is built, as in one unit"): at =>
      val List(release, dev, one, copies) = three(at, e).runtimeChecked
      assertEquals(List(release._1, dev._1, copies._1), List(one._1, one._1, one._1))
      assertEquals(release._2, one._2, "the cells of one unit")

  /** A structure that one unit does not build, and a link does. */
  private def apart(what: String, e: String): Unit =
    dir.test(s"Rule CM8.7: $what: it is built where packages meet"): at =>
      val List(release, dev, one, copies) = three(at, e).runtimeChecked
      assertEquals(List(release._1, dev._1, copies._1), List(one._1, one._1, one._1))
      assert(one._2 < release._2 && release._2 <= dev._2, s"$one $release $dev")

  private val plus = "(0, (a, x) -> a.wrappingMul(5).wrappingAdd(x))"

  fuses("a builder and a consumer of a library", "sum(upto(100))")
  fuses("a builder of a library, folded here", s"upto(100).fold$plus")
  fuses("`indices`, folded in a library", "sum(FoldingSequence.indices(100))")
  fuses("a `map` here between the two", "sum(upto(100).map((x) -> x.wrappingMul(7)))")
  fuses(
    "transformers of a library, one with a function given here",
    "sum(each(tripled(upto(100)), (x) -> x.wrappingAdd(2)))"
  )
  fuses("a generic consumer", "sumBy(upto(100), (x) -> x.wrappingMul(2))")
  fuses("a generic builder and a generic consumer", "sumBy(copies(100, true), (b) -> if b: 1 else: 2)")
  fuses("elements that are cells", "sumBy(copies(100, 7.show()), (s) -> if s == 7.show(): 1 else: 2)")
  fuses("a list with a limit", "sum(bounded(100))")
  apart(
    "a library's own tree, whose step it has in place",
    "tree(12).fold(() -> 7, (l, x, r) -> l.wrappingMul(3).wrappingAdd(x).wrappingAdd(r))"
  )
  fuses("data that counts", "height(tally(100))")
  fuses("a list in a fold's function", "upto(100).fold(0, (a, x) -> a.wrappingAdd(sum(upto(x))))")

  apart("a list with a limit and an end that is a list", "sum(ending(5))")
  builds("a list that may not end", "sum(collatz(27))")
  builds("a list used twice", "twice(upto(100))")
  builds("a step that may panic", "sum(risky(5))")
  builds("a step with an effect, which runs before the fold", "sum(loud(3))")
