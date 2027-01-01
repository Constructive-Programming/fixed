package fixed.packages

import java.nio.file.{Files, Path}

import fixed.backend.OpenTypes
import fixed.driver.PackageCompiler

/** Codata that fuses across packages compiled apart (`spec/type_system.md` Rule 7.7.d, `spec/compilation_model.md` Rules
  * CM7.3, CM8.7): a release link gives the program that the sources of one unit give, `--dev` links what was compiled, and
  * so does a release where a package has code that a link cannot compile.
  */
class FusedLinkSuite extends fixed.SlowTests, LinkedPackages:

  /** Streams that are not the library's: no name here is known to the compiler. */
  private val lib = """pub data Look of (E, A):
    End
    Next(head: A, rest: Flow of (E, A))

pub codata Flow of (E, A):
    look: Look of (E, A) with E + Diverge

pub fn count(from: u64) -> Flow of (E, u64) = Flow.unfold(from, (i, build) -> Look.Next(i, build(i.wrappingAdd(1))))

pub fn each(s: Flow of (E, A), f: A -> B with E) -> Flow of (E, B) =
    Flow.unfold(s, (t, build) ->
        match t.look:
            Look.End => Look.End
            Look.Next(a, r) => Look.Next(f(a), build(r)))

pub fn first(s: Flow of (E, A), n: u64) -> Flow of (E, A) =
    Flow.unfold((n, s), (p, build) ->
        let (left, t) = p
        if left == 0: Look.End
        else:
            match t.look:
                Look.End => Look.End
                Look.Next(a, r) => Look.Next(a, build((left.wrappingSub(1), r))))

pub rec fn gather(s: Flow of (E, A), z: B, f: (B, A) -> B with E) -> B with E + Diverge =
    match s.look:
        Look.End => z
        Look.Next(a, r) => gather(r, f(z, a), f)

pub rec fn find(s: Flow of (E, A), keep: A -> bool with E) -> Maybe of A with E + Diverge =
    match s.look:
        Look.End => Maybe.Nothing
        Look.Next(a, r) => if keep(a): Maybe.Just(a) else: find(r, keep)

pub rec fn listed(s: Flow of (E, A), xs: List of A) -> List of A with E + Diverge =
    match s.look:
        Look.End => xs
        Look.Next(a, r) => listed(r, List.Cons(a, xs))

pub rec fn altered(xs: List of A, f: A -> A) -> List of A =
    match xs:
        List.Nil => List.Nil
        List.Cons(x, r) => List.Cons(f(x), altered(r, f))
"""

  /** Data of two type parameters, of which the pile in it has one. */
  private val holders = """
pub data Box of A:
    Box(item: A, n: u64)

pub data Pile of A:
    Top
    On(item: A, under: Pile of A)

pub fn depth(xs: Pile of A) -> u64 = xs.fold(() -> 0, (_x, n) -> n.wrappingAdd(1))

pub data Holder of (A, B):
    None
    Holder(box: Box of A, seen: Pile of A, other: B, rest: Holder of (A, B))

pub fn single(x: A) -> List of A = List.Cons(x, List.Nil)

pub fn held(x: A) -> List of List of A = single(single(x))

pub fn hold(x: A, y: B) -> Holder of (A, B) = Holder.Holder(Box.Box(x, 1), Pile.On(x, Pile.Top), y, Holder.None)

pub rec fn bumped(h: Holder of (A, B), f: A -> A) -> Holder of (A, B) =
    match h:
        Holder.None => Holder.None
        Holder.Holder(b, xs, y, r) => match b:
            Box.Box(x, n) => Holder.Holder(Box.Box(f(x), n.wrappingAdd(1)), xs, y, bumped(r, f))

pub fn rebuilt(x: A, y: B, f: A -> A, g: A -> u64) -> u64 =
    match bumped(bumped(hold(x, y), f), f):
        Holder.None => 0
        Holder.Holder(b, xs, _r, _rest) => match b:
            Box.Box(v, n) => g(v).wrappingAdd(n).wrappingAdd(depth(xs))
"""

  private val uses = "use lib.{Flow, altered, count, each, find, first, gather, listed}\n"
  private val plus = "(acc, x) -> acc.wrappingAdd(x)"
  private def prints(e: String, row: String = "Console + Diverge"): String =
    s"\nfn main() -> () with $row = Console.printLine($e)\n"

  private val sums = s"gather(first(each(count(1), (x) -> x.wrappingMul(3)), 100), 0, $plus).show()"

  private def whyNot(at: Path, packages: List[String]): Option[String] =
    val ps = packages.map(p => PackageCodec.readPackage(at.resolve(p)).fold(e => fail(e.message), identity))
    PackageCompiler.fused(ps, internal = true).left.toOption

  private def both(at: Path, app: String, lib: String = lib): Unit =
    compile(at, "lib", lib)()
    compile(at, "app", s"${uses}use std.io.Console\n$app", List("lib"))()

  /** `app` prints `out`, and its release link allocates and counts as the sources of both do in one package. */
  private def fuses(what: String, out: String, app: String, lib: String = lib): Unit =
    dir.test(s"Rules CM8.7, 7.7.d: $what: as one unit"): at =>
      both(at, app, lib)
      assertEquals(OpenTypes(List("app", "lib").flatMap(body(at, _).fuse).map(_.early)), Nil)
      assertEquals(whyNot(at, List("app", "lib")), None)
      val (got, counts) = ran(at, List("app", "lib"))
      val (dev, before) = ran(at, List("app", "lib"), "--dev")
      val alike = app.linesIterator.filterNot(_.startsWith("use lib")).mkString("\n")
      compile(at, "one", s"use std.io.Console\n${lib.replace("pub ", "")}$alike\n")()
      val (one, alone) = ran(at, List("one"))
      assertEquals(List(got, dev, one), List.fill(3)(out))
      val which = List("allocs", "dups", "frame_allocs", "reuse_excl")
      assertEquals(which.map(counts), which.map(alone), "the same cells as one unit")
      assert(counts("allocs") < before("allocs"), s"$counts $before")

  /** `app` prints `out`, linked from what was compiled. */
  private def refused(what: String, out: String, app: String): Unit =
    dir.test(s"Rule CM8.7: $what: linked as it was compiled"): at =>
      both(at, app)
      assert(whyNot(at, List("app", "lib")).isDefined)
      val (got, counts) = ran(at, List("app", "lib"))
      val (dev, before) = ran(at, List("app", "lib"), "--dev")
      assertEquals(List(got, dev), List(out, out))
      assertEquals(counts("allocs"), before("allocs"))

  fuses("a pipeline without an end that is read in part", "15150\n", prints(sums))

  fuses(
    "effects, in the order of one element after the other",
    "read 5\nadd 5\nread 6\nadd 6\n11\n",
    """
fn said(s: Flow of (Console, u64)) -> Flow of (Console, u64) =
    each(s, (x) ->
        Console.printLine("read ".concat(x.show()))
        x)

fn main() -> () with Console + Diverge =
    let t = gather(first(said(count(5)), 2), 0, (acc, x) ->
        Console.printLine("add ".concat(x.show()))
        acc.wrappingAdd(x))
    Console.printLine(t.show())
"""
  )

  fuses(
    "an abort in a stage",
    "10\nat 7\n",
    s"""
fn checked(n: u64) -> u64 with Fail of String + Diverge =
    gather(first(each(count(0), (x) -> if x == 7: Fail.fail("at ".concat(x.show())) else: x), n), 0, $plus)

fn run(n: u64) -> String with Diverge =
    handle checked(n):
        Fail.fail(m) => m
        return(x) => x.show()

fn main() -> () with Console + Diverge =
    Console.printLine(run(5))
    Console.printLine(run(50))
"""
  )

  fuses(
    "a stage that performs an effect of the client",
    "150\n",
    s"""
effect Tell:
    linear fn tell(x: u64) -> u64

fn told(n: u64) -> u64 with Tell + Diverge = gather(first(each(count(0), (x) -> Tell.tell(x)), n), 0, $plus)

fn main() -> () with Console + Diverge =
    let t = handle told(6):
        Tell.tell(x) => resume(x.wrappingMul(10))
        return(x) => x
    Console.printLine(t.show())
"""
  )

  fuses(
    "elements of several words",
    "5050 50100 50.0\n",
    """
data Row:
    Row(k: u64, name: String, w: f64)

fn joined(a: Row, b: Row) -> Row with Rounding =
    Row.Row(a.k.wrappingAdd(b.k), if b.k % 50 == 0: a.name.concat(b.name) else: a.name, a.w + b.w)

fn main() -> () with Console + Diverge + Rounding =
    let r = gather(first(each(count(1), (i) -> Row.Row(i, i.show(), 0.5)), 100), Row.Row(0, "", 0.0), joined)
    Console.printLine(r.k.show().concat(" ").concat(r.name).concat(" ").concat(r.w.show()))
"""
  )

  fuses(
    "streams of streams",
    "63750\n",
    s"""
fn main() -> () with Console + Diverge =
    let all = first(each(count(1), (i) -> first(count(i), i)), 50)
    Console.printLine(gather(all, 0, (acc, s) -> acc.wrappingAdd(gather(s, 0, $plus))).show())
"""
  )

  fuses(
    "a stream that a recursive function gives in data",
    "1335\n",
    s"""
fn size(s: Flow of ((), u64)) -> u64 with Diverge = gather(s, 0, (a, _) -> a.wrappingAdd(1))

fn pick(n: u64) -> u64 with Diverge =
    match find(each(count(1), (i) -> first(count(i), i)), (s) -> size(s) == n):
        Maybe.Nothing => 0
        Maybe.Just(s) => gather(s, 0, $plus)
${prints("pick(30).show()")}"""
  )

  fuses(
    "a list of values of several words, rebuilt in its own cells",
    "100.0 5150\n",
    """
data Row:
    Row(k: u64, name: String, w: f64)

fn main() -> () with Console + Diverge + Rounding =
    let xs = listed(first(each(count(1), (i) -> Row.Row(i, i.show(), 0.5)), 100), List.Nil)
    let ys = altered(altered(xs, (r) -> Row.Row(r.k.wrappingAdd(1), r.name, r.w)), (r) -> Row.Row(r.k, r.name, r.w + 0.5))
    let k = ys.fold(0, (acc, r) -> acc.wrappingAdd(r.k))
    Console.printLine(ys.fold(0.0, (acc, r) -> acc + r.w).show().concat(" ").concat(k.show()))
"""
  )

  fuses(
    "a stage chosen as the program runs",
    "13275\n",
    s"""
fn pick(n: u64) -> u64 with Diverge =
    let s = if n % 2 == 0: each(count(0), (x) -> x.wrappingMul(n)) else: count(n)
    gather(first(s, n), 0, $plus)

rec fn all(n: u64) -> u64 with Diverge = if n == 0: 0 else: pick(n).wrappingAdd(all(n - 1))
${prints("all(20).show()")}"""
  )

  fuses(
    "streams that are kept and read twice",
    "75 15\n",
    s"""
fn flows(n: u64) -> List of (Flow of ((), u64)) =
    List.unfold(n, (i, build) -> if i == 0: List.Nil else: List.Cons(first(count(i), i), build(i - 1)))

fn main() -> () with Console + Diverge =
    let fs = flows(5)
    let a = fs.fold(0, (acc, s) -> acc.wrappingAdd(gather(s, 0, $plus)))
    let b = fs.fold(0, (acc, s) -> acc.wrappingAdd(gather(first(s, 1), 0, $plus)))
    Console.printLine(a.show().concat(" ").concat(b.show()))
"""
  )

  /** Calls of a library function whose data neither package names at these types. */
  private val hidden = List(
    "rebuilt(40, \"a\".concat(\"b\"), (x) -> x.wrappingAdd(1), (x) -> x)",
    "rebuilt(40, first(count(1), 5), (x) -> x.wrappingAdd(1), (x) -> x)",
    "rebuilt(Row.Row(40, 40.show(), 0.5), \"c\".concat(\"d\"), (r) -> Row.Row(r.k.wrappingAdd(1), r.name, r.w), (r) -> r.k)"
  )

  List("one way" -> hidden, "the other way" -> hidden.reverse).foreach { (order, calls) =>
    val app = s"""
use lib.{rebuilt}

data Row:
    Row(k: u64, name: String, w: f64)

fn main() -> () with Console + Diverge =
${calls.map(c => s"    Console.printLine($c.show())\n").mkString}"""
    fuses(s"cells of types that no package names, $order", "46\n46\n46\n", app, lib + holders)

    dir.test(s"Rule CM8.7: what a link finds of types that no package names, $order"): at =>
      both(at, app, lib + holders)
      def found(t: String) =
        val s = OpenTypes.shape(List("app", "lib").flatMap(body(at, _).fuse).map(_.early), s"lib::$t").get
        (s.mentions, s.carries, s.cells.flatten, s.slots.flatten)
      val stream = "lib::Flow of ((), u64)"
      assertEquals(found("Pile of u64"), (false, false, List(0, 2), List("u64", "lib::Pile of u64")))
      val whole = s"Holder of (u64, $stream)"
      val slots = List("u64", "u64", "lib::Pile of u64", stream, s"lib::$whole")
      assertEquals(found(whole), (true, true, List(0, 5), slots))
      assertEquals(found("Holder of (app::Row, String)")._3, List(0, 7))
  }

  fuses(
    "data and lists, no codata",
    "125250\n",
    """
fn main() -> () with Console + Diverge =
    let ys = altered(altered(List.unfold(0, (i, build) -> if i == 500: List.Nil else: List.Cons(i, build(i.wrappingAdd(1)))), (x) -> x), (x) -> x.wrappingAdd(1))
    Console.printLine(ys.fold(0, (acc, x) -> acc.wrappingAdd(x)).show())
"""
  )

  dir.test("Rule CM8.7: a type of which a link sees one variant built is not taken for a type with no other"): at =>
    val wide = """
pub data Wide of A:
    Large(a: A, b: A, next: Wide of A)
    Small(n: A, next: Wide of A)
    End

fn weigh(w: Wide of A, f: A -> u64) -> u64 =
    match w:
        Wide.Large(a, b, _) => f(a).wrappingAdd(f(b))
        Wide.Small(n, _) => f(n)
        Wide.End => 0

pub fn weight(x: A, f: A -> u64) -> u64 =
    weigh(Wide.Large(Box.Box(x, 1), Box.Box(x, 2), Wide.End), (b) -> f(b.item).wrappingAdd(b.n))
"""
    val app = "use lib.{weight}\n\ndata Mine: Mine(s: String, k: u64)\n" +
      prints("weight(Mine.Mine(1.show(), 4), (m) -> m.k).show()")
    both(at, app, lib + holders + wide)
    assertEquals(ran(at, List("app", "lib"))._1, "11\n")
    val parts = List("app", "lib").flatMap(body(at, _).fuse).map(_.early)
    val shape = OpenTypes.shape(parts, "lib::Wide of lib::Box of app::Mine").getOrElse(fail("no such type"))
    assertEquals((shape.cells, shape.slots), (Nil, Nil))

  dir.test("Rules CM8.7, Q5.13.a: the loops of a library that combine by a proved law are cut as in one unit"): at =>
    val sum = """
fn upto(n: u64) -> List of u64 =
    List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i + 1)))

rec fn spin(k: u64, x: u64) -> u64 = if k == 0: x else: spin(k - 1, x.wrappingMul(31).wrappingAdd(k))

pub data Sum: Sum(n: u64)
Sum satisfies Monoid:
    Self.fn zero = Sum.Sum(0)
    fn combine(other: Self) = Sum.Sum(self.n.wrappingAdd(other.n))

pub fn total(n: u64) -> u64 with Arithmetic = upto(n).foldMap((i) -> Sum.Sum(spin(9, i) % 1000)).n
"""
    both(at, "use lib.{total}\n" + prints("total(1000).show()", "Console + Arithmetic"), lib + sum)
    val units = PackageCompiler.relinked(List("app", "lib").map(at.resolve), internal = true).toOption.flatten.get
    assert(units.exists(_._2.contains("#runs")))
    assertEquals(ran(at, List("app", "lib"))._1, "499500\n")

  fuses(
    "numbers with a rounding, in a stream and its sum",
    "1650\n",
    """
fn d(text: String) -> Decimal64 with Rounding = match Decimal64.parse(text):
    Parsed.Ok(x) => x
    Parsed.Err(_) => Decimal64.fromI64(0)

fn total(n: u64) -> Decimal64 with Diverge + Rounding + Overflow =
    gather(first(each(count(1), (x) -> d("1.10") * d("1.5")), n), d("0.0"), (acc, x) -> acc + x)

fn main() -> () with Console + Diverge + Rounding + Overflow = Console.printLine(total(1000).show())
"""
  )

  fuses(
    "lists of a text, of a decimal number and of an integer, rebuilt in their own cells",
    "1\n50\n1325\n",
    """
fn d(text: String) -> Decimal64 with Rounding = match Decimal64.parse(text):
    Parsed.Ok(x) => x
    Parsed.Err(_) => Decimal64.fromI64(0)

fn main() -> () with Console + Diverge + Rounding =
    let xs = listed(first(each(count(1), (i) -> i.show()), 50), List.Nil)
    let ys = altered(altered(xs, (s) -> s.concat("a")), (s) -> s.concat("b"))
    let ds = altered(listed(first(each(count(1), (i) -> d("1.5")), 50), List.Nil), (x) -> x)
    let ns = altered(listed(first(count(1), 50), List.Nil), (d) -> d.wrappingAdd(1))
    Console.printLine(ys.fold(0, (acc, s) -> if s == "1ab": acc.wrappingAdd(1) else: acc).show())
    Console.printLine(ds.fold(0, (acc, x) -> if x == d("1.5"): acc.wrappingAdd(1) else: acc).show())
    Console.printLine(ns.fold(0, (acc, d) -> acc.wrappingAdd(d)).show())
"""
  )

  fuses(
    "a stream that generic functions put into lists",
    "1501500\n2502500\n",
    """
use lib.{held, single}

fn total(xs: List of Flow of ((), u64)) -> u64 with Diverge =
    match xs:
        List.Nil => 0
        List.Cons(s, _r) => gather(s, 0, (a, x) -> a.wrappingAdd(x))

fn deep(xs: List of List of Flow of ((), u64)) -> u64 with Diverge =
    match xs:
        List.Nil => 0
        List.Cons(s, _r) => total(s)

fn main() -> () with Console + Diverge =
    Console.printLine(total(single(first(each(count(1), (x) -> x.wrappingMul(3)), 1000))).show())
    Console.printLine(deep(held(first(each(count(1), (x) -> x.wrappingMul(5)), 1000))).show())
""",
    lib + holders
  )

  private def holds(calls: List[String]) = s"""
use lib.{Box, Holder, bumped, depth, hold}

data Row:
    Row(k: u64, name: String, w: f64)

fn box(b: Box of u64) -> u64 =
    match b:
        Box.Box(x, n) => x.wrappingAdd(n)

fn rows(n: u64) -> u64 =
    match bumped(bumped(hold(n, Row.Row(n, n.show(), 0.5)), (x) -> x.wrappingMul(3)), (x) -> x.wrappingAdd(1)):
        Holder.None => 0
        Holder.Holder(b, xs, r, _rest) => box(b).wrappingAdd(depth(xs)).wrappingAdd(r.k)

fn flows(n: u64) -> u64 with Diverge =
    match bumped(bumped(hold(n, first(count(1), n)), (x) -> x.wrappingMul(3)), (x) -> x.wrappingAdd(1)):
        Holder.None => 0
        Holder.Holder(b, xs, s, _rest) => gather(s, box(b).wrappingAdd(depth(xs)), (a, x) -> a.wrappingAdd(x))

fn plain(n: u64) -> u64 =
    match bumped(bumped(hold(n, n), (x) -> x.wrappingMul(3)), (x) -> x.wrappingAdd(1)):
        Holder.None => 0
        Holder.Holder(b, xs, r, _rest) => box(b).wrappingAdd(depth(xs)).wrappingAdd(r)

fn big(n: u64) -> u64 =
    match bumped(hold(Row.Row(n, n.show(), 1.5), n), (r) -> Row.Row(r.k.wrappingAdd(1), r.name, r.w)):
        Holder.None => 0
        Holder.Holder(b, _xs, r, _rest) => match b:
            Box.Box(x, _m) => x.k.wrappingAdd(r)

fn main() -> () with Console + Diverge =
${calls.map(f => s"    Console.printLine($f(40).show())\n").mkString}"""

  Map(
    "first" -> (List("rows", "flows", "plain", "big"), "165\n945\n165\n81\n"),
    "last" -> (List("plain", "big", "flows", "rows"), "165\n81\n945\n165\n")
  ).foreach { case (at, (calls, out)) =>
    fuses(
      s"a cell in data whose other field has several words or is a stream, used so $at",
      out,
      holds(calls),
      lib + holders
    )
  }

  refused(
    "a handler that captures",
    "9\n",
    s"""
effect Coin:
    fn flip() -> bool

fn tossed(n: u64) -> u64 with Coin + Diverge =
    gather(first(each(count(1), (x) -> if Coin.flip(): x else: 0), n), 0, $plus)

fn main() -> () with Console + Diverge =
    let t = handle tossed(3):
        Coin.flip() => resume(true).wrappingAdd(1)
        return(x) => x
    Console.printLine(t.show())
"""
  )

  refused(
    "a resource among the elements",
    "open 1\nclose 1\nopen 2\nclose 2\n3\n",
    """
data Handle:
    Handle(id: u64)

Handle satisfies Resource of Console:
    fn release = Console.printLine("close ".concat(self.id.show()))

fn opened(i: u64) -> Handle with Console =
    Console.printLine("open ".concat(i.show()))
    Handle.Handle(i)

fn main() -> () with Console + Diverge =
    let n = gather(first(each(count(1), (i) -> opened(i)), 2), 0, (acc, h) -> acc.wrappingAdd(h.id))
    Console.printLine(n.show())
"""
  )

  refused(
    "a `fip fn` in a stage",
    "5050\n",
    s"\nfip fn same(x: u64) -> u64 = x\n${prints(s"gather(first(each(count(1), (x) -> same(x)), 100), 0, $plus).show()")}"
  )

  refused(
    "lanes",
    "15153\n",
    "\nfn two(n: u64) -> u64 =\n    let (a, b) = par (n.wrappingMul(2), n.wrappingAdd(0))\n    a.wrappingAdd(b)\n" +
      prints(sums.replace(", 0, ", ", two(1), "))
  )

  dir.test("Rule CM8.7: two packages have a data type of one name, each with cells of its own"): at =>
    both(
      at,
      s"""
data Look of A:
    Next(w: f64, at: A, more: u64)
    End

codata Own of A:
    look: Look of A with Diverge

fn own(n: u64) -> Own of String = Own.unfold(n, (i, build) -> Look.Next(0.5, i.show(), i))

fn main() -> () with Console + Diverge =
    let a = match own(7).look:
        Look.End => "none"
        Look.Next(w, s, k) => s.concat(w.show()).concat(k.show())
    Console.printLine(a.concat(" ").concat($sums))
"""
    )
    assertEquals(whyNot(at, List("app", "lib")), None)
    val (out, counts) = ran(at, List("app", "lib"))
    assertEquals(out, "70.57 15150\n")
    assertEquals(ran(at, List("app", "lib"), "--dev")._1, out)
    assert(counts("allocs") < 20, counts)

  dir.test("Rule CM8.7: packages between, one without codata, and a library compiled again without its client"): at =>
    val middle = "pub fn thrice(x: u64) -> u64 = x.wrappingMul(3)\n"
    val stage = "use lib.{Flow, first}\n\npub fn most(s: Flow of (E, A)) -> Flow of (E, A) = first(s, 100)\n"
    val app = "use lib.{count, each, gather}\nuse plain.{thrice}\nuse stages.{most}\nuse std.io.Console\n" +
      prints(s"gather(most(each(count(1), (x) -> thrice(x))), 0, $plus).show()")
    compile(at, "lib", lib)()
    compile(at, "plain", middle)()
    compile(at, "stages", stage, List("lib"))()
    compile(at, "app", app, List("lib", "plain", "stages"))()
    val all = List("app", "lib", "plain", "stages")
    val (out, counts) = ran(at, all)
    assertEquals((out, counts("allocs")), ("15150\n", 1L))
    assertEquals(ran(at, List("app", "stages", "plain", "lib"))._1, out, "in another order")

    /** Only the body of a source changes, and the client's artifact is as it was. */
    val client = Files.readString(at.resolve("app/body.json"))
    compile(at, "lib", lib.replace("build(i.wrappingAdd(1))", "build(i.wrappingAdd(2))"))()
    assertEquals(Files.readString(at.resolve("app/body.json")), client)
    val (again, now) = ran(at, all)
    assertEquals((again, now("allocs")), ("30000\n", 1L))

  /** Linked from what was compiled after `change`, which leaves no Core to fuse. */
  private def unshipped(
      what: String,
      libFlags: List[String] = Nil,
      linkFlags: List[String] = Nil
  )(change: Path => Unit =
    _ => ()): Unit =
    dir.test(s"Rule CM8.7: $what: linked as it was compiled"): at =>
      compile(at, "lib", lib, flags = libFlags)()
      compile(at, "app", s"${uses}use std.io.Console\n${prints(sums)}", List("lib"))()
      change(at)
      val (got, counts) = ran(at, List("app", "lib"), linkFlags*)
      assertEquals(got, "15150\n")
      assertEquals(counts("allocs"), ran(at, List("app", "lib"), "--dev")._2("allocs"))

  private def changed(at: Path)(to: BodyTier => BodyTier): Unit =
    val p = PackageCodec.readPackage(at.resolve("lib")).fold(e => fail(e.message), identity)
    val _ = PackageCodec.writePackage(at.resolve("lib"), p.copy(body = p.body.map(to)))

  unshipped("a library made with `--no-fusion`", libFlags = List("--no-fusion"))()
  unshipped("a library that ships no bodies")(at => compile(at, "lib", lib)(ships = false))
  unshipped("a body tier of version 1")(at => changed(at)(_.copy(fuse = None)))
  unshipped("Core made with other LLVM IR"): at =>
    val ll = at.resolve("lib/package.ll")
    val _ = Files.writeString(ll, Files.readString(ll) + "; changed\n")

  dir.test("Rule CM7.3: the Core that a link fuses is read back as it was written, and refused if it does not fit"):
    at =>
      both(at, prints(sums))
      val file = at.resolve("lib/body.json")
      val text = Files.readString(file)
      changed(at)(identity)
      assertEquals(Files.readString(file), text)
      def refused(why: String, from: String, to: String) =
        assert(text.contains(from), s"$why: $from")
        val _ = Files.writeString(file, text.replace(from, to))
        val (code, errors) = link(at, List("app", "lib"))
        assert(code != 0 && errors.contains("error[L001]"), s"$why: $code $errors")
        assertEquals(link(at, List("app", "lib"), "--dev")._1, 0, why)
      refused("no Core", "\"fuse\":", "\"fused\":")
      refused("another fact in the Core", "\"arithmetic\":false", "\"arithmetic\":true")
    refused("a version to come", "\"version\":3", "\"version\":4")
