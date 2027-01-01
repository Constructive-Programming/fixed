package fixed.backend

/** Which counted loops are cut into runs, and that a failure is still the loop's (`spec/quantities.md` Rule Q5.13.a, site
  * 3). `modes/runs` compares their results in every mode; `formal/Fixed/Reduce.lean` says why they are the same.
  */
class ReductionsSuite extends munit.FunSuite, EmitHarness:

  private val prelude = "use std.io.Console\n\n" +
    "rec fn spin(k: u64, x: u64) -> u64 = if k == 0: x else: spin(k - 1, x.wrappingMul(31).wrappingAdd(k))\n\n" +
    "fn slow(i: u64) -> u64 = spin(9, i) % 1000\n\n"

  private val sum = "data Sum: Sum(n: u64)\nSum satisfies Monoid:\n    Self.fn zero = Sum.Sum(0)\n" +
    "    fn combine(other: Self) = Sum.Sum(self.n.wrappingAdd(other.n))\n\n"

  private def program(body: String, before: String): String =
    s"$prelude${before}fn it(n: u64) -> u64 with Arithmetic = $body\n\n" +
      "fn main() -> () with Console + Arithmetic + Decode =\n" +
      "    Console.printLine(it(u64.parse(Console.readLine()).fold((v) -> v, (_) -> 0)).show())\n"

  /** Whether the loop of `body`, a number made of `n`, is cut. */
  private def cut(body: String, before: String = "", mode: Mode = Mode.Default): Boolean =
    ir("reductions", program(body, before), mode).contains("#runs")

  test("Rule Q5.13.a: a step that only combines, by an operation known to be associative, is cut"):
    List(
      "FoldingSequence.indices(n).fold(0, (a, i) -> a + slow(i))",
      "FoldingSequence.indices(n).fold(7, (a, i) -> slow(i) + a)",
      "FoldingSequence.indices(n).fold(1, (a, i) -> a.wrappingMul(slow(i)))",
      "FoldingSequence.indices(n).fold(0, (a, i) -> if slow(i) > 500: a + 1 else: a)",
      "FoldingSequence.indices(n).fold(0, (a, i) -> a + slow(i) + n)",
      "(Updating.tabulate(n, (i) -> i) is Array of u64).fold(0, (a, x) -> a + slow(x))"
    ).foreach(body => assert(cut(body), body))

  test("Rule Q5.13.a: a step that looks at the value so far, or whose operation is not known to regroup, is not cut"):
    List(
      "FoldingSequence.indices(n).fold(0, (a, i) -> if a > 500: a else: a + slow(i))",
      "FoldingSequence.indices(n).fold(0, (a, i) -> a + a + slow(i))",
      "FoldingSequence.indices(n).fold(0, (a, i) -> (a + slow(i)) + a)",
      "FoldingSequence.indices(n).fold(0, (a, i) -> (if slow(i) > 500: a + 1 else: a) + a)",
      "FoldingSequence.indices(n).fold(0, (a, i) -> a + slow(i) + (if a > 9: 1 else: 0))",
      "(Updating.tabulate(n, (i) -> i) is Array of u64).fold(1, (a, x) -> a.wrappingAdd(slow(x)).wrappingAdd(a))",
      "FoldingSequence.indices(n).fold(9, (a, i) -> a.wrappingSub(slow(i)))",
      "FoldingSequence.indices(n).fold(1, (a, i) -> a * (slow(i) % 2 + 1))",
      "FoldingSequence.indices(n).fold(0, (a, i) -> a.wrappingAdd(slow(i)).wrappingMul(3))",
      "FoldingSequence.indices(n).fold(0.0, (a, i) -> a + slow(i).toF64()).truncateToU64()",
      "(if FoldingSequence.indices(n).fold(0, (a, i) -> a + (if slow(i) > 500: 1 else: 0 - 1)) > 0: 1 else: 0)"
    ).foreach(body => assert(!cut(body), body))

  private val people = "data Person(name: String, age: u64)\n\n" +
    "fn people(n: u64) -> Array of Person = Updating.tabulate(n, (i) -> Person.Person(i.show(), slow(i)))\n\n" +
    "fn worst(x: u64) -> u64 with Overflow = x + 1\n\n"

  private def oldest(step: String) = s"people(n).fold(Person.Person(\"\", 3), (best, p) -> $step).age"

  test("Rule Q5.13.a: a step that takes the first of the highest by a key is cut, with no identity"):
    List(
      "FoldingSequence.indices(n).fold(0, (a, i) -> if slow(i) > a: slow(i) else: a)",
      "FoldingSequence.indices(n).fold(5000, (a, i) -> if a <= slow(i): a else: slow(i))",
      "FoldingSequence.indices(n).fold(0, (a, i) -> if slow(i) > 7 && slow(i) > a: slow(i) else: a)",
      "FoldingSequence.indices(n).fold(0, (a, i) -> if slow(i) > 7: (if slow(i) > a: slow(i) else: a) else: a)",
      oldest("if p.age > best.age: p else: best"),
      oldest("if best.name <= p.name: best else: p"),
      oldest("if slow(p.age) < slow(best.age): p else: best"),
      oldest("if p.age.wrappingMul(n) > best.age.wrappingMul(n): p else: best"),
      oldest("if worst(p.age) > worst(best.age): p else: best")
    ).foreach(body => assert(cut(body, people), body))

  test("Rule Q5.13.a: a step that chooses in another way is not cut"):
    List(
      "FoldingSequence.indices(n).fold(0, (a, i) -> if slow(i) >= a: slow(i) else: a)",
      "FoldingSequence.indices(n).fold(0, (a, i) -> if slow(i) > a: slow(i) else: a.wrappingAdd(1))",
      "FoldingSequence.indices(n).fold(0, (a, i) -> if slow(i) > a.wrappingAdd(i): slow(i) else: a)",
      "FoldingSequence.indices(n).fold(0, (a, i) -> if slow(i) > a: i else: a)",
      "FoldingSequence.indices(n).fold(0, (a, i) -> if slow(i) > a: slow(i) else: (if worst(a) > 0: a else: 0))",
      "FoldingSequence.indices(n).fold(0, (a, i) -> if slow(i) > a && worst(i) > 9: slow(i) else: a)",
      oldest("if p.age >= best.age: p else: best"),
      oldest("if slow(p.age) > best.age: p else: best"),
      oldest("if p.age > best.age: Person.Person(p.name, 0) else: best"),
      oldest("if p.age > best.age: Person.Person(p.name.concat(best.name), p.age) else: best")
    ).foreach(body => assert(!cut(body, people), body))

  test("Rule Q5.13.a: a loop is not cut where a round reads by what the one before it tested"):
    def loop(index: String, end: String, step: String) =
      s"fn within(a: Array of u64) -> cap of u64 =\n    prop b: Self $index a.size()\n\n" +
        "rec fn turn(a: Array of u64, i: u64 is within(a), n: u64, t: u64) -> u64 with Overflow =\n" +
        s"    if i >= $end: t\n    else:\n        let v = slow(a.at(i))\n        $step\n\n" +
        "fn start(a: Array of u64, n: u64) -> u64 with Overflow = if 0 < a.size(): turn(a, 0, n, 0) else: 0\n\n"
    val next = "turn(a, i + 1, n, t + v)"
    val test = "if i + 1 >= a.size(): OutOfBounds.outOfBounds()"
    List(
      loop("<", "n", s"$test\n        else: $next") -> false,
      loop("<", "n", s"let _ = $test else: 0\n        $next") -> false,
      loop(
        "<",
        "n",
        "let j = i + 1\n        if j >= a.size(): OutOfBounds.outOfBounds()\n        else: turn(a, j, n, t.wrappingAdd(v))"
      ) ->
        false,
      loop("<", "n", s"let _ = if i + 1 >= a.size(): unreachable else: 0\n        $next") -> false,
      loop("<=", "a.size()", s"let w = a.at(i / 2 + 1) * 3\n        $next") -> true
    ).foreach { (before, is) =>
      val src = program("start(Updating.tabulate(4, (i) -> i), n)", before)
      assertEquals(
        ir("reductions", src.replaceAll("Overflow|Arithmetic", "$0 + OutOfBounds"), Mode.Default).contains("#runs"),
        is,
        before
      )
    }

  test("Rule Q5.13.a: a value so far of a type that only a witness tells is not cut: its width is not known"):
    val body = "(Updating.tabulate(n, (i) -> i) is Array of u64).fold(0, (a, x) -> a + slow(x))"
    assert(!cut(body, mode = Mode.NoSpecialise))

  test("Rule Q5.13.a: a `foldMap` is cut for a `Monoid` whose equal values are one value"):
    assert(cut("FoldingSequence.indices(n).foldMap((i) -> Sum.Sum(slow(i))).n", sum))
    val loose = sum.replace(
      "data Sum: Sum(n: u64)\n",
      "data Sum: Sum(n: u64)\nSum satisfies Eq:\n" +
        "    fn eq(other: Self) = self.n % 10 == other.n % 10\n"
    ).replace(
      "wrappingAdd(other.n))\n",
      "wrappingAdd(other.n))\n    assume prop associates\n    assume prop zeroLeft\n    assume prop zeroRight\n"
    )
    assert(!cut("FoldingSequence.indices(n).foldMap((i) -> Sum.Sum(slow(i))).n", loose))

  test("Rule Q5.13.d: `--explain-memory` says which loops are cut, and why another is not"):
    val said = (body: String) =>
      val unit = Native.compiled("<unit>", program(body, ""))
      MemoryReport.json(unit, Backend.analyse(unit).fold(ds => fail(s"lowering failed: $ds"), identity))
    assert(said("FoldingSequence.indices(n).fold(0, (a, i) -> a + slow(i))").contains("adds up what its steps give"))
    assert(
      said(
        "FoldingSequence.indices(n).fold(0, (a, i) -> if a > 500: a else: a + slow(i))"
      ).contains("does more with the value so far")
    )

  test("Rule Q5.13.c: a run that fails where the loop does not come to leaves the loop's own failure"):
    List(
      (150, 300, "overflow"),
      (150, 40, "division by zero"),
      (300, 40, "division by zero")
    ).foreach { (big, zero, said) =>
      val src = program(
        s"FoldingSequence.indices(n).fold(1, (a, i) -> a + (if i >= $big: 9223372036854775807 else: slow(i) / (if i == $zero: 0 else: 1)))",
        ""
      ).replace("Overflow", "Overflow + DivideByZero")
      runs(s"reductions_$big-$zero", src, "300\n", List(Mode.Default -> false, Mode.Default -> true)).foreach {
        (code, out, err) =>
          assertEquals((code, out), (101, ""), err)
          assert(err.contains(said), err)
      }
    }
