package fixed.typer

import fixed.compileCode
import fixed.diagnostics.DiagCode
import fixed.diagnostics.DiagCode.*

/** What `a == b` states of the fields of two data values (`spec/properties.md` Rule P3.2.b): of the derived `==` each
  * field, of a written one what the program's props say.
  */
class DataEqualitySuite extends munit.FunSuite:
  private val key = "data Key:\n    Key(i: u64, on: bool)\n\n"
  private val other = "data Two:\n    One(i: u64)\n    None\n\n"
  private val outer = s"${key}data Out:\n    Out(k: Key, z: u64)\n\n"
  private val coarse = s"${key}Key satisfies Eq:\n    fn eq(other: Self) -> bool = self.i == other.i\n\n"
  private val same = "prop same: forall (a: Key, b: Key) -> a == b implies a.i == b.i\n\n"

  private def errors(code: String): List[(DiagCode, String)] =
    val text = s"$code\nfn main() -> () = ()\n"
    compileCode(text).diagnostics.filter(_.isError).map(d => (d.code, text.substring(d.span.start, d.span.end).trim))

  private def accepted(codes: String*): Unit = codes.foreach(c => assertEquals(errors(c), Nil, c))
  private def refused(codes: String*): Unit = codes.foreach(c => assertEquals(errors(c).map(_._1), List(E080), c))

  test("the derived `==` says that the fields are equal, however the condition is written"):
    accepted(
      s"${key}fn f(k: Key, i: u64, n: u64) -> u64 = if 0 < i && k == Key.Key(i, true): n / k.i else: 0",
      s"${key}fn f(k: Key, j: Key, n: u64) -> u64 = if 0 < j.i && k == j: n / k.i else: 0",
      s"${key}fn f(k: Key, j: Key, n: u64) -> u64 = if k != j: 0 else: if 0 < j.i: n / k.i else: 0",
      s"${key}fn f(k: Key, j: Key, n: u64) -> u64 = if 0 < j.i && k.eq(j): n / k.i else: 0",
      s"${other}fn f(k: Two, i: u64, n: u64) -> u64 = match k:\n" +
        "    Two.One(j) => if 0 < i && k == Two.One(i): n / j else: 0\n    Two.None => 0",
      s"${outer}fn f(o: Out, p: Out, n: u64) -> u64 = if 0 < p.k.i && o == p: n / o.k.i else: 0",
      s"${outer}fn f(o: Out, i: u64, n: u64) -> u64 =\n" +
        "    if 0 < i && o == Out.Out(Key.Key(i, true), 1): n / o.k.i else: 0"
    )

  test("nothing follows where the equality is not known to hold"):
    refused(
      s"${key}fn f(k: Key, j: Key, n: u64) -> u64 = if 0 < j.i || k == j: n / k.i else: 0",
      s"${key}fn f(k: Key, j: Key, n: u64) -> u64 = if k == j: 0 else: if 0 < j.i: n / k.i else: 0",
      s"${key}fn f(k: Key, j: Key, l: Key, n: u64) -> u64 = if 0 < j.i && l == j: n / k.i else: 0"
    )

  test("a written `==` says what a proved or assumed prop says of it, and nothing without one"):
    val f = "fn f(k: Key, j: Key, n: u64) -> u64 = if 0 < j.i && k == j: n / k.i else: 0"
    val on = "fn f(k: Key, j: Key, n: u64) -> u64 = if 0 < j.i && j.on && k == j: n / k.i else: 0"
    accepted(s"$coarse$same$f", s"$coarse${same.replace("prop same", "assume prop same")}$f")
    refused(
      s"$coarse$f",
      s"${coarse}prop top: forall (a: Key, b: Key) -> a == b implies a.i <= a.i\n\n$f",
      s"$coarse${same.replace("b.i", "b.i || b.on")}$on",
      s"$outer${coarse.drop(key.length)}fn f(o: Out, p: Out, n: u64) -> u64 = if 0 < p.k.i && o == p: n / o.k.i else: 0"
    )

  test("the `==` itself does not rest on the prop about it"):
    refused(coarse.replace("self.i == other.i", "if self == Key.Key(1, true): 3 / self.i > 0 else: self.i == other.i") +
      same)

  test("a static member with the arguments of a constructor builds another value"):
    val made = s"${key}cap Mk:\n    Self.fn make(i: u64, on: bool) -> Self\n\n" +
      "Key satisfies Mk:\n    Self.fn make(i: u64, on: bool) -> Self = Key.Key(i - i, on)\n\n" +
      "fn over() -> cap of Key =\n    prop ok: 0 < Self.i\n\nfn per(n: u64, k: Key is over()) -> u64 = n / k.i\n\n"
    accepted(s"${made}fn f() -> u64 = per(8, Key.Key(5, true))")
    assertEquals(errors(s"${made}fn f() -> u64 = per(8, Key.make(5, true))"), List(E107 -> "Key.make(5, true)"))
