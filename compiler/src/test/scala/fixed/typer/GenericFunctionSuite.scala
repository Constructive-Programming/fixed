package fixed.typer

import fixed.compileCode
import fixed.diagnostics.DiagCode

/** Generic functions as values (`spec/type_system.md` Rule 5.1.4): which function type owns a type parameter, and what
  * is refused. What the programs compute is in `modes/generic_functions.fixed` and `modes/generic_resources.fixed`.
  */
class GenericFunctionSuite extends munit.FunSuite:

  private def messages(code: String): List[(DiagCode, String)] =
    compileCode(code).diagnostics.filter(_.isError).map(d => (d.code, d.message))

  private def accepted(programs: String*): Unit = programs.foreach(p => assertEquals(messages(p), Nil, p))

  private def refused(programs: (String, DiagCode)*): Unit =
    programs.foreach((p, code) => assertEquals(messages(p).map(_._1).distinct, List(code), p))

  test("the smallest function type that alone speaks of a type parameter in its parameters owns it"):
    accepted(
      "fn f(g: (is Show) -> String) -> String = g(1).concat(g(true))\n",
      "fn f(g: (T is Eq, T) -> bool) -> bool = g(1, 2) && g(\"a\", \"b\")\n",
      "fn f(g: (T) -> T) -> String = g(1 is u8).show().concat(g(\"a\"))\n",
      "fn f(n: u64) -> (is Show) -> String = (a) -> a.show()\nfn g() -> String = f(1)(2).concat(f(1)(\"a\"))\n",
      "fn f(g: ((is Show) -> String) -> String) -> String = g((a) -> a.show())\n",
      "fn f(g: (T is Show) -> String with Cleanup of T) -> String = g(1).concat(g(true))\n"
    )

  test("a type parameter that another part of the signature speaks of is the caller's"):
    refused(
      "fn f(g: (T is Show) -> String, x: T) -> String = g(1)\n" -> DiagCode.T002,
      "fn f(g: T -> String) -> T = g(1)\n" -> DiagCode.T002,
      "fn f(g: (u64) -> T) -> u64 = g(1)\n" -> DiagCode.T002,
      "fn f(g: (T is Show) -> String, h: T -> String) -> String = g(1)\n" -> DiagCode.T002,
      "fn f(gs: List of ((is Show) -> String)) -> String = gs.fold(\"\", (s, g) -> s.concat(g(1)))\n" -> DiagCode.T002
    )

  test("a lambda knows a type parameter of its function type by the bounds only"):
    val take = "fn take(g: (is Show) -> String) -> String = g(1)\n"
    accepted(
      take + "fn f() -> String = take((a) -> a.show())\n",
      take + "fn f() -> String = take((a: is Show) -> \"\")\n"
    )
    refused(
      take + "fn f() -> String = take((a: u64) -> a.show())\n" -> DiagCode.T002,
      take + "fn f() -> String = take((a) -> (a == a).show())\n" -> DiagCode.T022,
      take + "fn f() -> String = take((a, b) -> a.show())\n" -> DiagCode.T002
    )

  test("a named function is generic enough, or its bounds are missing"):
    val take = "fn take(g: (is Show) -> String) -> String = g(1)\n"
    accepted(take + "fn shown(x: is Show) -> String = x.show()\nfn f() -> String = take(shown)\n")
    refused(
      take + "fn n(x: is Numeric + Show) -> String = x.show()\nfn f() -> String = take(n)\n" -> DiagCode.T010,
      take + "fn n(x: u64) -> String = x.show()\nfn f() -> String = take(n)\n" -> DiagCode.T002
    )

  test("the type that a call chooses does not get out of the function"):
    val run = "fn run(g: (is Show) -> R) -> R = g(1)\n"
    accepted(run + "fn f() -> String = run((a) -> a.show())\n")
    val escaped = messages(run + "fn f() -> String =\n    let x = run((a) -> a)\n    \"\"\n")
    assert(
      escaped.contains(DiagCode.T002 ->
        "`is Show`, which each call of this function chooses, is part of a type outside of it"),
      escaped.toString
    )

  test("OQ-T8: a field does not hold a function that each call chooses a type for"):
    refused(
      "data B:\n    B(f: (is Show) -> String)\n" -> DiagCode.T005,
      "data B:\n    B(f: (T is Show, T) -> String)\n" -> DiagCode.T005,
      "data B:\n    B(fs: List of ((is Show) -> String))\n" -> DiagCode.T005
    )
    accepted("data B of T:\n    B(f: T -> String)\n", "data B:\n    B(f: U -> String, u: U)\n")

  test("an effect of a generic function is its caller's or the row's"):
    val lib = "use std.io.Console\nfn run(g: (is Show) -> ()) -> () = g(1)\n"
    val prints = "run((a) -> Console.printLine(a.show()))\n"
    accepted(lib + "fn f() -> () with Console = " + prints)
    refused(lib + "fn f() -> () = " + prints -> DiagCode.E080)

  test("a function called with a resource performs the effects of its release"):
    val res = "use std.io.Console\ndata R:\n    R(n: u64)\nR satisfies Resource of Console:\n" +
      "    fn release = Console.printLine(\"r\")\n"
    accepted(res + "fn f(g: T -> u64 with Cleanup of T, r: R) -> u64 with Console = g(r)\n")
    refused(res + "fn f(g: T -> u64 with Cleanup of T, r: R) -> u64 = g(r)\n" -> DiagCode.E080)

  test("Rule 7.4.h: a call through the bound of a lambda's parameter is a call of each body"):
    val same = "cap Same:\n    fn same(other: Self) -> bool\ndata P:\n    P(x: u64)\n" +
      "fn go(f: (is Same) -> bool, p: P) -> bool = f(p)\n"
    val ds = compileCode(same + "P satisfies Same:\n    fn same(other: P) = go((a) -> a.same(a), self)\n").diagnostics
    assertEquals(ds.filter(_.isError).map(_.code), List(DiagCode.T027))
