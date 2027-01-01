package fixed.qtt

import fixed.ast.Trees
import fixed.compileCode
import fixed.core.Type
import fixed.diagnostics.DiagCode
import fixed.driver.CompilationUnit

/** Item 52 (`docs/plans/resource-ownership.md`): inferred parameter ownership, structural `Cleanup of T`, effect
  * validation of cleanup at call sites, and move / duplication / control-flow safety, without specialization.
  */
class OwnershipSuite extends munit.FunSuite:

  /** A mandatory resource whose release needs `Console`, an affine-only one, and a generic box. */
  private val prelude =
    "use std.io.Console\n" +
      "data Handle:\n    Handle(n: u64)\n" +
      "Handle satisfies Resource of Console:\n    fn release = ()\n" +
      "data Token:\n    Token(n: u64)\n" +
      "Token satisfies AffineResource\n" +
      "data Box of A:\n    Box(v: A)\n" +
      "fn identity(x: T) -> T = x\n" +
      "fn exchange(a: A, b: B) -> (B, A) = (b, a)\n" +
      "fn duplicate(x: T) -> (T, T) = (x, x)\n" +
      "fn ignore(_x: T) -> () = ()\n" +
      "fn discard(consume _x: T) -> () = ()\n"

  private def compile(code: String): CompilationUnit = compileCode(prelude + code)

  private def errors(u: CompilationUnit): List[DiagCode] = u.diagnostics.filter(_.isError).map(_.code)

  private def summary(u: CompilationUnit, fn: String): FnSummary =
    OwnershipTable.of(u).summaryOf(u.symbols.scope(fn)).getOrElse(fail(s"no summary for $fn: ${u.diagnostics}"))

  private def modes(u: CompilationUnit, fn: String): List[ParamMode] = summary(u, fn).params.map(_.mode)

  private def cleanups(u: CompilationUnit, fn: String): List[String] =
    summary(u, fn).cleanupTypeParamNames(u.symbols)

  private def fnDecl(u: CompilationUnit, name: String): Trees.FnDecl =
    u.items.collectFirst { case d: Trees.FnDecl if d.name == name => d }.get

  test("a closure that reads an owner does not outlive it, whatever the value that keeps it"):
    val types = "data Kept of E:\n    Kept(run: u64 -> u64 with E)\n" +
      "codata Nums:\n    at: u64\n" +
      "fn kept(f: u64 -> u64 with E) -> Kept of E = Kept.Kept((n) -> f(n))\n" +
      "fn apply(f: u64 -> A) -> A = f(1)\n"
    def run(result: String, body: String, param: String = "k: u64") = errors(compile(
      types + s"fn run($param) -> $result with Console =\n" + body.linesIterator.map("    " + _).mkString("\n") + "\n"
    ))
    val own = "let h = Handle.Handle(k)\n"
    val add = "(n) -> n.wrappingAdd(h.n)"
    val escapes = List(
      "(u64 -> u64)" -> s"$own$add",
      "(u64 -> u64)" -> s"${own}let f = (n: u64) -> n.wrappingAdd(h.n)\nf",
      "(u64 -> u64)" -> s"${own}let f = (n: u64) -> n.wrappingAdd(h.n)\n(n) -> f(n)",
      "(u64 -> u64)" -> s"${own}fn f(n: u64) -> u64 = n.wrappingAdd(h.n)\nf",
      "(u64 -> u64)" -> s"${own}if k == 0: (n) -> n else: $add",
      "Kept of Console" -> s"${own}kept($add)",
      "Kept of Console" -> s"${own}Kept.Kept($add)",
      "(u64, u64 -> u64)" -> s"$own(k, $add)",
      "Nums" -> s"${own}Nums.unfold(0, (_, _) -> h.n)"
    )
    escapes.foreach((result, body) => assertEquals(run(result, body), List(DiagCode.E085), body))
    assertEquals(run("(u64 -> u64)", "let f = (n: u64) -> n.wrappingAdd(h.n)\nf", "h: Handle"), List(DiagCode.E085))

    /** A closure that ends with its owner, and a result with no room for one or that reads no owner. */
    val stays = List(
      "(u64 -> u64)" -> "match Handle.Handle(k):\n    Handle.Handle(m) => (n) -> n.wrappingAdd(m)\n",
      "u64" -> s"${own}let f = (n: u64) -> n.wrappingAdd(h.n)\nf(1)",
      "u64" -> s"${own}apply($add)",
      "List of u64" -> s"$own[k].map($add)",
      "(u64 -> u64)" -> s"${own}let m = h.n\n(n) -> n.wrappingAdd(m)",
      "(u64 -> u64)" -> s"${own}let f = (n: u64) -> n.wrappingAdd(h.n)\nlet m = f(1)\n(n) -> n.wrappingAdd(m)",
      "(u64 -> u64)" -> s"$own(h: u64) -> h.wrappingAdd(k)"
    )
    stays.foreach((result, body) => assertEquals(run(result, body), Nil, body))

    /** Of a generic owner: plain data may be kept, a resource may not. */
    val later = "fn later(x: T) -> (() -> bool) =\n    let f = () -> seen(x)\n    f\nfn seen(_x: T) -> bool = true\n"
    assertEquals(modes(compile(later), "later"), List(ParamMode.Duplicate))

  test(
    "a closure that reads a value of a type parameter: the function takes no resource where it lets the closure out"
  ):
    val types = "cap Num:\n    fn num -> u64\nHandle satisfies Num:\n    fn num = self.n\n" +
      "effect Ask:\n    fn ask(f: () -> u64) -> ()\n" +
      "data Kept:\n    Kept(run: () -> u64)\ndata Open of E:\n    Open(run: () -> u64 with E)\n" +
      "fn apply(f: (A) -> B, a: A) -> B = f(a)\n"
    def run(result: String, body: String) = errors(compile(
      types + s"fn run(x: T is Num) -> $result =\n" + body.linesIterator.map("    " + _).mkString("", "\n", "\n") +
        "fn caller() -> () with Console + Ask + Fail of (() -> u64) =\n    let h = Handle.Handle(3)\n" +
        "    let _ = run(h)\n    Ask.ask(() -> 1)\n    Fail.fail(() -> 1)\n"
    ))
    val out = List(
      "(() -> u64)" -> "let y = x\n() -> y.num",
      "(() -> u64)" -> "fn f() -> u64 = x.num\nf",
      "List of (() -> u64)" -> "[() -> 1, () -> x.num]",
      "() with Ask" -> "Ask.ask(() -> x.num)",
      "u64 with Fail of (() -> u64)" -> "Fail.fail(() -> x.num)",
      "u64" -> "let k = Kept.Kept(() -> x.num)\n(k.run)()"
    )
    out.foreach((result, body) => assertEquals(run(result, body), List(DiagCode.E072), body))

    /** The closure reads the parameter of a lambda: no parameter of `run` is to blame, so its type parameter is. */
    assertEquals(run("(() -> u64)", "apply((n) -> () -> n.num, x)"), List(DiagCode.E085))
    val stays = List(
      "u64" -> "let f = () -> x.num\nlet g = () -> f()\ng()",
      "u64" -> "let k = Open.Open(() -> x.num)\n(k.run)()",
      "u64" -> "fn f(n: u64) -> u64 = n.wrappingAdd(x.num)\n[1, 2].fold(0, (a, b) -> a.wrappingAdd(f(b)))"
    )
    stays.foreach((result, body) => assertEquals(run(result, body), Nil, body))

  test("a clause that resumes in a closure may own a resource that the closure does not read"):
    val src = "effect Get:\n    multishot fn get() -> u64\n" +
      "fn later() -> (() -> u64 with Console) with Console =\n    let f = handle (() ->\n" +
      "            let a = Get.get()\n            () -> a)():\n        Get.get() =>\n" +
      "            let n = match Handle.Handle(3):\n                h => h.n\n            () -> resume(n)()\n    f\n"
    assertEquals(errors(compile(src)), Nil)

  test("a closure that reads an owner is not used after the owner moved, nor taken out of its scope by an abort"):
    val types = "data Kept:\n    Kept(run: () -> u64)\n" +
      "data Open of E:\n    Open(run: () -> u64 with E)\n" +
      "effect Ask:\n    fn ask(f: () -> u64) -> ()\n" +
      "effect Stop:\n    fn stop(f: () -> u64) -> !\n" +
      "fn eat(consume h: Handle) -> () with Console = h.release()\n" +
      "fn both(f: () -> u64, consume h: Handle) -> u64 with Console =\n    h.release()\n    f()\n" +
      "fn raise(x: T) -> u64 with Fail of T = Fail.fail(x)\n"
    def run(row: String)(body: String) = errors(compile(
      types + s"fn run() -> u64 with Console$row =\n    let h = Handle.Handle(3)\n" +
        body.linesIterator.map("    " + _).mkString("\n") + "\n"
    ))
    val read = "let f = () -> h.n\n"
    val caught = "handle Fail.fail(() -> h.n):\n    Fail.fail(g) => g"
    val moved = List(
      s"${read}h.release()\nf()",
      s"${read}eat(h)\nf()",
      s"${read}let b = Box.Box(h)\nf()",
      s"${read}if h.n == 3: h.release() else: ()\nf()",
      s"${read}let g = () -> f()\nh.release()\ng()",
      s"${read}both(f, h)",
      "fn f() -> u64 = h.n\nh.release()\nf()",
      "let k = Open.Open(() -> h.n)\nh.release()\n(k.run)()",
      "let l = [() -> h.n]\nh.release()\nl.fold(0, (a, g) -> a.wrappingAdd(g()))",
      s"let f = $caught\nh.release()\nf()"
    )
    moved.foreach(body => assertEquals(run("")(body), List(DiagCode.E072), body))
    val aborted = List(
      " + Fail of (() -> u64)" -> "Fail.fail(() -> h.n)",
      " + Fail of (() -> u64)" -> s"${read}Fail.fail(f)",
      " + Fail of (() -> u64)" -> "raise(() -> h.n)",
      " + Stop" -> "Stop.stop(() -> h.n)",
      " + Ask" -> "Ask.ask(() -> h.n)\n0",
      "" -> "let k = Kept.Kept(() -> h.n)\n(k.run)()"
    )
    aborted.foreach((row, body) => assertEquals(run(row)(body), List(DiagCode.E085), body))

    /** The clause that catches the closure is inside the scope of the owner, or nothing reads a moved one. */
    val valid = List(
      "" -> s"${read}let n = f()\nh.release()\nn",
      "" -> "let k = Open.Open(() -> h.n)\n(k.run)()",
      "" -> "let l = [() -> h.n]\nl.fold(0, (a, g) -> a.wrappingAdd(g()))",
      "" -> s"${read}if f() == 3:\n    h.release()\n    0\nelse: f()",
      "" -> "let n = handle Fail.fail(() -> h.n):\n    Fail.fail(g) => g()\nh.release()\nn",
      "" -> s"${read}h.release()\nlet k = Handle.Handle(4)\nlet f = () -> k.n\nf()",
      " + Fail of String" -> s"${read}if f() == 3: Fail.fail(\"no\") else: f()"
    )
    valid.foreach((row, body) => assertEquals(run(row)(body), Nil, body))

  test("an explicit release on an open Resource row infers Cleanup of T; a closed row does not"):
    val open = "fn close(consume x: T is Resource of E) -> () with E = x.release()\n" +
      "fn closed(consume x: T is Resource of Console) -> () with Console = x.release()\n" +
      "fn via(consume x: T is Resource of E) -> () with E = close(x)\n"
    val u = compile(open + "fn main() -> () with Console = via(Handle.Handle(1))\n")
    assertEquals(errors(u), Nil)
    assertEquals(cleanups(u, "close"), List("T"))
    assertEquals(cleanups(u, "closed"), Nil)
    assertEquals(cleanups(u, "via"), List("T"))
    assertEquals(errors(compile(open + "fn main() -> () = close(Handle.Handle(1))\n")), List(DiagCode.E080))

  test("a handler return clause owns the subject result and must declare its cleanup effects"):
    val get = "fn get(ok: bool) -> Handle with Fail of String = if ok: Handle.Handle(7) else: Fail.fail(\"no\")\n"
    def run(row: String, body: String) = compile(get +
      s"fn run() -> ()$row =\n    handle get(true):\n        Fail.fail(err) => ()\n        return(h) => $body\n")
    assertEquals(
      errors(run(" with Console", "\n            h.release()\n            h.release()")),
      List(DiagCode.E072)
    )
    assertEquals(errors(run("", "()")), List(DiagCode.E080))
    assertEquals(errors(run(" with Console", "()")), Nil)

  /** `W satisfies Works`, whose member `m` has the signature `sig` after its name and the body `body`. */
  private def member(sig: String, body: String, more: String = "", static: Boolean = false): List[DiagCode] =
    val fn = if static then "Self.fn" else "fn"
    val written = sig.takeWhile(_ != '>').stripSuffix(" -").replace("consume ", "")
    errors(compile(
      s"cap Works:\n    $fn m$sig\ndata W:\n    W(h: Handle)\nW satisfies Works:\n    $fn m$written = $body\n$more"
    ))

  test("the body of a capability's member releases what it acquires, and what a static member or `consume` takes"):
    val acquires = "\n        let h = Handle.Handle(self.h.n)\n        h.n"
    assertEquals(member(" -> u64", acquires), List(DiagCode.E080))
    assertEquals(member(" -> u64 with Console", acquires), Nil)
    assertEquals(member("(h: Handle) -> u64", "h.n", static = true), List(DiagCode.E080))
    assertEquals(member("(h: Handle) -> u64 with Console", "h.n", static = true), Nil)
    assertEquals(member("(consume h: Handle) -> u64", "h.n"), List(DiagCode.E080))
    assertEquals(member("(h: Handle) -> u64", "h.n"), Nil)
    val default = "cap D:\n    fn n -> u64\n    fn m -> u64 =\n        let h = Handle.Handle(self.n())\n        h.n\n"
    assertEquals(errors(compile(default)), List(DiagCode.E080))

  test("a member's body does not hand on what it borrows, but a parameter the capability declares `consume`"):
    assertEquals(member("(h: Handle) -> Handle", "h"), List(DiagCode.E072))
    assertEquals(member(" -> Handle", "self.h"), List(DiagCode.E072))
    assertEquals(member("(consume h: Handle) -> Handle", "h"), Nil)
    assertEquals(member(" -> u64", "match self: W.W(h) => h.n"), Nil)
    assertEquals(member(" -> u64", "\n        let h = self.h\n        h.n"), Nil)
    assertEquals(member(" -> Handle", "match self: W.W(h) => h"), List(DiagCode.E072))
    assertEquals(member("(h: Handle) -> Handle", "h", static = true), Nil)
    val twice = "fn f(w: W, h: Handle) -> (Handle, Handle) = (w.m(h), h)\n"
    assertEquals(member("(consume h: Handle) -> Handle", "h", twice), List(DiagCode.E072))

  test(
    "a member that hands on a part of a generic `self` takes no owner, and none cleans up a type parameter of another"
  ):
    val get = "cap Get of A:\n    fn get -> A\nBox satisfies Get of A:\n    fn get = self.v\n"
    assertEquals(errors(compile(get + "fn f(b: Box of u64) -> u64 = b.get()\n")), Nil)
    assertEquals(errors(compile(get + "fn f(b: Box of Handle) -> Handle = b.get()\n")), List(DiagCode.E072))
    val drops = "cap Run of A:\n    fn run(f: A -> A) -> u64\n" +
      "Box satisfies Run of A:\n    fn run(f: A -> A) =\n        let _x = f(self.v)\n        3\n"
    assertEquals(errors(compile(drops)), Nil)
    assertEquals(
      errors(compile(drops + "fn f(b: Box of Handle) -> u64 = b.run((h) -> h)\n")).distinct,
      List(DiagCode.E072)
    )
    assertEquals(
      errors(compile(drops.replace("f(self.v)", "f").replace("f: A -> A", "f: () -> A").replace("= f\n", "= f()\n"))),
      List(DiagCode.E080)
    )

  test("a fold or a map hands over each owned part once, so its receiver moves; other such members take no owner"):
    def over(body: String) =
      errors(compile(s"fn f(consume xs: List of Handle, m: List of Handle) -> u64 with Console =\n    $body\n"))
    val sum = "xs.fold(0, (acc, h) -> acc.wrappingAdd(h.n))"
    assertEquals(over(sum), Nil)
    assertEquals(over(s"$sum.wrappingAdd($sum)"), List(DiagCode.E072))
    assertEquals(over("xs.filter((h) -> h.n > 3).fold(0, (acc, h) -> acc.wrappingAdd(h.n))"), List(DiagCode.E072))

  test("a disposed pair needs cleanup for its stored components, while a transferred pair needs none"):
    val u = compile(
      "fn dropPair(consume p: (A, (B, A))) -> () = ()\n" +
        "fn passPair(p: (A, B)) -> (A, B) = p\n"
    )
    assertEquals(errors(u), Nil)
    assertEquals(cleanups(u, "dropPair"), List("A", "B"))
    assertEquals(cleanups(u, "passPair"), Nil)
    val missing = compile("fn dropPair(consume p: (u64, Handle)) -> () = ()\n")
    assert(errors(missing).contains(DiagCode.E080))

  test(
    "the five reference functions: identity and exchange transfer, duplicate duplicates, ignore borrows, discard disposes"
  ):
    val u = compile("")
    assertEquals(errors(u), Nil)
    assertEquals(modes(u, "identity"), List(ParamMode.Transfer))
    assertEquals(cleanups(u, "identity"), Nil)
    assertEquals(modes(u, "exchange"), List(ParamMode.Transfer, ParamMode.Transfer))
    assertEquals(cleanups(u, "exchange"), Nil)
    assertEquals(modes(u, "duplicate"), List(ParamMode.Duplicate))
    assertEquals(modes(u, "ignore"), List(ParamMode.Borrow))
    assertEquals(cleanups(u, "ignore"), Nil)
    assertEquals(modes(u, "discard"), List(ParamMode.Dispose))
    assertEquals(cleanups(u, "discard"), List("T"))
    assert(summary(u, "identity").returnsOwned)

  test("transfer and borrow need no cleanup effect; consuming discard needs the release effect of the instantiation"):
    val ok = compile(
      "fn main() -> () with Console =\n    let h = identity(Handle.Handle(1))\n    ignore(h)\n    let (_n, b) = exchange(h, 3)\n    b.release()\n"
    )

    /** `b` is the handle, released explicitly (which itself performs `Console`); `_n` is plain. */
    assertEquals(errors(ok), Nil)
    val missing = compile("fn main() -> () = discard(Handle.Handle(1))\n")
    assertEquals(errors(missing), List(DiagCode.E080))
    val declared = compile("fn main() -> () with Console = discard(Handle.Handle(1))\n")
    assertEquals(errors(declared), Nil)
    val call = Trees.subtrees(fnDecl(declared, "main")).collectFirst { case a: Trees.Apply => a }.get
    val ev = OwnershipTable.of(declared).callCleanup(call)
    assertEquals(ev.size, 1)
    assert(ev.head._3 match { case _: TypeCleanup.Release => true; case _ => false }, ev)

    /** Plain and affine-only instantiations need no effect. */
    assertEquals(errors(compile("fn main() -> () =\n    discard(5)\n    discard(Token.Token(1))\n")), Nil)

  test("duplicate rejects owned values, nested containers included; plain data and generic forwarding stay legal"):
    assertEquals(errors(compile("fn f(h: Handle) -> (Handle, Handle) = duplicate(h)\n")), List(DiagCode.E072))
    assertEquals(errors(compile("fn f(t: Token) -> (Token, Token) = duplicate(t)\n")), List(DiagCode.E072))
    assertEquals(
      errors(
        compile("fn f(b: Box of (Box of Handle)) -> (Box of (Box of Handle), Box of (Box of Handle)) = duplicate(b)\n")
      ),
      List(DiagCode.E072)
    )
    val generic = compile("fn twice(x: T) -> (T, T) = duplicate(x)\nfn g() -> (u64, u64) = twice(4)\n")
    assertEquals(errors(generic), Nil)
    assertEquals(modes(generic, "twice"), List(ParamMode.Duplicate))
    assertEquals(
      errors(compile("fn twice(x: T) -> (T, T) = duplicate(x)\nfn g(h: Handle) -> (Handle, Handle) = twice(h)\n")),
      List(DiagCode.E072)
    )

  test("use after move and double release of a concrete owner are E072; renaming does not bypass the check"):
    assertEquals(errors(compile("fn f(h: Handle) -> (Handle, Handle) = (h, h)\n")), List(DiagCode.E072))
    assertEquals(
      errors(compile("fn f(h: Handle) -> () with Console =\n    h.release()\n    h.release()\n")),
      List(DiagCode.E072)
    )
    assertEquals(
      errors(compile("fn f(h: Handle) -> () with Console =\n    let g = h\n    g.release()\n    h.release()\n")),
      List(DiagCode.E072)
    )

  test("a generic forwarder infers Cleanup of T from its callee and transfers"):
    val u = compile("fn fwd(x: T) -> () = discard(x)\nfn main() -> () with Console = fwd(Handle.Handle(1))\n")
    assertEquals(errors(u), Nil)
    assertEquals(modes(u, "fwd"), List(ParamMode.Transfer))
    assertEquals(cleanups(u, "fwd"), List("T"))
    assertEquals(
      errors(compile("fn fwd(x: T) -> () = discard(x)\nfn main() -> () = fwd(Handle.Handle(1))\n")),
      List(DiagCode.E080)
    )

  test("no weakening through an affine bound: an affine-bounded sink still needs the resource's cleanup"):
    val sink = "fn sink(consume _x: T is AffineResource) -> () = ()\n"
    val u = compile(sink + "fn a() -> () = sink(Token.Token(1))\n")
    assertEquals(errors(u), Nil)
    assertEquals(cleanups(u, "sink"), List("T"))
    assertEquals(errors(compile(sink + "fn b() -> () = sink(Handle.Handle(1))\n")), List(DiagCode.E080))
    assertEquals(errors(compile(sink + "fn b() -> () with Console = sink(Handle.Handle(1))\n")), Nil)

  test("an unused `consume` parameter is not W021"):
    val u = compile("fn drop(consume x: T) -> () = ()\n")
    assertEquals(u.diagnostics.filter(_.span.start >= prelude.length).map(_.code), Nil)

  test("explicit `with Cleanup of T` is read from the written row"):
    val u = compile("fn keep(_x: T) -> () with Cleanup of T = ()\n")
    assertEquals(modes(u, "keep"), List(ParamMode.Borrow))
    assertEquals(cleanups(u, "keep"), List("T"))

  test("branches: an owner moved on one arm is cleaned on the other, and unavailable after the join"):
    val code = "fn g(c: bool, h: Handle) -> () with Console = if c: h.release() else: ()\n"
    val u = compile(code)
    assertEquals(errors(u), Nil)
    assertEquals(modes(u, "g"), List(ParamMode.Borrow, ParamMode.Dispose))
    val ifx = Trees.subtrees(fnDecl(u, "g")).collectFirst { case i: Trees.IfExpr => i }.get
    assertEquals(OwnershipTable.of(u).branchCleanups(ifx.elseBranch).map(_.name), List("h"))
    assertEquals(OwnershipTable.of(u).branchCleanups(ifx.thenBranch), Nil)
    assertEquals(
      errors(compile("fn g(c: bool, h: Handle) -> () =\n    if c: h.release() else: ()\n")),
      List(DiagCode.E080)
    )
    assertEquals(
      errors(compile("fn g(c: bool, h: Handle) -> Handle with Console =\n    if c: h.release() else: ()\n    h\n")),
      List(DiagCode.E072)
    )

  test("live locals are cleaned at scope exit, dropped temporaries at once, each needing the release effect"):
    val u = compile("fn k() -> u64 with Console =\n    let h = Handle.Handle(1)\n    Handle.Handle(2)\n    h.n\n")
    assertEquals(errors(u), Nil)
    val body = fnDecl(u, "k").body.get
    assertEquals(OwnershipTable.of(u).exitCleanups(body).map(_.name), List("h"))
    val stmt = body match
      case b: Trees.Block => b.stmts(1)
      case other          => fail(s"expected a block, got $other")
    assertEquals(OwnershipTable.of(u).discardCleanups(stmt).size, 1)
    assertEquals(errors(compile("fn k() -> u64 =\n    let h = Handle.Handle(1)\n    h.n\n")), List(DiagCode.E080))
    assertEquals(errors(compile("fn k() -> () =\n    let _ = Handle.Handle(1)\n    ()\n")), List(DiagCode.E080))

    /** Returning moves the obligation: no cleanup, no effect. */
    assertEquals(errors(compile("fn acquire() -> Handle =\n    let h = Handle.Handle(1)\n    h\n")), Nil)

  test("structural cleanup plans: nested containers, recursive types, type parameters, plain data"):
    val u = compile("fn uses(_l: List of Handle) -> () = ()\n")
    val s = u.symbols
    val handle = Type.TypeRef(s.scope("Handle"), Nil)
    val list = Type.TypeRef(s.prelude("List"), List(handle))
    Ownership.typeCleanup(list, s) match
      case TypeCleanup.Structural(_, vs) =>
        val fields = vs.flatMap(_.fields.map(_._2))
        assert(fields.exists { case _: TypeCleanup.Release => true; case _ => false }, fields)
        assert(fields.exists { case _: TypeCleanup.Recursive => true; case _ => false }, fields)
      case other => fail(s"expected structural, got $other")
    assertEquals(
      Ownership.typeCleanup(Type.TypeRef(s.prelude("List"), List(Type.PrimType("u64"))), s),
      TypeCleanup.NoCleanup
    )
    val box = Type.TypeRef(s.scope("Box"), List(Type.TypeRef(s.scope("Box"), List(handle))))
    assertEquals(Ownership.cleanupRow(box, s)._1.map(e => s(e.sym).name), List("Console"))
    assertEquals(Ownership.cleanupRow(Type.TypeRef(s.scope("Token"), Nil), s), (Nil, Nil))
    val t = s.typeParamsOf(s.scope("identity")).head
    assertEquals(Ownership.cleanupRow(Type.TypeRef(s.scope("Box"), List(Type.TypeRef(t, Nil))), s), (Nil, List(t)))

  test("polymorphic recursion terminates and keeps its obligations"):
    val u = compile(
      "data Nest of T:\n    Nest(v: T, more: Nest of Tuple of (T, T))\n    End\nfn f(_n: Nest of Handle) -> () = ()\n"
    )
    assertEquals(errors(u), Nil)
    val s = u.symbols
    val nest = Type.TypeRef(s.scope("Nest"), List(Type.TypeRef(s.scope("Handle"), Nil)))
    assertEquals(Ownership.cleanupRow(nest, s)._1.map(e => s(e.sym).name).distinct, List("Console"))

  test("matching moves an owner into the pattern's binders; wildcards drop owned parts"):
    val u = compile(
      "fn open(b: Box of Handle) -> Handle =\n    match b:\n        Box.Box(h) => h\n" +
        "fn drop(b: Box of Handle) -> () with Console =\n    match b:\n        Box.Box(_) => ()\n"
    )
    assertEquals(errors(u), Nil)
    assertEquals(modes(u, "open"), List(ParamMode.Transfer))
    assertEquals(errors(compile("fn drop(b: Box of Handle) -> () =\n    match b:\n        Box.Box(_) => ()\n")), Nil)
    assertEquals(
      errors(compile("fn drop(b: Box of Handle) -> () =\n    match b:\n        Box.Box(h) => ()\n")),
      List(DiagCode.E080)
    )

  test("release: recursion and undischarged owned fields of self are E072"):
    val again = "data R:\n    R(n: u64)\nR satisfies Resource of Console:\n    fn release = self.release()\n"

    /** The typer already rejects the self-call (T027); ownership adds its own E072 for the recursive release. */
    assert(errors(compile(again)).nonEmpty, compile(again).diagnostics)
    val holder = "data Holder:\n    Holder(h: Handle)\nHolder satisfies Resource of Console:\n    fn release = ()\n"
    assertEquals(errors(compile(holder)), List(DiagCode.E072))
    val discharged =
      "data Holder:\n    Holder(h: Handle)\nHolder satisfies Resource of Console:\n    fn release = match self:\n        Holder.Holder(h) => h.release()\n"
    assertEquals(errors(compile(discharged)), Nil)

  test("closures may borrow captured owners but not consume them"):
    assertEquals(
      errors(compile("fn f(h: Handle) -> () with Console =\n    let g = () -> h.release()\n    g()\n")),
      List(DiagCode.E072)
    )
    assertEquals(errors(compile("fn f(h: Handle) -> u64 =\n    let g = () -> h.n\n    g()\n")), Nil)

  test("plain data is untouched: no diagnostics and borrow/transfer summaries only"):
    val u = compileCode("fn pick(a: u64, _b: u64) -> u64 = a\nfn main() -> u64 = pick(1, 2)\n")
    assertEquals(errors(u), Nil)
    assertEquals(
      OwnershipTable.of(u).summaryOf(u.symbols.scope("pick")).map(_.params.map(_.mode)),
      Some(List(ParamMode.Borrow, ParamMode.Borrow))
    )

  private val duo = "data Duo of A:\n    Duo(first: A, second: A)\nfn apply(f: (A) -> B, x: A) -> B = f(x)\n"

  test("a named function used as a value is checked at its instantiation: aliases, repeated aliases, forwarding"):
    val alias =
      "fn main() -> () with Console =\n    let twice = duplicate\n    let (a, b) = twice(Handle.Handle(6))\n    a.release()\n    b.release()\n"
    assertEquals(errors(compile(duo + alias)), List(DiagCode.E072))
    val again =
      "fn main() -> () with Console =\n    let twice = duplicate\n    let again = twice\n    let (a, b) = again(Handle.Handle(6))\n    a.release()\n    b.release()\n"
    assertEquals(errors(compile(duo + again)), List(DiagCode.E072))
    val forward =
      "fn main() -> () with Console =\n    let (a, b) = apply(duplicate, Handle.Handle(6))\n    a.release()\n    b.release()\n"
    assertEquals(errors(compile(duo + forward)), List(DiagCode.E072))

    /** Through a type parameter of the caller, which may be a resource. */
    assertEquals(
      errors(compile(duo + "fn f(x: T) -> (T, T) =\n    let g = duplicate\n    g(x)\n")),
      List(DiagCode.E072)
    )

    /** A capturing lambda calls the function directly: the ordinary call check applies. */
    val capture =
      "fn main() -> () with Console =\n    let g = (h: Handle) -> duplicate(h)\n    let (a, b) = g(Handle.Handle(6))\n    a.release()\n    b.release()\n"
    assertEquals(errors(compile(duo + capture)), List(DiagCode.E072))

  test("function values: plain instantiations stay accepted; borrowing and undeclared cleanup are rejected for owners"):
    val plain =
      "fn main() -> u64 =\n    let (a, _b) = apply(duplicate, 3)\n    let twice = duplicate\n    let (_c, _d) = twice(a)\n    apply(identity, 4)\n"
    assertEquals(errors(compile(duo + plain)), Nil)

    /** A call through a value hands the argument over; `ignore` only borrows, so the handle would leak. */
    assertEquals(
      errors(compile(duo + "fn main() -> () with Console = apply(ignore, Handle.Handle(9))\n")),
      List(DiagCode.E072)
    )
    assertEquals(
      errors(compile(duo + "fn main() -> () with Console = apply((h: Handle) -> ignore(h), Handle.Handle(9))\n")),
      Nil
    )

    /** `discard` infers `Cleanup of T` its type does not show: the value cannot carry it. */
    assertEquals(
      errors(compile(duo + "fn main() -> () with Console = apply(discard, Handle.Handle(9))\n")),
      List(DiagCode.E072)
    )
    assertEquals(
      errors(compile(duo + "fn main() -> () = apply(identity, Handle.Handle(9)).release()\n")).filter(_ ==
        DiagCode.E072),
      Nil
    )

  test("generic forwarders: duplicating a let alias or a pattern part of a parameter makes the parameter duplicating"):
    val u = compile(
      duo +
        "fn f(x: T) -> (T, T) =\n    let y = x\n    (y, y)\nfn g(p: Duo of T) -> (T, T) =\n    let Duo.Duo(a, _) = p\n    (a, a)\n"
    )
    assertEquals(errors(u), Nil)
    assertEquals(modes(u, "f"), List(ParamMode.Duplicate))
    assertEquals(modes(u, "g"), List(ParamMode.Duplicate))
    assertEquals(
      errors(compile(duo +
        "fn f(x: T) -> (T, T) =\n    let y = x\n    (y, y)\nfn h(k: Handle) -> (Handle, Handle) = f(k)\n")),
      List(DiagCode.E072)
    )
    assertEquals(errors(compile(duo + "fn f(xs: List of T) -> List of T =\n    let ys = xs\n    ys\n")), Nil)

  test("partial field moves: the rest of the owner must be moved too; borrowing and destructuring stay fine"):
    val lost =
      "fn main() -> () with Console =\n    let pair = Duo.Duo(Handle.Handle(5), Handle.Handle(7))\n    pair.first.release()\n"
    assertEquals(errors(compile(duo + lost)), List(DiagCode.E072))
    val both =
      "fn main() -> () with Console =\n    let pair = Duo.Duo(Handle.Handle(5), Handle.Handle(7))\n    pair.second.release()\n    pair.first.release()\n"
    val u = compile(duo + both)
    assertEquals(errors(u), Nil)
    assertEquals(OwnershipTable.of(u).exitCleanups(fnDecl(u, "main").body.get), Nil)
    val borrowThenSplit =
      "fn main() -> () with Console =\n    let pair = Duo.Duo(Handle.Handle(5), Handle.Handle(7))\n    let _n = pair.first.n\n" +
        "    let Duo.Duo(a, b) = pair\n    b.release()\n    a.release()\n"
    assertEquals(errors(compile(duo + borrowThenSplit)), Nil)
    val afterMove =
      "fn main() -> () with Console =\n    let pair = Duo.Duo(Handle.Handle(5), Handle.Handle(7))\n    pair.first.release()\n    let _n = pair.first.n\n    pair.second.release()\n"
    assertEquals(errors(compile(duo + afterMove)), List(DiagCode.E072))
    val whole =
      "fn main() -> () with Console =\n    let pair = Duo.Duo(Handle.Handle(5), Handle.Handle(7))\n    pair.first.release()\n    discard(pair)\n"
    assert(errors(compile(duo + whole)).contains(DiagCode.E072))

    /** Moving fields into a result moves the whole owner. */
    val take = "fn take(p: Duo of Handle) -> (Handle, Handle) = (p.second, p.first)\n"
    assertEquals(errors(compile(duo + take)), Nil)
    assertEquals(modes(compile(duo + take), "take"), List(ParamMode.Transfer))

  test("partial field moves at branch joins and through type parameters"):
    val split =
      "fn main(c: bool) -> () with Console =\n    let pair = Duo.Duo(Handle.Handle(5), Handle.Handle(7))\n" +
        "    if c:\n        pair.first.release()\n    else:\n        pair.second.release()\n    ()\n"
    assertEquals(errors(compile(duo + split)), List(DiagCode.E072))
    val same =
      "fn main(c: bool) -> () with Console =\n    let pair = Duo.Duo(Handle.Handle(5), Handle.Handle(7))\n" +
        "    if c:\n        pair.first.release()\n    else:\n        pair.first.release()\n    pair.second.release()\n"
    assertEquals(errors(compile(duo + same)), Nil)

    /** `fst` drops the second part: only values without obligations may be passed. */
    val fst = compile(duo + "fn fst(p: Duo of T) -> T = p.first\nfn main() -> u64 = fst(Duo.Duo(1, 2))\n")
    assertEquals(errors(fst), Nil)
    assertEquals(modes(fst, "fst"), List(ParamMode.Duplicate))
    assertEquals(
      errors(compile(duo +
        "fn fst(p: Duo of T) -> T = p.first\nfn bad() -> Handle = fst(Duo.Duo(Handle.Handle(1), Handle.Handle(2)))\n")),
      List(DiagCode.E072)
    )

  test("release may discharge the owned fields of self through selection"):
    val holder =
      "data Holder:\n    Holder(h: Handle)\nHolder satisfies Resource of Console:\n    fn release = self.h.release()\n"
    assertEquals(errors(compile(holder)), Nil)
    val half =
      "data Two:\n    Two(a: Handle, b: Handle)\nTwo satisfies Resource of Console:\n    fn release = self.a.release()\n"
    assertEquals(errors(compile(half)), List(DiagCode.E072))

  test("an owner moved by a function whose row can abort needs its cleanup: an abort before the move cleans it"):
    val fail = "fn boom() -> () with Fail of String = Fail.fail(\"no\")\n"
    val u = compile(
      fail + "fn forward(consume x: T) -> () with Fail of String =\n    boom()\n    discard(x)\n" +
        "fn pass(consume x: T) -> () = discard(x)\n"
    )
    assertEquals(errors(u), Nil)
    assertEquals(modes(u, "forward"), List(ParamMode.Transfer))
    assertEquals(cleanups(u, "forward"), List("T"))

    /** `identity` and `exchange`, which cannot abort, still transfer with no cleanup (first test). */
    assertEquals(cleanups(u, "identity"), Nil)

    /** A concrete owner's release effect must be declared by a function that can abort before moving it. */
    val sink = "fn sink(consume h: Handle) -> () with Console = h.release()\n"
    assertEquals(
      errors(compile(fail + sink +
        "fn f() -> () with Console + Fail of String =\n    let h = Handle.Handle(1)\n    boom()\n    sink(h)\n")),
      Nil
    )
    assertEquals(
      errors(compile(fail + "fn f(consume h: Handle) -> Handle with Fail of String =\n    boom()\n    h\n")),
      List(DiagCode.E080)
    )
    assertEquals(errors(compile("fn f(consume h: Handle) -> Handle =\n    h\n")), Nil)

  test("a scope whose cleanup can abort needs the cleanup of the owned result it yields, which then is undelivered"):
    val tagged = "effect Tag:\n    fn tag() -> ()\ndata Tagged:\n    Tagged(n: u64)\n" +
      "Tagged satisfies Resource of Tag:\n    fn release = Tag.tag()\n"
    def make(row: String) = tagged +
      s"fn f() -> Tagged with $row =\n    let h = Handle.Handle(1)\n    Tagged.Tagged(2)\n"
    assertEquals(errors(compile(make("Console + Fail of String"))), List(DiagCode.E080))
    assertEquals(errors(compile(make("Console + Tag + Fail of String"))), Nil)

    /** A row that cannot abort delivers its result whatever the cleanups do. */
    assertEquals(errors(compile(make("Console"))), Nil)

  test("generic abort sources: a callback row, a type parameter's cleanup and wrappers need the cleanup they expose"):
    val fail = "fn boom() -> () with Fail of String = Fail.fail(\"no\")\n"

    /** Wrappers come first: the inference does not depend on declaration order. */
    val generic =
      "fn wrapHold(consume x: T, f: () -> () with E) -> T with E = hold(x, f)\n" +
        "fn wrapKeep(consume x: T, consume y: U) -> T = keep(x, y)\n" +
        "fn hold(consume x: T, f: () -> () with E) -> T with E =\n    f()\n    x\n" +
        "fn keep(consume x: T, consume y: U) -> T = x\n" +
        "fn later(consume x: T, f: () -> () with E) -> T with E =\n    let y = x\n    f()\n    y\n" +
        "fn keepTwo(consume x: T, consume y: U, consume z: V) -> (T, U) = (x, y)\n" +
        /** No abort while the owner is held: moved first, borrowed, or a row that cannot abort. */
        "fn apply(consume x: T, f: (T) -> U with E) -> U with E = f(x)\n" +
        "fn peek(x: T, f: () -> () with E) -> () with E = f()\n" +
        "fn logged(consume x: T, f: () -> () with Console) -> T with Console =\n    f()\n    x\n" +
        "fn caught(consume x: T) -> T =\n    handle boom():\n        Fail.fail(_e) => ()\n    x\n"
    val u = compile(fail + generic)
    assertEquals(errors(u), Nil)
    for n <- List("hold", "wrapHold", "later") do assertEquals(cleanups(u, n), List("T"), n)
    for n <- List("keep", "wrapKeep") do assertEquals(cleanups(u, n), List("T", "U"), n)
    assertEquals(cleanups(u, "keepTwo"), List("T", "U", "V"))
    for n <- List("apply", "peek", "logged", "caught", "identity", "exchange") do assertEquals(cleanups(u, n), Nil, n)

    /** The inferred cleanup reaches callers: a concrete owner's release effects must be declared where it can abort. */
    val call = "fn f() -> Handle with Fail of String = hold(Handle.Handle(1), boom)\n"
    assertEquals(errors(compile(fail + generic + call)), List(DiagCode.E080))
    assertEquals(errors(compile(fail + generic + call.replace("with Fail", "with Console + Fail"))), Nil)
    assertEquals(
      errors(compile(fail + generic + "fn g() -> Handle = keep(Handle.Handle(1), 2)\n")),
      List(DiagCode.E080)
    )
    assertEquals(errors(compile(fail + generic + "fn g() -> u64 = keep(1, 2)\n")), Nil)

  test("a finished operand waits for the ones after it: where those can abort, it needs its cleanup"):
    val two = "data Two of A:\n    Two(a: A, b: A)\n" +
      "fn open(n: u64) -> Handle with Fail of String = if n == 3: Fail.fail(\"no\") else: Handle.Handle(n)\n"
    def make(row: String, value: String) = compile(two + s"fn f(m: u64) -> Two of Handle$row = $value\n")
    val aborts = " with Fail of String"
    for value <- List("Two.Two(open(1), open(3))", "Two.Two(Handle.Handle(1), open(3))") do
      assertEquals(errors(make(aborts, value)), List(DiagCode.E080), value)
      assertEquals(errors(make(s"$aborts + Console", value)), Nil, value)

    /** A checked operator may abort as a call does. Without an abort after it, the first one needs nothing. */
    assertEquals(errors(make(" with Overflow", "Two.Two(Handle.Handle(1), Handle.Handle(m + 1))")), List(DiagCode.E080))
    assertEquals(errors(make("", "Two.Two(Handle.Handle(1), Handle.Handle(2))")), Nil)
    assertEquals(errors(make(aborts, "Two.Two(open(3), Handle.Handle(1))")), Nil)

    /** In generic code the call that waits, and the value moved into it, give `Cleanup of B`. */
    val u = compile(
      two + "fn both(t: Two of A, f: A -> B) -> Two of B = Two.Two(f(t.a), f(t.b))\n" +
        "fn named(t: Two of A, f: A -> B) -> Two of B =\n    let x = f(t.a)\n    Two.Two(x, f(t.b))\n" +
        "fn once(t: Two of A, f: A -> B) -> (B, u64) = (f(t.a), 1)\n" +
        "fn g(t: Two of u64) -> Two of Handle with Fail of String = both(t, (i) -> open(i))\n"
    )
    assertEquals(errors(u), List(DiagCode.E080), u.diagnostics.toString)
    for n <- List("both", "named") do assert(cleanups(u, n).contains("B"), n)
    assert(!cleanups(u, "once").contains("B"))

    /** A member is given `Cleanup` for each type parameter of its own, so an own `map` holds results as a function does. */
    val mapped = "Two satisfies Functor:\n    fn map(f: Part -> B) = Two.Two(f(self.a), f(self.b))\n"
    def map(row: String, f: String) =
      errors(compile(two + mapped + s"fn g(t: Two of u64) -> Two of Handle$row = t.map((i) -> $f)\n"))
    assertEquals(map(aborts, "open(i)"), List(DiagCode.E080))
    assertEquals(map(s"$aborts + Console", "open(i)"), Nil)

    /** As at a call of a function, the evidence is asked for though this `f` does not abort. */
    assertEquals(map("", "Handle.Handle(i)"), List(DiagCode.E080))
    assertEquals(map(" with Console", "Handle.Handle(i)"), Nil)

  test("a member that the compiler makes needs the cleanup of the results it holds while its function can abort"):
    val open = "fn open(n: u64) -> Handle with Fail of String = if n == 3: Fail.fail(\"no\") else: Handle.Handle(n)\n"
    def calls(result: String, value: String) =
      List(" with Fail of String", " with Fail of String + Console").map(row =>
        errors(compile(open + s"fn f(xs: List of u64) -> $result$row = $value\n"))
      )
    for (result, value) <- List(
        "List of Handle" -> "xs.map((i) -> open(i))",
        "List of Handle" -> "List.unfold(4, (i, build) -> if i == 0: List.Nil else: List.Cons(open(i), build(i - 1)))"
      )
    do assertEquals(calls(result, value), List(List(DiagCode.E080), Nil), value)

    /** One result at a time is never held while the function runs again. */
    assertEquals(
      calls("Maybe of Handle", "xs.head().fold((i) -> Maybe.Just(open(i)), () -> Maybe.Nothing)"),
      List(Nil, Nil)
    )
    assertEquals(calls("Maybe of Handle", "Maybe.Just(3).map((i) -> open(i))"), List(Nil, Nil))

  test("a member of the prelude that may hand on a part of what it borrows takes no owner"):
    def of(value: String) = errors(compile(
      s"fn f(consume xs: List of Handle, consume m: Maybe of Handle) -> () with Console =\n    let _x = $value\n"
    ))
    for value <- List("xs.head()", "xs.tail()", "m.orElse(Maybe.Nothing)", "xs.head().fold((h) -> h.n, () -> 0)") do
      assertEquals(of(value).distinct, List(DiagCode.E072), value)
    assertEquals(of("m.fold((h) -> h, () -> Handle.Handle(3))"), Nil)
    assertEquals(errors(compile("fn f(xs: List of u64) -> List of u64 = xs.tail()\n")), Nil)

  test("a fold takes over the value it starts from"):
    val both = "fn f(xs: List of u64) -> Handle =\n    let h = Handle.Handle(1)\n" +
      "    let _n = xs.fold(h, (a, _) -> a)\n    h\n"
    assertEquals(errors(compile(both.replace("-> Handle", "-> Handle with Console"))), List(DiagCode.E072))

  test("an unfoldN takes no owner as its seed or as the value at its limit"):
    def grown(seed: String, end: String, first: String) = errors(compile(
      s"fn f() -> List of Handle with Console =\n    List.unfoldN(4, $seed, $end, (s, build) -> List.Cons($first, build(s)))\n"
    ))
    assertEquals(grown("1", "List.Nil", "Handle.Handle(s)"), Nil)
    assertEquals(grown("1", "List.Cons(Handle.Handle(2), List.Nil)", "Handle.Handle(s)"), List(DiagCode.E072))
    val seeded = "fn f() -> List of u64 with Console =\n" +
      "    List.unfoldN(4, Handle.Handle(1), List.Nil, (s, build) -> List.Cons(1, build(s)))\n"
    assertEquals(errors(compile(seeded)), List(DiagCode.E072))

  test("an abortive clause owns its payload: a transfer at `Fail.fail`, cleaned unless moved, moved once"):
    val run = "fn run() -> () with Fail of Handle = Fail.fail(Handle.Handle(9))\n"
    def clause(body: String, row: String = " with Console") =
      run + s"fn main() -> ()$row =\n    handle run():\n        Fail.fail(err) =>\n            $body\n"

    /** `Fail.fail` takes its argument: no cleanup in `run`, so its row needs no `Console`. */
    assertEquals(errors(compile(run)), Nil)
    assertEquals(errors(compile(clause("()"))), Nil)
    assertEquals(errors(compile(clause("discard(err)"))), Nil)
    assertEquals(errors(compile(clause("discard(err)\n            discard(err)"))), List(DiagCode.E072))

    /** The unused payload's release runs in the clause, so the enclosing function declares its effects; so do the
      * payloads a `Fail of Handle` may have suppressed on it (Rule Q7.6.b), a second `E080` at the clause.
      */
    assertEquals(errors(compile(clause("()", ""))).distinct, List(DiagCode.E080))

    /** A wildcard drops the payload at once; rethrowing moves it to the next handler. */
    assertEquals(
      errors(compile(run + "fn main() -> () =\n    handle run():\n        Fail.fail(_) => ()\n")).distinct,
      List(DiagCode.E080)
    )

    /** As for any owner moved under an abortive written row, the clause binder's cleanup effects are declared. */
    val rethrow = run +
      "fn inner() -> () with Console + Fail of Handle =\n    handle run():\n        Fail.fail(err) => Fail.fail(err)\n"
    assertEquals(errors(compile(rethrow)), Nil)
    assertEquals(errors(compile(rethrow.replace("Console + ", ""))).distinct, List(DiagCode.E080))

  test(
    "suppressed payloads (Rule Q7.6.b): released by the receiving clause, so `payload()` only borrows; E080 even unread"
  ):
    val src =
      "data H:\n    H(n: u64)\n" +
        "H satisfies Resource of Console:\n    fn release = ()\n" +
        "data R:\n    R(n: u64)\n" +
        "R satisfies Resource of (Fail of H):\n    fn release = Fail.fail(H.H(self.n))\n" +
        "data Keep:\n    Keep(h: H)\n" +
        "fn work() -> () with Fail of H =\n    let r = R.R(2)\n    Fail.fail(H.H(1))\n" +
        "fn take(consume h: H) -> () with Console = h.release()\n" +
        "fn proj(e: SuppressedFailure) -> Maybe of T = e.payload()\n"
    def clause(body: String, row: String = " with Console", extra: String = "") =
      compile(src + extra + s"fn main() -> ()$row =\n    handle work():\n        Fail.fail(err) =>\n" +
        body.linesIterator.map("            " + _).mkString("\n") + "\n")
    def inspect(use: String) =
      clause("match Fail.suppressed():\n    Cons(e, _) =>\n        match (e.payload() is Maybe of H):\n" +
        s"            Just(h) => $use\n            Nothing => ()\n    Nil => ()")

    /** Reads: a field, again through an alias of the entry and of the projection. */
    assertEquals(errors(inspect("let n = h.n")), Nil)
    assertEquals(
      errors(clause("match Fail.suppressed():\n    Cons(e, _) =>\n        let f = e\n" +
        "        let m = (f.payload() is Maybe of H)\n        let k = m\n        match k:\n" +
        "            Just(h) => let n = h.n\n            Nothing => ()\n    Nil => ()")),
      Nil
    )

    /** A consuming use of the borrow: a release, a transfer, a rethrow, a constructor that stores it. */
    for use <- List("h.release()", "take(h)", "let k = Keep.Keep(h)") do
      assertEquals(errors(inspect(use)), List(DiagCode.E072), use)
    val rethrow = "fn inner() -> () with Console + Fail of H =\n    handle work():\n        Fail.fail(err) =>\n" +
      "            match Fail.suppressed():\n                Cons(e, _) =>\n" +
      "                    match (e.payload() is Maybe of H):\n                        Just(h) => Fail.fail(h)\n" +
      "                        Nothing => ()\n                Nil => ()\n"
    assertEquals(errors(compile(src + rethrow)), List(DiagCode.E072))

    /** A closure that could run after the clause, a projection with no live clause behind it: a helper, an escaped
      * snapshot, a generic helper instantiated at an owner.
      */
    assertEquals(errors(inspect("let f = () -> h.n")), List(DiagCode.E085))
    assertEquals(
      errors(compile(src + "fn asH(e: SuppressedFailure) -> Maybe of H = e.payload()\n")),
      List(DiagCode.E085)
    )
    val escaped = "fn snap() -> List of SuppressedFailure with Console =\n    handle (work() is ()):\n" +
      "        Fail.fail(err) => Fail.suppressed()\n        return(_) => List.Nil\n" +
      "fn main() -> () with Console =\n    match snap():\n        Cons(e, _) =>\n" +
      "            match (e.payload() is Maybe of H):\n                Just(h) => ()\n                Nothing => ()\n" +
      "        Nil => ()\n"
    assertEquals(errors(compile(src + escaped)), List(DiagCode.E085))
    assertEquals(
      errors(clause("match Fail.suppressed():\n    Cons(e, _) =>\n        match (proj(e) is Maybe of H):\n" +
        "            Just(_) => ()\n            Nothing => ()\n    Nil => ()")),
      List(DiagCode.E085)
    )

    /** An ordinary instantiation of the generic projection stays valid. */
    assertEquals(
      errors(clause("match Fail.suppressed():\n    Cons(e, _) =>\n        match (proj(e) is Maybe of u64):\n" +
        "            Just(_) => ()\n            Nothing => ()\n    Nil => ()")),
      Nil
    )

    /** The receiving boundary needs the release effects of the payloads that may be suppressed, read or not. */
    assertEquals(errors(clause("discard(err)", "")).distinct, List(DiagCode.E080))
    assertEquals(errors(clause("take(err)")), Nil)

  test(
    "suppressed payloads leave through a partial handler and through calls: summaries to a fixpoint, E080 where received"
  ):
    val src =
      "data Code:\n    Code(n: u64)\n" +
        "data H:\n    H(n: u64)\n" +
        "H satisfies Resource of (Fail of Code):\n    fn release = ()\n" +
        "data R:\n    R(n: u64)\n" +
        "R satisfies Resource of (Fail of H):\n    fn release = Fail.fail(H.H(self.n))\n" +
        "fn work() -> () with Fail of H + Fail of String =\n    let r = R.R(2)\n    Fail.fail(\"p\")\n" +
        /** Catches `Fail of H` only: a `String` failure leaves with the `H` suppressed on it. */
        "fn inner() -> () with Fail of String + Fail of Code =\n    handle work():\n        Fail.fail(h: H) => ()\n" +
        "rec fn fwd(n: u64) -> () with Fail of String + Fail of Code + Diverge =\n" +
        "    if n == 0:\n        inner()\n    else:\n        back(n - 1)\n" +
        "rec fn back(n: u64) -> () with Fail of String + Fail of Code + Diverge = fwd(n)\n" +
        /** Catches both: nothing suppressed leaves it. */
        "fn total() -> () with Fail of Code =\n    handle work():\n        Fail.fail(h: H) => ()\n        Fail.fail(s: String) => ()\n" +
        "fn plain() -> () with Fail of String + Fail of Code =\n    total()\n    Fail.fail(\"q\")\n" +
        "fn ok() -> () =\n    handle plain():\n        Fail.fail(s: String) => ()\n        Fail.fail(c: Code) => ()\n"
    val top =
      "fn top() -> () with Diverge =\n    handle back(2):\n        Fail.fail(s: String) => ()\n        Fail.fail(c: Code) => ()\n"
    val u = compile(src)
    assertEquals(errors(u), Nil)
    def suppresses(fn: String) = summary(u, fn).suppresses.collect { case (_, Type.TypeRef(d, _)) => u.symbols(d).name }

    /** `work` itself: the failing release of `r` suppresses an `H` on its `String` failure. */
    for fn <- List("work", "inner", "fwd", "back") do assertEquals(suppresses(fn), List("H"), fn)
    for fn <- List("total", "plain", "ok") do assertEquals(suppresses(fn), Nil, fn)

    /** Each clause that receives a failure out of `back` releases the `H` that may be on it: its `Fail of Code`. */
    assertEquals(errors(compile(src + top)), List(DiagCode.E080, DiagCode.E080))
    assertEquals(errors(compile(src + top.replace("with Diverge", "with Fail of Code + Diverge"))), Nil)

  test(
    "suppressed payloads over type parameters: symbolic summaries, substituted at each call, bounded when they grow"
  ):
    val src =
      "data Code:\n    Code(n: u64)\n" +
        "data H:\n    H(n: u64)\n" +
        "H satisfies Resource of (Fail of Code):\n    fn release = ()\n" +
        "data Holder of T:\n    Holder(x: T)\n" +
        "data RG of T:\n    RG(x: T)\n" +
        "RG satisfies Resource of (Fail of Holder of T):\n    fn release = Fail.fail(Holder.Holder(self.x))\n" +
        "fn workG(consume x: T) -> () with Fail of Holder of T + Fail of String =\n    let r = RG.RG(x)\n    Fail.fail(\"p\")\n" +
        /** A partial, generic handler: the `Holder of T` suppressed on a `String` failure leaves with it. */
        "fn innerG(consume x: T) -> () with Fail of String =\n    handle workG(x):\n        Fail.fail(h: Holder of T) => ()\n" +
        "fn wrapG(consume x: T) -> () with Fail of String = innerG(x)\n" +
        /** A generic receiving clause: it releases `Holder of T`, so it needs `Cleanup of T`. */
        "fn recvG(consume x: T) -> () =\n    handle workG(x):\n        Fail.fail(s: String) => ()\n        Fail.fail(h: Holder of T) => ()\n" +
        "fn plain() -> () =\n    handle wrapG(5):\n        Fail.fail(s: String) => ()\n    recvG(6)\n"
    val u = compile(src)
    assertEquals(errors(u), Nil)
    def suppresses(fn: String) = summary(u, fn).suppresses.map((_, t) => t)
    val holderOfT = (fn: String) =>
      Type.TypeRef(u.symbols.scope("Holder"), List(Type.TypeRef(u.symbols.typeParamsOf(u.symbols.scope(fn)).head, Nil)))
    for fn <- List("workG", "innerG", "wrapG") do assertEquals(suppresses(fn), List(holderOfT(fn)), fn)
    assertEquals(cleanups(u, "recvG"), List("T"))

    /** At `H`, the clause that receives the `String` failure releases a suppressed `Holder of H`: its `Fail of Code`. */
    val top = "fn top() -> () =\n    handle wrapG(H.H(1)):\n        Fail.fail(s: String) => ()\n"
    assert(errors(compile(src + top)).nonEmpty && errors(compile(src + top)).forall(_ == DiagCode.E080))
    assertEquals(errors(compile(src + top.replace("top() -> ()", "top() -> () with Fail of Code"))), Nil)
    assertEquals(errors(compile(src + "fn r() -> () = recvG(H.H(1))\n")), List(DiagCode.E080))

    /** Polymorphic recursion that grows the payload type: the summaries settle at a bounded depth. */
    val grow = "rec fn grow(consume x: T, n: u64) -> () with Fail of String + Diverge =\n" +
      "    if n == 0:\n        innerG(x)\n    else:\n        grow(Holder.Holder(x), n - 1)\n"
    val g = compile(src + grow)
    assert(!g.diagnostics.exists(d => d.isError && d.code.toString.startsWith("E")), g.diagnostics)
    assert(summary(g, "grow").suppresses.nonEmpty)

  test("a release row naming `Cleanup of T` needs the cleanup effects of `T` at the actual type, not `Cleanup`"):
    val src =
      "data H of T:\n    H(n: u64, x: T)\n" +
        "H satisfies Resource of (Console + Cleanup of T):\n    fn release =\n        let _ = self.x\n        ()\n" +
        "data N:\n    Leaf\n    More(h: H of N)\n"
    assertEquals(errors(compile(src + "fn f() -> () with Console =\n    let _h = H.H(1, \"s\")\n")), Nil)
    assertEquals(errors(compile(src + "fn f() -> () with Console =\n    let _n = N.More(H.H(1, N.Leaf))\n")), Nil)
    assertEquals(errors(compile(src + "fn f() -> () =\n    let _h = H.H(1, \"s\")\n")), List(DiagCode.E080))

  test("a release row whose `Cleanup of X` grows at each level is expanded to a bound, then required as written"):
    val src =
      "data Pair of T:\n    Pair(a: T, b: T)\n" +
        "data G of T:\n    G(x: T)\n" +
        "G satisfies Resource of (Console + Cleanup of G of Pair of T):\n" +
        "    fn release =\n        let _ = self.x\n        ()\n" +
        "fn f() -> () with Console =\n    let _g = G.G(1)\n"
    assertEquals(errors(compile(src)), List(DiagCode.E080))

  test("a cleanup of an element that no bound names is `E080`, in a nested function too"):
    val count = "fn count(c: C is Folding of A) -> u64 = c.fold(0, (n, _) -> n.wrappingAdd(1))\n"
    def found(bound: String) =
      val via = s"fn via(d: D is $bound) -> u64 = count(d)\n"
      List(via, s"fn f() -> u64 =\n    ${via}    1\n").map(code => compile(count + code).diagnostics.filter(_.isError))
    found("Folding").foreach { ds =>
      assertEquals(ds.map(_.code), List(DiagCode.E080))
      assert(ds.head.message.startsWith("`via` cleans up values of type `A` of `count`"), ds)
    }
    found("Folding of B").foreach(ds => assertEquals(ds, Nil))
