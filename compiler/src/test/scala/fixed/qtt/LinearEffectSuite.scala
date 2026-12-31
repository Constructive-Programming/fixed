package fixed.qtt

import fixed.compileCode
import fixed.diagnostics.DiagCode

/** Rules E3.5.a–c and Q7.4: the linear resumption contract, path sensitivity, transitive
  * evidence, inference for ordinary handlers and callbacks.
  */
class LinearEffectSuite extends munit.FunSuite:

  private def codes(code: String): List[DiagCode] = compileCode(code).diagnostics.map(_.code)

  private val tick = "linear effect Tick:\n    fn tick -> ()\n"

  test("repeated operations are legal, and a direct tail resume on every path verifies"):
    val repeated = tick +
      "fn twice() -> () with Tick =\n    Tick.tick()\n    Tick.tick()\n" +
      "fn run() -> () =\n    handle twice():\n        Tick.tick() => resume(())\n"
    assertEquals(compileCode(repeated).diagnostics, Nil)
    val branches = tick +
      "effect Ask:\n    fn ask(c: bool) -> u64\n" +
      "fn run(c: bool) -> u64 =\n    handle (if c: Ask.ask(true) else: Ask.ask(false)):\n" +
      "        Ask.ask(x) => if x: resume(1) else: resume(2)\n"
    assertEquals(compileCode(branches).diagnostics.filter(_.code == DiagCode.E083), Nil)
    val matched = tick +
      "data S:\n    A\n    B\n" +
      "fn run(s: S) -> () =\n    handle (match s:\n        S.A => Tick.tick()\n        S.B => Tick.tick()\n    ):\n" +
      "        Tick.tick() =>\n            match s:\n                S.A => resume(())\n                S.B =>\n                    match s:\n                        S.A => resume(())\n                        S.B => resume(())\n"
    assertEquals(compileCode(matched).diagnostics.filter(_.code == DiagCode.E083), Nil)

  test("an abortive operation in a declared linear effect is E083 at the declaration"):
    val abortive = "linear effect Stop:\n    fn stop -> !\n"
    val ds = compileCode(abortive).diagnostics
    assertEquals(ds.map(_.code), List(DiagCode.E083))
    assertEquals(ds.head.span.start, abortive.indexOf("fn stop"))

  test("a clause must end in a direct tail resume on every reachable path"):
    val missing = tick + "fn run() -> () =\n    handle Tick.tick():\n        Tick.tick() => ()\n"
    assertEquals(codes(missing), List(DiagCode.E083))
    val nonTail = tick +
      "fn run() -> () =\n    handle Tick.tick():\n        Tick.tick() =>\n            resume(())\n            ()\n"
    assert(codes(nonTail).contains(DiagCode.E083))
    val branch = tick +
      "fn run(c: bool) -> () =\n    handle Tick.tick():\n        Tick.tick() =>\n            if c: resume(()) else: ()\n"
    assert(codes(branch).contains(DiagCode.E083))
    val guard =
      "linear effect Ask:\n    fn ask(c: bool) -> u64\n" +
        "fn run(c: bool) -> u64 =\n    handle Ask.ask(c):\n        Ask.ask(x) =>\n" +
        "            match c:\n                true if x => resume(1)\n                _ => 0\n"
    assert(codes(guard).contains(DiagCode.E083))
    val guardTail =
      "linear effect Ask:\n    fn ask(c: bool) -> u64\n" +
        "fn run(c: bool) -> u64 =\n    handle Ask.ask(c):\n        Ask.ask(x) =>\n" +
        "            match c:\n                true if x => resume(1)\n                _ => resume(2)\n"
    assertEquals(codes(guardTail).filter(_ == DiagCode.E083), Nil)

  test("capturing the continuation, even in a local closure, is E083; E072 is preserved"):
    val capture = tick +
      "fn run() -> () =\n    handle Tick.tick():\n        Tick.tick() =>\n" +
      "            let r = () -> resume(())\n            r()\n"
    val cs = codes(capture)
    assert(cs.contains(DiagCode.E083), cs)
    val nestedClosure = tick +
      "fn run() -> () =\n    handle Tick.tick():\n        Tick.tick() =>\n" +
      "            let r = () -> (() -> resume(()))\n            let g = r()\n            g()\n            resume(())\n"
    assert(codes(nestedClosure).contains(DiagCode.E083), compileCode(nestedClosure).diagnostics.toString)
    val twice = "effect Ask:\n    fn ask -> u64\n" +
      "fn run() -> u64 with Overflow =\n    handle Ask.ask:\n        Ask.ask => resume(1) + resume(2)\n"
    assertEquals(codes(twice), List(DiagCode.E072))

  test("evaluation before the tail resume must not abort, diverge or panic"):
    val overflow = tick +
      "fn bad(x: u8) -> () with Tick + Overflow =\n    handle Tick.tick():\n        Tick.tick() =>\n" +
      "            let y = x + 1\n            resume(())\n"
    assert(codes(overflow).contains(DiagCode.E083), compileCode(overflow).diagnostics.toString)
    val diverge = tick +
      "rec fn spin(n: u64) -> () with Diverge =\n    if n == 0: () else: spin(n)\n" +
      "fn run() -> () with Tick + Diverge =\n    handle Tick.tick():\n        Tick.tick() =>\n" +
      "            spin(0)\n            resume(())\n"
    assert(codes(diverge).contains(DiagCode.E083))
    val panic = tick +
      "fn run() -> () with Tick =\n    handle Tick.tick():\n        Tick.tick() =>\n" +
      "            let x = unreachable\n            resume(())\n"
    assert(codes(panic).contains(DiagCode.E083))
    val overflowCall = tick +
      "fn total(x: u64) -> u64 with Overflow =\n    x + 1\n" +
      "fn run() -> () with Tick + Overflow =\n    handle Tick.tick():\n        Tick.tick() =>\n" +
      "            let y = total(1)\n            resume(())\n"
    assert(codes(overflowCall).contains(DiagCode.E083), "a callee with residual Overflow is rejected")
    val pure = tick +
      "fn total(x: u64) -> u64 =\n    if x == 0: 0 else: x + 1\n" +
      "fn run() -> () with Tick =\n    handle Tick.tick():\n        Tick.tick() =>\n" +
      "            let y = total(1)\n            resume(())\n"
    assertEquals(codes(pure).filter(_ == DiagCode.E083), Nil)

  test("empty rows are not proof of totality, and TailResumptive is not proof of the contract"):
    val panicCall = tick +
      "fn boom() -> () = unreachable\n" +
      "fn run() -> () with Tick =\n    handle Tick.tick():\n        Tick.tick() =>\n" +
      "            let y = boom()\n            resume(())\n"
    assert(codes(panicCall).contains(DiagCode.E083))
    val tailKind = "effect Ask:\n    fn ask -> u64\n" +
      "fn run(c: bool) -> u64 =\n    handle Ask.ask:\n        Ask.ask => if c: resume(1) else: 2\n"
    val unit = compileCode(tailKind)
    assertEquals(unit.diagnostics, Nil)
    val handle = unit.tree.get match
      case fixed.ast.Trees.CompilationUnit(items, _) =>
        items.flatMap(fixed.ast.Trees.subtrees).collectFirst { case h: fixed.ast.Trees.HandleExpr => h }.get
      case _ => fail("no unit")
    assertEquals(unit.quantities.flatMap(_.handler(handle)), Some(HandlerKind.TailResumptive))
    val clause = handle.operationClauses.head
    assertEquals(unit.quantities.map(_.clauseVerified(clause)), Some(false))
    val unresolved = tick + "effect Ask:\n    fn ask -> u64\n" +
      "fn helper() -> u64 with Ask = Ask.ask\n" +
      "fn run() -> () with Tick + Ask =\n    handle Tick.tick():\n        Tick.tick() =>\n" +
      "            let y = helper()\n            resume(())\n"
    assert(codes(unresolved).contains(DiagCode.E083))
    val callback = tick +
      "fn apply(f: () -> ()) -> () = f()\nfn harmless() -> () = ()\n" +
      "fn run() -> () with Tick =\n    handle Tick.tick():\n        Tick.tick() =>\n" +
      "            apply(() -> harmless())\n            resume(())\n"
    assertEquals(codes(callback).filter(_ == DiagCode.E083), Nil)
    val badCallback = tick +
      "fn apply(f: () -> ()) -> () = f()\n" +
      "fn run() -> () with Tick =\n    handle Tick.tick():\n        Tick.tick() =>\n" +
      "            apply(() -> unreachable)\n            resume(())\n"
    assert(codes(badCallback).contains(DiagCode.E083))

  test("a locally handled abortive computation returns normally, and row subtraction alone is not proof"):
    val safe = tick +
      "fn safe(x: u8) -> u8 =\n    handle (x + 1):\n        Overflow.overflow() => 0\n" +
      "fn run(x: u8) -> () with Tick =\n    handle Tick.tick():\n        Tick.tick() =>\n" +
      "            let y = safe(x)\n            resume(())\n"
    assertEquals(codes(safe).filter(_ == DiagCode.E083), Nil)
    val unsafe = tick +
      "fn unsafe(x: u8) -> u8 =\n    handle (x + 1):\n        Overflow.overflow() => unreachable\n" +
      "fn run(x: u8) -> () with Tick =\n    handle Tick.tick():\n        Tick.tick() =>\n" +
      "            let y = unsafe(x)\n            resume(())\n"
    assert(codes(unsafe).contains(DiagCode.E083))
    val console = tick +
      "use std.io.Console\n" +
      "fn run() -> () with Tick + Console =\n    handle Tick.tick():\n        Tick.tick() =>\n" +
      "            Console.printLine(\"x\")\n            resume(())\n"
    assert(codes(console).contains(DiagCode.E083), "Console is not reclassified as linear")

  test("latent callbacks count only when invoked; unknown callbacks need evidence"):
    val latent = tick +
      "fn run() -> () with Tick =\n    handle Tick.tick():\n        Tick.tick() =>\n" +
      "            let f = () -> unreachable\n            resume(())\n"
    assertEquals(codes(latent).filter(_ == DiagCode.E083), Nil)
    val invoked = tick +
      "fn run() -> () with Tick =\n    handle Tick.tick():\n        Tick.tick() =>\n" +
      "            let f = () -> unreachable\n            f()\n            resume(())\n"
    assert(codes(invoked).contains(DiagCode.E083))
    val known = tick +
      "fn apply(f: () -> u64) -> u64 = f()\n" +
      "fn run() -> () with Tick =\n    handle Tick.tick():\n        Tick.tick() =>\n" +
      "            let y = apply(() -> 7)\n            resume(())\n"
    assertEquals(codes(known).filter(_ == DiagCode.E083), Nil)
    val unknown = tick +
      "fn apply(f: () -> u64) -> u64 = f()\n" +
      "fn run(f: () -> u64) -> () with Tick =\n    handle Tick.tick():\n        Tick.tick() =>\n" +
      "            let y = apply(f)\n            resume(())\n"
    assert(codes(unknown).contains(DiagCode.E083))

  test("ordinary effect clauses infer linearity locally; failure leaves them general with no diagnostic"):
    val inferred = "effect Ask:\n    fn ask -> u64\n" +
      "fn run() -> u64 =\n    handle Ask.ask:\n        Ask.ask => resume(1)\n" +
      "fn twice() -> u64 with Ask + Overflow = Ask.ask + Ask.ask\n" +
      "fn go() -> u64 with Overflow =\n    handle twice():\n        Ask.ask => resume(2)\n"
    val ok = compileCode(inferred)
    assertEquals(ok.diagnostics, Nil)
    val verifiedClause = ok.tree match
      case Some(fixed.ast.Trees.CompilationUnit(items, _)) =>
        items.collect { case f: fixed.ast.Trees.FnDecl => f }.flatMap(f => fixed.ast.Trees.subtrees(f)).collectFirst {
          case h: fixed.ast.Trees.HandleExpr => h.operationClauses.head
        }
      case _ => None
    assert(ok.quantities.exists(_.clauseVerified(verifiedClause.get)))
    val general = "effect Ask:\n    fn ask -> u64\n" +
      "fn run() -> u64 with Overflow =\n    handle Ask.ask:\n        Ask.ask => resume(1) + resume(2)\n"
    assertEquals(codes(general), List(DiagCode.E072), "ordinary E072 is preserved, no E083")
    val local = tick +
      "effect Ask:\n    fn ask -> u64\n" +
      "fn run() -> () with Tick =\n    handle Tick.tick():\n        Tick.tick() =>\n" +
      "            let v = handle Ask.ask:\n                Ask.ask => resume(3)\n" +
      "            resume(())\n"
    assertEquals(
      codes(local).filter(_ == DiagCode.E083),
      Nil,
      "a locally discharged ordinary effect with a verified clause"
    )
    val badLocal = tick +
      "effect Ask:\n    fn ask -> u64\n" +
      "fn run() -> () with Tick + Overflow =\n    handle Tick.tick():\n        Tick.tick() =>\n" +
      "            let v = handle Ask.ask:\n                Ask.ask => resume(3) + 1\n" +
      "            resume(())\n"
    assert(codes(badLocal).contains(DiagCode.E083), "row subtraction alone is not proof")

  private val tickAsk = "linear effect Ask:\n    fn ask -> u64\n"

  test("actual satisfaction methods, defaults, statics and operators are resolved and checked"):
    val capBad = tickAsk +
      "cap Read:\n    fn read -> u64\ndata Box(x: u64)\nBox satisfies Read:\n    fn read = unreachable(\"bad read\")\n" +
      "fn run(b: Box) -> u64 =\n    handle Ask.ask:\n        Ask.ask() => resume(b.read())\n"
    assert(codes(capBad).contains(DiagCode.E083), codes(capBad))
    val capGood = tickAsk +
      "cap Read:\n    fn read -> u64\ndata Box(x: u64)\nBox satisfies Read:\n    fn read = 7\n" +
      "fn run(b: Box) -> u64 =\n    handle Ask.ask:\n        Ask.ask() => resume(b.read())\n"
    assert(!codes(capGood).contains(DiagCode.E083), codes(capGood))

    val defaultBad = tickAsk +
      "cap Value:\n    fn value -> u64 = unreachable(\"bad default\")\ndata Box(x: u64)\nBox satisfies Value\n" +
      "fn run(b: Box) -> u64 =\n    handle Ask.ask:\n        Ask.ask() => resume(b.value())\n"
    assert(codes(defaultBad).contains(DiagCode.E083), codes(defaultBad))
    val defaultGood = tickAsk +
      "cap Value:\n    fn value -> u64 = 7\ndata Box(x: u64)\nBox satisfies Value\n" +
      "fn run(b: Box) -> u64 =\n    handle Ask.ask:\n        Ask.ask() => resume(b.value())\n"
    assert(!codes(defaultGood).contains(DiagCode.E083), codes(defaultGood))

    val staticBad = tickAsk +
      "cap Maker:\n    Self.fn make(x: u64) -> Self\ndata Box(x: u64)\nBox satisfies Maker:\n    Self.fn make(x: u64) = unreachable(\"bad static\")\n" +
      "fn run() -> u64 =\n    handle Ask.ask:\n        Ask.ask() =>\n            let b = Box.make(1)\n            resume(0)\n"
    assert(codes(staticBad).contains(DiagCode.E083), compileCode(staticBad).diagnostics.toString)
    val staticGood = tickAsk +
      "cap Maker:\n    Self.fn make(x: u64) -> Self\ndata Box(x: u64)\nBox satisfies Maker:\n    Self.fn make(x: u64) -> Self = Box.Box(x)\n" +
      "fn run() -> u64 =\n    handle Ask.ask:\n        Ask.ask() =>\n            let b = Box.make(1)\n            resume(0)\n"
    assert(!codes(staticGood).contains(DiagCode.E083), codes(staticGood))

    val eqBad = tickAsk +
      "data Box(x: u64)\nBox satisfies Eq:\n    fn eq(other: Box) = unreachable(\"bad eq\")\n" +
      "    assume prop reflexive\n    assume prop symmetric\n    assume prop transitive\n" +
      "fn run(a: Box, b: Box) -> u64 =\n    handle Ask.ask:\n        Ask.ask() => resume(if a == b: 1 else: 0)\n"
    assert(codes(eqBad).contains(DiagCode.E083), codes(eqBad))
    val eqGood = tickAsk +
      "data Box(x: u64)\nBox satisfies Eq:\n    fn eq(other: Box) = true\n" +
      "fn run(a: Box, b: Box) -> u64 =\n    handle Ask.ask:\n        Ask.ask() => resume(if a == b: 1 else: 0)\n"
    assert(!codes(eqGood).contains(DiagCode.E083), codes(eqGood))

  test("invoked callback parameters of resolved methods are checked, latent ones are not"):
    val invokedBad = tickAsk +
      "cap Run:\n    fn run(f: () -> ()) -> ()\ndata Box(x: u64)\nBox satisfies Run:\n    fn run(f: () -> ()) = f()\n" +
      "fn go(b: Box) -> u64 =\n    handle Ask.ask:\n        Ask.ask() =>\n            b.run(() -> unreachable(\"bad callback\"))\n            resume(0)\n"
    assert(codes(invokedBad).contains(DiagCode.E083), compileCode(invokedBad).diagnostics.toString)
    val latentGood = tickAsk +
      "cap Run:\n    fn run(f: () -> ()) -> ()\ndata Box(x: u64)\nBox satisfies Run:\n    fn run(f: () -> ()) = ()\n" +
      "fn go(b: Box) -> u64 =\n    handle Ask.ask:\n        Ask.ask() =>\n            b.run(() -> unreachable(\"latent callback\"))\n            resume(0)\n"
    assert(!codes(latentGood).contains(DiagCode.E083), codes(latentGood))

  test("inference is not a global property of an operation seen elsewhere"):
    val base = tickAsk +
      "effect Other:\n    fn other -> u64\n\nfn ambient() -> u64 with Other =\n    handle Ask.ask():\n        Ask.ask() => resume(Other.other())\n"
    assert(codes(base).contains(DiagCode.E083), codes(base))
    val withUnrelated = base +
      "\nfn unrelated() -> u64 =\n    handle Other.other():\n        Other.other() => resume(42)\n"
    assert(codes(withUnrelated).contains(DiagCode.E083), codes(withUnrelated))

  test("derived field methods and static defaults are resolved, and unknown type-parameter methods are conservative"):
    val derivedBad = tickAsk +
      "data Bad(x: u64)\nBad satisfies Show:\n    fn show = unreachable(\"bad show\")\n" +
      "data Outer(b: Bad)\n" +
      "fn run(o: Outer) -> u64 =\n    handle Ask.ask:\n        Ask.ask() =>\n            let s = o.show()\n            resume(0)\n"
    assert(codes(derivedBad).contains(DiagCode.E083), codes(derivedBad))
    val derivedGood = tickAsk +
      "data Bad(x: u64)\nBad satisfies Show:\n    fn show = \"bad\"\n" +
      "data Outer(b: Bad)\n" +
      "fn run(o: Outer) -> u64 =\n    handle Ask.ask:\n        Ask.ask() =>\n            let s = o.show()\n            resume(0)\n"
    assert(!codes(derivedGood).contains(DiagCode.E083), codes(derivedGood))

    val staticDefaultBad = tickAsk +
      "cap Maker:\n    Self.fn mk(x: u64) -> Self = unreachable(\"bad default static\")\n" +
      "data D(x: u64)\nD satisfies Maker\n" +
      "fn run() -> u64 =\n    handle Ask.ask:\n        Ask.ask() =>\n            let d = D.mk(1)\n            resume(0)\n"
    assert(codes(staticDefaultBad).contains(DiagCode.E083), codes(staticDefaultBad))
    val staticDefaultGood = tickAsk +
      "cap Maker:\n    Self.fn mk(x: u64) -> Self = D.D(x)\n" +
      "data D(x: u64)\nD satisfies Maker\n" +
      "fn run() -> u64 =\n    handle Ask.ask:\n        Ask.ask() =>\n            let d = D.mk(1)\n            resume(0)\n"
    assert(!codes(staticDefaultGood).contains(DiagCode.E083), codes(staticDefaultGood))

    val unknownParam = tick +
      "cap Read:\n    fn read -> u64\n" +
      "fn readIt(x: T is Read) -> () with Tick =\n    handle Tick.tick():\n        Tick.tick() =>\n            let v = x.read()\n            resume(())\n"
    assert(codes(unknownParam).contains(DiagCode.E083), codes(unknownParam))

  private val recursionBase =
    "linear effect Ask:\n    fn ask -> u64\n" +
      "data N:\n    Z\n    S(n: N)\n"

  test("recursive summaries are context-sensitive for changed callbacks and nested captures"):
    val changed = recursionBase +
      "rec fn walk(n: N, cb: () -> u64) -> u64 = match n:\n" +
      "    N.Z => cb()\n" +
      "    N.S(rest) => walk(rest, () -> unreachable(\"callback changed\"))\n" +
      "fn main() -> u64 =\n" +
      "    handle Ask.ask():\n" +
      "        Ask.ask() => resume(walk(N.S(N.Z), () -> 1))\n"
    assert(codes(changed).contains(DiagCode.E083), codes(changed))
    val safe = recursionBase +
      "rec fn walk(n: N, cb: () -> u64) -> u64 = match n:\n" +
      "    N.Z => cb()\n" +
      "    N.S(rest) => walk(rest, () -> 2)\n" +
      "fn main() -> u64 =\n" +
      "    handle Ask.ask():\n" +
      "        Ask.ask() => resume(walk(N.S(N.Z), () -> 1))\n"
    assertEquals(codes(safe).filter(_ == DiagCode.E083), Nil, codes(safe))
    val nested = recursionBase +
      "rec fn walk(n: N, cb: () -> u64) -> u64 = match n:\n" +
      "    N.Z => cb()\n" +
      "    N.S(rest) => walk(rest, () -> cb())\n"
    val nestedSafe = nested +
      "fn main() -> u64 =\n" +
      "    handle Ask.ask():\n" +
      "        Ask.ask() => resume(walk(N.S(N.Z), () -> 1))\n"
    assertEquals(codes(nestedSafe).filter(_ == DiagCode.E083), Nil, codes(nestedSafe))
    val nestedBad = nested +
      "fn main() -> u64 =\n" +
      "    handle Ask.ask():\n" +
      "        Ask.ask() => resume(walk(N.S(N.Z), () -> unreachable(\"bad nested capture\")))\n"
    assert(codes(nestedBad).contains(DiagCode.E083), codes(nestedBad))

  test("mutual recursion and enclosing function recursion keep changed contexts"):
    val mutualBad = recursionBase +
      "rec fn left(n: N, cb: () -> u64) -> u64 = match n:\n" +
      "    N.Z => cb()\n" +
      "    N.S(rest) => right(rest, () -> unreachable(\"mutual callback\"))\n" +
      "rec fn right(n: N, cb: () -> u64) -> u64 = match n:\n" +
      "    N.Z => cb()\n" +
      "    N.S(rest) => left(rest, cb)\n" +
      "fn main() -> u64 =\n" +
      "    handle Ask.ask():\n" +
      "        Ask.ask() => resume(left(N.S(N.Z), () -> 1))\n"
    assert(codes(mutualBad).contains(DiagCode.E083), codes(mutualBad))
    val mutualSafe = mutualBad.replace("() -> unreachable(\"mutual callback\")", "() -> 2")
    assertEquals(codes(mutualSafe).filter(_ == DiagCode.E083), Nil, codes(mutualSafe))
    val enclosingBad = recursionBase +
      "rec fn walk(n: N, cb: () -> u64) -> u64 = match n:\n" +
      "    N.Z => cb()\n" +
      "    N.S(rest) =>\n" +
      "        handle Ask.ask():\n" +
      "            Ask.ask() => resume(walk(rest, () -> unreachable(\"enclosing callback\")))\n" +
      "fn main() -> u64 =\n" +
      "    handle Ask.ask():\n" +
      "        Ask.ask() => resume(walk(N.S(N.Z), () -> 1))\n"
    assert(codes(enclosingBad).contains(DiagCode.E083), codes(enclosingBad))
    val enclosingSafe = enclosingBad.replace("() -> unreachable(\"enclosing callback\")", "() -> 2")
    assert(codes(enclosingSafe).filter(_ == DiagCode.E083) == Nil, codes(enclosingSafe))
    val localBad = recursionBase +
      "fn main() -> u64 =\n" +
      "    rec fn walk(n: N, cb: () -> u64) -> u64 = match n:\n" +
      "        N.Z => cb()\n" +
      "        N.S(rest) => walk(rest, () -> unreachable(\"local callback\"))\n" +
      "    handle Ask.ask():\n" +
      "        Ask.ask() => resume(walk(N.S(N.Z), () -> 1))\n"
    assert(codes(localBad).contains(DiagCode.E083), codes(localBad))
    val localSafe = localBad.replace("() -> unreachable(\"local callback\")", "() -> 2")
    assertEquals(codes(localSafe).filter(_ == DiagCode.E083), Nil, codes(localSafe))

  test("ordinary inferred clauses use the same recursive summaries"):
    val ordinaryBad = "effect Ask:\n    fn ask -> u64\n" +
      "data N:\n    Z\n    S(n: N)\n" +
      "rec fn walk(n: N, cb: () -> u64) -> u64 = match n:\n" +
      "    N.Z => cb()\n" +
      "    N.S(rest) => walk(rest, () -> unreachable(\"changed\"))\n" +
      "fn main() -> u64 =\n" +
      "    handle Ask.ask():\n" +
      "        Ask.ask() => resume(walk(N.S(N.Z), () -> 1))\n"
    val badUnit = compileCode(ordinaryBad)
    assertEquals(badUnit.diagnostics.map(_.code).filter(_ == DiagCode.E072), Nil)
    val badClause = badUnit.tree.get match
      case fixed.ast.Trees.CompilationUnit(items, _) =>
        items.collect { case f: fixed.ast.Trees.FnDecl => f }.flatMap(f => fixed.ast.Trees.subtrees(f)).collectFirst {
          case h: fixed.ast.Trees.HandleExpr => h.operationClauses.head
        }
      case _ => None
    assertEquals(badUnit.quantities.map(_.clauseVerified(badClause.get)), Some(false))
    val ordinarySafe = ordinaryBad.replace("() -> unreachable(\"changed\")", "() -> 2")
    val safeUnit = compileCode(ordinarySafe)
    val safeClause = safeUnit.tree.get match
      case fixed.ast.Trees.CompilationUnit(items, _) =>
        items.collect { case f: fixed.ast.Trees.FnDecl => f }.flatMap(f => fixed.ast.Trees.subtrees(f)).collectFirst {
          case h: fixed.ast.Trees.HandleExpr => h.operationClauses.head
        }
      case _ => None
    assertEquals(safeUnit.diagnostics.map(_.code), List(DiagCode.W117))
    assertEquals(safeUnit.quantities.map(_.clauseVerified(safeClause.get)), Some(true))

  private def diamond(leaf: String, levels: Int = 23): String =
    val base = "linear effect Ask:\n    fn ask -> u64\n"
    val leafDecl = s"fn f0(b: bool) -> u64 = $leaf\n"
    val rest = (1 to levels).map { i =>
      val prev = i - 1
      s"fn f$i(b: bool) -> u64 = if b: f$prev(false) else: f$prev(true)\n"
    }.mkString
    base + leafDecl + rest +
      s"fn run(b: bool) -> u64 =\n    handle Ask.ask():\n        Ask.ask() => resume(f$levels(b))\n"

  test("diamond call graphs deduplicate summaries before they grow, preserving distinct causes"):
    val safe = diamond("1")
    assertEquals(codes(safe).filter(_ == DiagCode.E083), Nil)
    val bad = diamond("unreachable(\"bad leaf\")")
    val unit = compileCode(bad)
    val failing = unit.diagnostics.filter(_.code == DiagCode.E083)
    assertEquals(failing.size, 1, failing.toString)
    assertEquals(failing.head.span.start, bad.indexOf("unreachable"))

    val distinctCode = tickAsk +
      "fn leaf(b: bool) -> u64 = if b: unreachable(\"left\") else: unreachable(\"right\")\n" +
      "fn run(b: bool) -> u64 =\n    handle Ask.ask():\n        Ask.ask() => resume(leaf(b))\n"
    val distinct = compileCode(distinctCode).diagnostics.filter(_.code == DiagCode.E083)
    assertEquals(
      distinct.map(_.span.start).sorted,
      List(distinctCode.indexOf("unreachable(\"left\")"), distinctCode.indexOf("unreachable(\"right\")")),
      distinct.toString
    )

  test("cyclic locally handled summaries keep diagnostic growth bounded and still report E083"):
    val cyclic = "linear effect Ask:\n    fn ask -> u8\n" +
      "data N:\n    Z\n    S(n: N)\n" +
      "rec fn loop(n: N, x: u8) -> u8 =\n" +
      "    match n:\n" +
      "        N.Z =>\n" +
      "            handle (x + 1):\n" +
      "                Overflow.overflow() => unreachable(\"base\")\n" +
      "        N.S(rest) =>\n" +
      "            handle (x + 1):\n" +
      "                Overflow.overflow() => loop(rest, x)\n" +
      "fn main(x: u8) -> u8 =\n" +
      "    handle Ask.ask():\n" +
      "        Ask.ask() => resume(loop(N.S(N.Z), x))\n"
    val unit = compileCode(cyclic)
    val ds = unit.diagnostics.filter(_.code == DiagCode.E083)
    assert(ds.nonEmpty, unit.diagnostics.toString)
    assert(ds.size <= 6, s"${ds.size} diagnostics: ${ds.map(_.message).mkString(" | ")}")
    assert(ds.map(_.span.start).distinct.size >= 2, ds.toString)
    assert(ds.forall(_.message.length < 300), ds.map(_.message.length).max.toString)
    assert(!unit.diagnostics.exists(_.message.contains("did not converge")), unit.diagnostics.toString)

  test("a failure is reported once, however many local handlers a cycle of calls wraps it in"):
    val n = 8
    val fns = (0 until n).map(i =>
      s"rec fn f$i(x: u8) -> u8 with Diverge =\n    handle (x + 1):\n        Overflow.overflow() =>\n            " +
        s"if x == $i: unreachable(\"$i\") else: if x == 9: f${(i + 1) % n}(x) else: f${(i + 3) % n}(x)\n"
    ).mkString
    val cyclic = "linear effect Ask:\n    fn ask -> u8\n" + fns +
      "fn main(x: u8) -> u8 with Diverge =\n    handle Ask.ask():\n        Ask.ask() => resume(f0(x))\n"
    val ds = compileCode(cyclic).diagnostics.filter(_.code == DiagCode.E083)
    val panics = ds.filter(_.message.contains("unreachable"))
    assertEquals(panics.map(_.span.start).distinct.size, n, compileCode(cyclic).diagnostics.mkString("\n"))
    assertEquals(panics.size, n, panics.mkString("\n"))
