package fixed.typer

import fixed.compileCode
import fixed.util.DiagCode

/** Handler evidence confinement (`spec/effects.md` Rules E5.5.a, E5.5.b and E7.8): a closure that
  * captured a handler's evidence must not outlive the handler's installation (`E085`).
  */
class ConfinementSuite extends munit.FunSuite:

  private val log = "use std.io.Console\n\neffect Log:\n    fn write(msg: String) -> ()\n\n"

  private val later = "fn later(f: () -> ()) -> List of (() -> ()) = List.Cons(f, List.Nil)\n\n"

  private def diagnostics(code: String) = compileCode(code).diagnostics

  private def errors(code: String): List[DiagCode] = diagnostics(code).filter(_.isError).map(_.code)

  /** `code` compiles without an error (a warning such as `W021` is allowed). */
  private def assertClean(code: String): Unit =
    val failed = diagnostics(code).filter(_.isError).map(d => (d.code, d.message))
    assertEquals(failed, Nil)

  test("Rule E5.5.b: the review's example is E085 at the closure, with a hint and class 14"):
    val code = log + later +
      "fn bad() -> List of (() -> ()) with Console =\n" +
      "    handle later(() -> Log.write(\"late\")):\n" +
      "        Log.write(m) => resume(Console.printLine(m))\n"
    val found = diagnostics(code).filter(_.code == DiagCode.E085)
    assertEquals(found.size, 1)
    val d = found.head
    assert(d.isError)
    assertEquals(d.span.start, code.indexOf("() -> Log.write(\"late\")"), "the closure that captured the evidence")
    assertEquals(d.message, "closure outlives the handler of `Log`")
    assert(d.suggestion.exists(_.contains("() -> () with Log")), d.suggestion)
    assertEquals(DiagCode.E085.errorClass, 14)

  test("Rule E5.5.b: an alias and a nested closure carry the capture out of the handler"):
    val alias = log + later +
      "fn bad() -> List of (() -> ()) with Console =\n" +
      "    handle (do:\n        let r = () -> Log.write(\"late\")\n        later(r)):\n" +
      "        Log.write(m) => resume(Console.printLine(m))\n"
    assertEquals(errors(alias), List(DiagCode.E085))
    val nested = log + later +
      "fn bad() -> List of (() -> ()) with Console =\n" +
      "    handle (do:\n        let r = () -> Log.write(\"late\")\n        let s = () -> r()\n        later(s)):\n" +
      "        Log.write(m) => resume(Console.printLine(m))\n"
    assertEquals(errors(nested), List(DiagCode.E085))

  test("Rule E5.5.b: a container and a return clause carry the capture out of the handler"):
    val box = "data Box:\n    Box(f: () -> ())\n\n"
    val container = log + box +
      "fn bad() -> Box with Console =\n" +
      "    handle (do:\n        Log.write(\"x\")\n        Box.Box(() -> Log.write(\"late\"))):\n" +
      "        Log.write(m) => resume(Console.printLine(m))\n"
    assertEquals(errors(container), List(DiagCode.E085))
    val returned = log +
      "fn bad() -> (() -> ()) with Log =\n" +
      "    handle (do:\n        Log.write(\"x\")\n        let f = () -> Log.write(\"late\")\n        f):\n" +
      "        Log.write(m) => resume(())\n        return(v) => v\n"
    assertEquals(errors(returned), List(DiagCode.E085))

  test("Rule E5.5.b: a callback to an effectful callee that may take a function leaves the handler"):
    val async = "effect Async:\n    fn spawn(f: () -> ()) -> ()\n\n" +
      "fn run(f: () -> ()) -> () with Async = Async.spawn(f)\n\n"
    val code = log + async +
      "fn bad() -> () with Async + Console =\n" +
      "    handle (run(() -> Log.write(\"x\"))):\n" +
      "        Log.write(m) => resume(Console.printLine(m))\n"
    assertEquals(errors(code), List(DiagCode.E085))

  test("Rule E5.5.b: an operation argument of an effect handled outside leaves the inner handler"):
    val outer = "effect Outer:\n    fn op(f: () -> ()) -> ()\n\n"
    val code = log + outer +
      "fn bad() -> () with Outer + Console =\n" +
      "    handle (do:\n        handle (Outer.op(() -> Log.write(\"late\"))):\n" +
      "            Log.write(m) => resume(Console.printLine(m))\n        ()):\n" +
      "        Outer.op(f) => resume(())\n"
    assertEquals(errors(code), List(DiagCode.E085))

  test("Rule E5.5.b: a pure higher-order call that cannot keep the callback is safe"):
    val map = "fn map(xs: List of A, f: A -> B) -> List of B = List.Nil\n\n"
    val logLen = "fn logLen(s: String) -> u64 with Log =\n    Log.write(s)\n    0\n\n"
    val ok = log + logLen + map +
      "fn ok(xs: List of String) -> List of u64 with Console =\n" +
      "    handle map(xs, (s) -> logLen(s)):\n" +
      "        Log.write(m) => resume(Console.printLine(m))\n"
    assertClean(ok)
    val compose = "fn compose(f: A -> B, g: B -> C) -> (A) -> C = (x) -> g(f(x))\n\n"
    val alsoOk = log + "fn logId(s: String) -> String with Log =\n    Log.write(s)\n    s\n\n" + logLen + compose +
      map +
      "fn alsoOk(xs: List of String) -> List of u64 with Console =\n" +
      "    handle (do:\n        let h = compose((s) -> logId(s), (s) -> logLen(s))\n        map(xs, h)):\n" +
      "        Log.write(m) => resume(Console.printLine(m))\n"
    assertClean(alsoOk)

  test("Rule E5.5.b: a callback invoked inside the handler is safe"):
    val apply = "fn apply(f: () -> ()) -> () = f()\n\n"
    val code = log + apply +
      "fn safe() -> () with Console =\n" +
      "    handle apply(() -> Log.write(\"x\")):\n" +
      "        Log.write(m) => resume(Console.printLine(m))\n"
    assertClean(code)

  test("Rule E5.5.a: a callback supplied at a row-typed parameter captures nothing"):
    val typed = "fn later(f: () -> () with Log) -> List of (() -> () with Log) = List.Cons(f, List.Nil)\n\n"
    val code = log + typed +
      "fn safe() -> List of (() -> () with Log) with Console =\n" +
      "    handle later(() -> Log.write(\"late\")):\n" +
      "        Log.write(m) => resume(Console.printLine(m))\n"
    assertClean(code)

  test("Rule E5.5.b: a capture of a nested handler that stays there is safe"):
    val inner = "effect Inner:\n    fn ping -> ()\n\n"
    val apply = "fn apply(f: () -> ()) -> () = f()\n\n"
    val code = log + inner + apply +
      "fn safe() -> () with Console =\n" +
      "    handle (handle apply(() -> Inner.ping):\n" +
      "              Inner.ping() => resume(())):\n" +
      "        Log.write(m) => resume(Console.printLine(m))\n"
    assertClean(code)

  test("Rule E5.5.b: a capture created and discarded is not an invocation"):
    val code = log +
      "fn safe() -> () with Console =\n" +
      "    handle (do:\n        let _ = () -> Log.write(\"x\")\n        ()):\n" +
      "        Log.write(m) => resume(Console.printLine(m))\n"
    assertClean(code)

  test("Rule E5.5.b: a named callee's row is a boundary capture when its result can hold a closure"):
    val build = "fn build() -> List of (() -> ()) with Log = later(() -> Log.write(\"late\"))\n\n"
    val bad = log + later + build +
      "fn bad() -> List of (() -> ()) =\n" +
      "    handle build():\n" +
      "        Log.write(m) => resume(())\n"
    val found = diagnostics(bad).filter(_.code == DiagCode.E085)
    assertEquals(found.size, 1)
    assertEquals(found.head.span.start, bad.lastIndexOf("build()"), "the call whose row supplies the evidence")
    assertEquals(found.head.message, "closure outlives the handler of `Log`")
    assert(found.head.suggestion.exists(_.contains("keep the closure inside")), found.head.suggestion)
    val consumed = log + later + build +
      "fn safe() -> bool =\n" +
      "    handle (match build():\n" +
      "              List.Nil => false\n" +
      "              List.Cons(_, _) => true):\n" +
      "        Log.write(m) => resume(())\n"
    assertClean(consumed)
    val dropped = log + later + build +
      "fn safe() -> () =\n" +
      "    handle (do:\n        let _ = build()\n        ()):\n" +
      "        Log.write(m) => resume(())\n"
    assertClean(dropped)

  test("Rule E5.5.b: a match consumes its scrutinee, so a temporary list does not escape"):
    val code = log + later +
      "fn ok() -> bool =\n" +
      "    handle (match later(() -> Log.write(\"late\")):\n" +
      "              List.Nil => false\n" +
      "              List.Cons(_, _) => true):\n" +
      "        Log.write(m) => resume(())\n"
    assertClean(code)

  test("Rule E5.5.b: a named callee whose result cannot hold a closure is not a boundary capture"):
    val logLen = "fn logLen2() -> u64 with Log =\n    Log.write(\"x\")\n    0\n\n"
    val code = log + logLen +
      "fn safe() -> u64 =\n" +
      "    handle logLen2():\n" +
      "        Log.write(m) => resume(())\n"
    assertClean(code)
    val make = "fn make() -> (() -> ()) with Log = () -> Log.write(\"late\")\n\n"
    val used = log + make +
      "fn safe() -> () =\n" +
      "    handle (do:\n        let f = make()\n        f()):\n" +
      "        Log.write(m) => resume(())\n"
    assertClean(used)

  test("Rule E5.5.b: an operation's clause parameter forwards a capture to an outside operation"):
    val effects = "effect Inner:\n    fn op(f: () -> ()) -> ()\n\neffect Outer:\n    fn op2(f: () -> ()) -> ()\n\n"
    val bad = log + effects +
      "fn bad() -> () with Outer =\n" +
      "    handle (handle Inner.op(() -> Log.write(\"x\")):\n" +
      "              Inner.op(f) => Outer.op2(f)):\n" +
      "        Log.write(m) => resume(())\n"
    assertEquals(errors(bad), List(DiagCode.E085))
    val dropped = log + effects +
      "fn safe() -> () =\n" +
      "    handle (handle Inner.op(() -> Log.write(\"x\")):\n" +
      "              Inner.op(f) => ()):\n" +
      "        Log.write(m) => resume(())\n"
    assertClean(dropped)

  test("Rule E5.5.b: a value delivered to the handler's own operation can escape through its clause"):
    val stash =
      "use std.io.Console\n\neffect Log:\n    fn write(msg: String) -> ()\n    fn stash(f: () -> ()) -> ()\n\n"
    val bad = stash +
      "fn bad() -> (() -> ()) =\n" +
      "    handle (do:\n        Log.stash(() -> Log.write(\"x\"))\n        ()):\n" +
      "        Log.stash(g) => g\n" +
      "        Log.write(m) => resume(())\n" +
      "        return(v) => () -> ()\n"
    assertEquals(errors(bad), List(DiagCode.E085))
    val safe = stash +
      "fn safe() -> (() -> ()) =\n" +
      "    handle (do:\n        Log.stash(() -> Log.write(\"x\"))\n        ()):\n" +
      "        Log.stash(g) => resume(())\n" +
      "        Log.write(m) => resume(())\n" +
      "        return(v) => () -> ()\n"
    assertClean(safe)

  test("Rule E5.5.b: aliases, local wrappers and thunks propagate a callee's boundary capture"):
    val build = "fn build() -> List of (() -> ()) with Log = later(() -> Log.write(\"late\"))\n\n"
    val alias = log + later + build +
      "fn bad() -> List of (() -> ()) =\n" +
      "    let alias = build\n" +
      "    handle alias():\n" +
      "        Log.write(m) => resume(())\n"
    assertEquals(errors(alias), List(DiagCode.E085))
    val local = log + later + build +
      "fn bad() -> List of (() -> ()) =\n" +
      "    fn wrap() -> List of (() -> ()) with Log = build()\n" +
      "    handle wrap():\n" +
      "        Log.write(m) => resume(())\n"
    assertEquals(errors(local), List(DiagCode.E085))
    val thunk = log + later + build +
      "fn bad() -> List of (() -> ()) =\n" +
      "    handle (do:\n" +
      "        let thunk = () -> build()\n" +
      "        thunk()):\n" +
      "        Log.write(m) => resume(())\n"
    assertEquals(errors(thunk), List(DiagCode.E085))
    val pure = log + later +
      "fn build() -> List of (() -> ()) with Log =\n" +
      "    Log.write(\"now\")\n" +
      "    later(() -> ())\n\n" +
      "fn safe() -> List of (() -> ()) =\n" +
      "    handle build():\n" +
      "        Log.write(m) => resume(())\n"
    assertClean(pure)

  test("Rule E5.5.b: an inner handler that does not intercept the effect still sees the boundary capture"):
    val build = "fn build() -> List of (() -> ()) with Log = later(() -> Log.write(\"late\"))\n\n"
    val other = "effect Other:\n    fn op() -> ()\n\n"
    val code = log + later + build + other +
      "fn bad() -> List of (() -> ()) =\n" +
      "    handle (handle build():\n" +
      "              Other.op() => resume(())):\n" +
      "        Log.write(m) => resume(())\n"
    assertEquals(errors(code), List(DiagCode.E085))

  test("Rule E5.5.b: a definition forwards a captured closure to an operation of an outside effect"):
    val sink = "effect Sink:\n    fn put(f: () -> ()) -> ()\n\n"
    val make = "fn make() -> () with Log + Sink =\n    Sink.put(() -> Log.write(\"late\"))\n\n"
    val bad = log + sink + make +
      "fn bad() -> () with Sink =\n" +
      "    handle make():\n" +
      "        Log.write(m) => resume(())\n"
    assertEquals(errors(bad), List(DiagCode.E085))
    val safe = log + sink + make +
      "fn safe() -> () =\n" +
      "    handle (handle make():\n" +
      "              Sink.put(g) => resume(())):\n" +
      "        Log.write(m) => resume(())\n"
    assertClean(safe)
    val returns = log + sink + make +
      "fn bad() -> (() -> ()) with Sink =\n" +
      "    handle (handle make():\n" +
      "              Sink.put(g) => g\n" +
      "              return(v) => () -> ()):\n" +
      "        Log.write(m) => resume(())\n"
    assertEquals(errors(returns), List(DiagCode.E085))

  test("Rule E5.5.b: a handler inside a lambda's own definition is checked"):
    val build = "fn build() -> List of (() -> ()) with Log = later(() -> Log.write(\"late\"))\n\n"
    val bad = log + later + build +
      "fn bad() -> List of (() -> ()) =\n" +
      "    let get = () -> handle build():\n" +
      "        Log.write(m) => resume(())\n" +
      "    get()\n"
    assertEquals(errors(bad), List(DiagCode.E085))
    val pure = log + later +
      "fn pureBuild() -> List of (() -> ()) with Log =\n" +
      "    Log.write(\"now\")\n" +
      "    later(() -> ())\n\n" +
      "fn safe() -> List of (() -> ()) =\n" +
      "    let get = () -> handle pureBuild():\n" +
      "        Log.write(m) => resume(())\n" +
      "    get()\n"
    assertClean(pure)

  test("Rule E5.5.b: a nested lambda and a local function are their own definitions"):
    val build = "fn build() -> List of (() -> ()) with Log = later(() -> Log.write(\"late\"))\n\n"
    val nested = log + later + build +
      "fn bad() -> List of (() -> ()) =\n" +
      "    let outer = () -> (() -> handle build():\n" +
      "        Log.write(m) => resume(()))()\n" +
      "    outer()\n"
    assertEquals(errors(nested), List(DiagCode.E085))
    val local = log + later + build +
      "fn bad() -> List of (() -> ()) =\n" +
      "    let get = () ->\n" +
      "        fn inner() -> List of (() -> ()) =\n" +
      "            handle build():\n" +
      "                Log.write(m) => resume(())\n" +
      "        inner()\n" +
      "    get()\n"
    assertEquals(errors(local), List(DiagCode.E085))

  test("Rule E5.5.b: a lambda's inner handler is not attributed to an enclosing handler"):
    val build = "fn build() -> List of (() -> ()) with Log = later(() -> Log.write(\"late\"))\n\n"
    val code = log + later + build +
      "fn bad() -> List of (() -> ()) =\n" +
      "    handle (() -> handle build():\n" +
      "                Log.write(m) => resume(()))():\n" +
      "        Log.write(m) => resume(())\n"
    val found = diagnostics(code).filter(_.code == DiagCode.E085)
    assertEquals(found.size, 1)
    assertEquals(found.head.span.start, code.lastIndexOf("build()"), "the inner handler's subject")
