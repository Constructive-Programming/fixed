package fixed.backend

import fixed.backend.Panics.Run

/** The internal may-panic analysis (`spec/type_system.md` Rule 7.4.b.1). */
class PanicsSuite extends munit.FunSuite:

  private val i64 = CType.Int(64, signed = false)
  private val boxed = CType.Boxed
  private val unit = CType.Unit
  private val zero = Atom.IntC(BigInt(0), i64)

  private def fn(name: String, params: List[Atom.Var], body: Expr): Fn =
    Fn(name, params, unit, body)

  private def panicBody(): Expr =
    val p: Atom.Var = Atom.Var("panic.value", unit)
    Expr.Let(p, Rhs.Panic("boom", discharged = false), Expr.Ret(p))

  private def dischargedBody(): Expr =
    val p: Atom.Var = Atom.Var("panic.value", unit)
    Expr.Let(p, Rhs.Panic("boom", discharged = true), Expr.Ret(p))

  private def direct(panics: Boolean): Fn =
    fn("direct", Nil, if panics then panicBody() else dischargedBody())

  private def caller(code: String, callee: String): Fn =
    val r: Atom.Var = Atom.Var("r", unit)
    fn(code, Nil, Expr.Let(r, Rhs.Call(callee, Nil, false), Expr.Ret(r)))

  test("a reachable panic is reported; a discharged one is not"):
    assert(Run(Map("direct" -> direct(panics = true))).callMayPanic("direct"))
    assert(!Run(Map("direct" -> direct(panics = false))).callMayPanic("direct"))

  test("known callbacks through a helper, a returned function value and a transitive call"):
    val cb = Fn("cb", List(Atom.Var("x", i64)), CType.Int(64, signed = false), panicBody())
    val safeCb = Fn("cb", List(Atom.Var("x", i64)), CType.Int(64, signed = false), Expr.Ret(Atom.Var("x", i64)))
    val f: Atom.Var = Atom.Var("f", boxed)
    val r: Atom.Var = Atom.Var("r", CType.Int(64, signed = false))
    val dispatch = Fn(
      "dispatch",
      List(f),
      CType.Int(64, signed = false),
      Expr.Let(r, Rhs.CallClosure(f, List(zero), false), Expr.Ret(r))
    )
    val wrapper = Fn(
      "wrapper",
      List(f),
      CType.Int(64, signed = false),
      Expr.Let(r, Rhs.Move(f), Expr.Ret(r))
    )
    val closure: Atom.Var = Atom.Var("closure", boxed)
    val g: Atom.Var = Atom.Var("g", boxed)
    val main = Fn(
      "main",
      Nil,
      CType.Int(64, signed = false),
      Expr.Let(
        closure,
        Rhs.Closure("cb", Nil),
        Expr.Let(
          g,
          Rhs.Call("wrapper", List(closure), false),
          Expr.Let(r, Rhs.CallClosure(g, List(zero), false), Expr.Ret(r))
        )
      )
    )
    val run = Run(Map("cb" -> cb, "dispatch" -> dispatch, "wrapper" -> wrapper, "main" -> main))
    assert(run.callMayPanic("main"))
    val safe = Run(Map("cb" -> safeCb, "dispatch" -> dispatch, "wrapper" -> wrapper, "main" -> main))
    assert(!safe.callMayPanic("main"))
    val viaDispatch = Run(Map("cb" -> cb, "dispatch" -> dispatch))
    assert(viaDispatch.callMayPanic("dispatch", List(Panics.FnVal("cb", Nil))))
    val viaDispatchSafe = Run(Map("cb" -> safeCb, "dispatch" -> dispatch))
    assert(!viaDispatchSafe.callMayPanic("dispatch", List(Panics.FnVal("cb", Nil))))
    val unknown = Run(Map("dispatch" -> dispatch))
    assert(unknown.callMayPanic("dispatch"))
    val trans = Run(Map("a" -> caller("a", "b"), "b" -> caller("b", "c"), "c" -> direct(panics = true)))
    assert(trans.callMayPanic("a"))
    val safeTrans = Run(Map("a" -> caller("a", "b"), "b" -> caller("b", "c"), "c" -> direct(panics = false)))
    assert(!safeTrans.callMayPanic("a"))

  test("unknown table calls and closures are conservative"):
    val table: Atom.Var = Atom.Var("table", CType.Table)
    val r: Atom.Var = Atom.Var("r", unit)
    val t = fn("t", List(table), Expr.Let(r, Rhs.CallTable(table, 0, Nil, false), Expr.Ret(r)))
    assert(Run(Map("t" -> t)).callMayPanic("t"))
    assert(Run(Map("t" -> t)).callMayPanic("t", List(Panics.UnknownVal)))

  test("mutual recursion is sound in both entry orders"):
    val ra: Atom.Var = Atom.Var("ra", unit)
    val rb: Atom.Var = Atom.Var("rb", unit)
    val a = Fn("a", Nil, unit, Expr.Let(ra, Rhs.Call("b", Nil, false), panicBody()))
    val b = Fn("b", Nil, unit, Expr.Let(rb, Rhs.Call("a", Nil, false), Expr.Ret(rb)))
    val fns = Map("a" -> a, "b" -> b)
    val fromA = Run(fns)
    assert(fromA.callMayPanic("a"))
    assert(fromA.callMayPanic("b"))
    val fromB = Run(fns)
    assert(fromB.callMayPanic("b"))
    assert(fromB.callMayPanic("a"))

    val sa =
      Fn("sa", Nil, unit, Expr.Let(Atom.Var("ra", unit), Rhs.Call("sb", Nil, false), Expr.Ret(Atom.Var("ra", unit))))
    val sb =
      Fn("sb", Nil, unit, Expr.Let(Atom.Var("rb", unit), Rhs.Call("sa", Nil, false), Expr.Ret(Atom.Var("rb", unit))))
    val safeFns = Map("sa" -> sa, "sb" -> sb)
    val safeFromA = Run(safeFns)
    assert(!safeFromA.callMayPanic("sa"))
    assert(!safeFromA.callMayPanic("sb"))
    val safeFromB = Run(safeFns)
    assert(!safeFromB.callMayPanic("sb"))
    assert(!safeFromB.callMayPanic("sa"))

  test("deep closure captures with different panic behaviour do not collide in the memo"):
    val env: Atom.Var = Atom.Var("env", boxed)
    val captured: Atom.Var = Atom.Var("captured", boxed)
    val result: Atom.Var = Atom.Var("result", i64)
    val wrap = Fn(
      "wrap",
      List(env),
      i64,
      Expr.Let(
        captured,
        Rhs.Field(env, Layout.closureCode),
        Expr.Let(result, Rhs.CallClosure(captured, Nil, false), Expr.Ret(result))
      )
    )
    val basePanic = Fn(
      "panicCb",
      List(Atom.Var("env", boxed)),
      i64,
      Expr.Let(Atom.Var("p", i64), Rhs.Panic("boom", false), Expr.Ret(zero))
    )
    val baseSafe = Fn("safeCb", List(Atom.Var("env", boxed)), i64, Expr.Ret(zero))
    val f: Atom.Var = Atom.Var("f", boxed)
    val apply = Fn(
      "apply",
      List(f),
      i64,
      Expr.Let(Atom.Var("r", i64), Rhs.CallClosure(f, Nil, false), Expr.Ret(Atom.Var("r", i64)))
    )
    def chain(inner: Panics.Val): Panics.Val = (0 until 5).foldLeft(inner)((v, _) => Panics.FnVal("wrap", List(v)))
    val safeChain = chain(Panics.FnVal("safeCb", Nil))
    val panicChain = chain(Panics.FnVal("panicCb", Nil))
    val fns = Map("apply" -> apply, "wrap" -> wrap, "safeCb" -> baseSafe, "panicCb" -> basePanic)
    val safeThenPanic = Run(fns)
    assert(!safeThenPanic.callMayPanic("apply", List(safeChain)))
    assert(safeThenPanic.callMayPanic("apply", List(panicChain)))
    val panicThenSafe = Run(fns)
    assert(panicThenSafe.callMayPanic("apply", List(panicChain)))
    assert(!panicThenSafe.callMayPanic("apply", List(safeChain)))

  test("growing recursive captures and branching captures are bounded and conservative"):
    val xs: Atom.Var = Atom.Var("xs", boxed)
    val f: Atom.Var = Atom.Var("f", boxed)
    val w: Atom.Var = Atom.Var("w", boxed)
    val out: Atom.Var = Atom.Var("out", i64)
    val r: Atom.Var = Atom.Var("r", i64)
    val base = Expr.Let(r, Rhs.CallClosure(f, List(zero), false), Expr.Ret(r))
    val recursive =
      Expr.Let(
        w,
        Rhs.Closure("wrap", List(f)),
        Expr.Let(r, Rhs.Call("walk", List(xs, w), false), Expr.Ret(r))
      )
    val walk = Fn(
      "walk",
      List(xs, f),
      i64,
      Expr.Let(out, Rhs.Switch(xs, List(0 -> base, 1 -> recursive)), Expr.Ret(out))
    )
    val env: Atom.Var = Atom.Var("env", boxed)
    val captured: Atom.Var = Atom.Var("captured", boxed)
    val wrap = Fn(
      "wrap",
      List(env),
      i64,
      Expr.Let(
        captured,
        Rhs.Field(env, Layout.closureCode),
        Expr.Let(r, Rhs.CallClosure(captured, List(zero), false), Expr.Ret(r))
      )
    )
    val safeCb = Fn("safeCb", List(env), i64, Expr.Ret(zero))
    val panicCb = Fn(
      "panicCb",
      List(env),
      i64,
      Expr.Let(Atom.Var("p", i64), Rhs.Panic("boom", false), Expr.Ret(zero))
    )
    val fns = Map("walk" -> walk, "wrap" -> wrap, "safeCb" -> safeCb, "panicCb" -> panicCb)
    assert(Run(fns).callMayPanic("walk", List(Panics.UnknownVal, Panics.FnVal("panicCb", Nil))))
    assert(Run(fns).callMayPanic("walk", List(Panics.UnknownVal, Panics.FnVal("safeCb", Nil))))
    def branch(leaf: Panics.Val, n: Int): Panics.Val = (0 until n).foldLeft(leaf)((v, _) =>
      Panics.FnVal("wrap", List(v, v))
    )
    val fVar: Atom.Var = Atom.Var("f", boxed)
    val apply = Fn(
      "apply",
      List(fVar),
      i64,
      Expr.Let(r, Rhs.CallClosure(fVar, Nil, false), Expr.Ret(r))
    )
    val withApply = fns + ("apply" -> apply)
    val wide = branch(Panics.FnVal("safeCb", Nil), 10)
    assert(Run(withApply).callMayPanic("apply", List(wide)))
    val widePanic = branch(Panics.FnVal("panicCb", Nil), 10)
    assert(Run(withApply).callMayPanic("apply", List(widePanic)))
