package fixed.backend

import fixed.backend.Atom.Var
import fixed.backend.Expr.Let

/** Removes the bounds test of `at` where an earlier read of the same array and index passed (`spec/stdlib.md`
  * Rule S4.16.h), with a test or proved in range (`proved`: by what no lane can run ahead of, [[Proofs.free]]). An `at`
  * that fails leaves the function before what follows it ([[Aborts]]), and an array's size never changes, so where the
  * second call runs its index is in range.
  */
private[backend] object Retests:

  /** An element test's array and index. */
  private type Passed = Set[(Atom, Atom)]

  private val Get = "fx_array_get_(.*)".r

  def apply(f: Fn, proved: Var => Boolean): Fn = f.copy(body = go(f.body, Set.empty)(using tests(f), proved))

  /** What each flag of `f` that compares an index with an array's size tests, as the prelude's `at` does. */
  private def tests(f: Fn): Map[Atom, (Atom, Atom)] =
    val lets = Core.lets(f.body)
    val sizes = lets.collect { case (n, Rhs.Call("fx_array_len", List(a), true)) => (n: Atom) -> a }.toMap
    lets.collect {
      case (in, Rhs.Prim(PrimOp.Lt, List(i, n))) if sizes.contains(n) => (in: Atom) -> (sizes(n), i)
    }.toMap

  private def go(e: Expr, passed: Passed)(using tests: Map[Atom, (Atom, Atom)], proved: Var => Boolean): Expr = e match
    case Let(x, Rhs.If(in, value, stop), b) if tests.contains(in) && Aborts.stops(stop) =>
      val now = passed + tests(in)
      if passed(tests(in)) then go(Aborts.followed(value, x, b), passed)
      else Let(x, Rhs.If(in, go(value, now), stop), go(b, now))
    case Let(x, read @ Rhs.Call(Get(_), a :: i :: _, true), b) if proved(x) =>
      Let(x, read, go(b, passed + (a -> i)))
    case Let(x, rhs, b)  => Let(x, rhs.mapBranches(go(_, passed)), go(b, passed))
    case Expr.Dup(x, b)  => Expr.Dup(x, go(b, passed))
    case Expr.Drop(x, b) => Expr.Drop(x, go(b, passed))
    case Expr.Ret(_)     => e
