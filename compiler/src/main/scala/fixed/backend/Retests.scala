package fixed.backend

import fixed.backend.Expr.Let

/** Removes the bounds test of `at` and `set` where an earlier read of the same array and index passed (`spec/stdlib.md`
  * Rule S4.16.h), with a test or proved in range. An `at` that fails leaves the function before what follows it ([[Aborts]]), and an array's size never
  * changes, so where the second call runs its index is in range.
  */
private[backend] object Retests:

  /** An element test's array and index. */
  private type Passed = Set[(Atom, Atom)]

  private val At = "fx_array_at_(.*)".r
  private val Get = "fx_array_get_(.*)".r
  private val Set_ = "fx_array_set_(.*)".r

  def apply(f: Fn): Fn = f.copy(body = go(f.body, Set.empty))

  private def go(e: Expr, passed: Passed): Expr = e match
    case Let(x, Rhs.Call(At(w), a :: i :: rest, true), b) =>
      val call =
        if passed((a, i)) then Rhs.Call(s"fx_array_get_$w", a :: i :: rest.drop(2), runtime = true)
        else Rhs.Call(s"fx_array_at_$w", a :: i :: rest, runtime = true)
      Let(x, call, go(b, passed + (a -> i)))
    case Let(x, read @ Rhs.Call(Get(_), a :: i :: _, true), b) => Let(x, read, go(b, passed + (a -> i)))
    case Let(x, Rhs.Call(Set_(w), a :: i :: v :: rest, true), b) if passed((a, i)) =>
      val size = rest.drop(2)
      val width = size.headOption.getOrElse(Atom.IntC(Arrays.width(w), CType.Int(64, signed = true)))
      val stored = Rhs.Call(s"fx_array_put_$w", x :: i :: v :: size, runtime = true)
      val written = Let(Atom.Var(s"${x.name}.put", CType.Unit), stored, go(b, passed))
      Let(x, Rhs.Call("fx_array_own", List(a, width), runtime = true), written)
    case Let(x, rhs, b)  => Let(x, rhs.mapBranches(go(_, passed)), go(b, passed))
    case Expr.Dup(x, b)  => Expr.Dup(x, go(b, passed))
    case Expr.Drop(x, b) => Expr.Drop(x, go(b, passed))
    case Expr.Ret(_)     => e
