package fixed.backend

import fixed.backend.Expr.Let

/** Checked abort for abortive effect operations (slice §4.6). `fx_abort` records the effect and
  * its payload; after every call that may reach it, the caller tests `fx_aborting` and returns a
  * zero of its result type, so drops still run on the way out. A `Catch` call (a `handle`
  * subject) is not tested: the handler inspects the flag itself.
  *
  * ponytail: tests after every user call, closure call and branch once the program aborts anywhere;
  * effect rows could limit the tests to calls whose row holds an abortive effect.
  */
object Aborts:

  /** The runtime call that tests, after a call that may abort, whether the program is aborting. */
  val test = "fx_aborting"

  /** The runtime calls that record an abort: an operation's, and an arithmetic operation's performed by name. */
  def records(f: String): Boolean = f == "fx_abort" || f == "fx_abort_arith"

  /** `arithmetic`: a checked integer operation aborts too, to a `handle` of an arithmetic effect
    * that code `main` reaches installs ([[Arith]], `Backend.handles`); without one, a failed check
    * ends the program and needs no test.
    */
  def apply(fns: List[Fn], arithmetic: Boolean = false): List[Fn] =
    if !fns.exists(f => aborts(f.body, arithmetic)) then fns
    else
      val ids = Iterator.from(1)
      fns.map(f => f.copy(body = go(f.body, f.ret, ids, arithmetic)))

  /** The functions of `fns` proved unable to abort (`spec/memory_management.md` §7.1, holes): no
    * abort, no call of a closure or a table entry (its callee unknown), and calls only of proved
    * functions, recursive ones included (the greatest fixed point); all, where nothing aborts.
    */
  def total(fns: List[Fn], arithmetic: Boolean): Set[String] =
    val bodies = fns.map(f => f.name -> Core.lets(f.body)).toMap
    val proved = (s: Set[String]) => s.filter(f => !bodies(f).exists((_, rhs) => leaves(rhs, s, arithmetic)))
    if fns.exists(f => aborts(f.body, arithmetic)) then Core.fix(bodies.keySet)(proved) else bodies.keySet

  /** Whether `rhs` itself, not its branches, may abort, given the functions `total` proved so far. */
  private def leaves(rhs: Rhs, total: Set[String], arithmetic: Boolean): Boolean =
    rhs match
      case Rhs.Call(f, _, false)     => !total(f)
      case Rhs.Catch(f, _)           => !total(f)
      case _: Rhs.If | _: Rhs.Switch => false
      case _                         => mayAbort(rhs, arithmetic)

  private def go(e: Expr, rt: CType, ids: Iterator[Int], arithmetic: Boolean): Expr =
    e match
      case Let(x, rhs, body) =>
        val inner = rhs.mapBranches(go(_, x.ctype, ids, arithmetic))
        val rest = go(body, rt, ids, arithmetic)
        val test = mayAbort(rhs, arithmetic) && !passesThrough(rhs, x, body)
        Let(x, inner, if test then check(rt, rest, ids.next()) else rest)
      case Expr.Dup(x, b)  => Expr.Dup(x, go(b, rt, ids, arithmetic))
      case Expr.Drop(x, b) => Expr.Drop(x, go(b, rt, ids, arithmetic))
      case Expr.Ret(_)     => e

  private def check(rt: CType, rest: Expr, n: Int): Expr =
    val flag: Atom.Var = Atom.Var(s"aborting.$n", CType.Bool)
    val out: Atom.Var = Atom.Var(s"exit.$n", rt)
    Let(
      flag,
      Rhs.Call(test, Nil, runtime = true),
      Let(out, Rhs.If(flag, Expr.Ret(Atom.UnitC), rest), Expr.Ret(out))
    )

  /** Whether `x = rhs` is returned as it is and needs no test: on abort a user function, a closure,
    * a table entry or a branch already returns a zero, which is then returned unchanged; a runtime
    * call (`fx_abort`) keeps its test. Without the test a call stays in tail position, where
    * `EmitLLVM` turns a self call into a jump.
    */
  private def passesThrough(rhs: Rhs, x: Atom.Var, body: Expr): Boolean =
    body == Expr.Ret(x) &&
      (rhs match
        case Rhs.Call(_, _, runtime) => !runtime
        case _                       => true)

  private def mayAbort(rhs: Rhs, arithmetic: Boolean): Boolean =
    rhs match
      case Rhs.Call(f, _, runtime)                                           => !runtime || Aborts.records(f)
      case _: Rhs.CallClosure | _: Rhs.CallTable | _: Rhs.If | _: Rhs.Switch => true
      case Rhs.Prim(op, _)                                                   => arithmetic && checks(op)
      case _                                                                 => false

  /** Whether `op` checks its operands at run time: a check that fails aborts to a handler. */
  private def checks(op: PrimOp): Boolean =
    op match
      case _: PrimOp.Checked | PrimOp.Saturating(PrimOp.Div, _) => true
      case _                                                    => false

  private def aborts(e: Expr, arithmetic: Boolean): Boolean =
    Core.lets(e).exists {
      case (_, Rhs.Call(f, _, true)) if Aborts.records(f) => true
      case (_, Rhs.Prim(op, _))                           => arithmetic && checks(op)
      case _                                              => false
    }
