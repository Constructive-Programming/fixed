package fixed.backend

import scala.collection.mutable

import fixed.backend.Expr.Let

/** After a potentially abortive call, test the failure flag and return a placeholder so drops still run; a call of a
  * function proved unable to abort ([[total]]) needs no test. A handler inspects the flag itself after a `Catch`.
  */
object Aborts:

  /** The runtime call that tests, after a call that may abort, whether the program is aborting. */
  val test = "fx_aborting"

  /** The runtime calls that record an abort (effect, arithmetic, or UTF-8 decode), or after which one recorded
    * before a cleanup is pending again ([[Cleanups.rejoin]]).
    */
  def records(f: String): Boolean =
    Exports.imported(f) || f == "fx_abort" || f == "fx_abort_owned" || f == Cleanups.rejoin || f == "fx_abort_arith" ||
      f == "fx_abort_decode" || f == "fx_str_from_utf8" || f == "fx_read_line"

  /** Whether `e` does nothing but record an abort. */
  def fails(e: Expr): Boolean = e match
    case Let(_, Rhs.Call(f, _, true), Expr.Ret(_)) => always(f)
    case _                                         => false

  /** Whether `e` ends by an abort of its own, after which nothing runs: a branch that does leaves the function. */
  def stops(e: Expr): Boolean =
    e match
      case _ if fails(e)                                                                     => true
      case Let(_, rhs, _) if Core.branches(rhs).nonEmpty && Core.branches(rhs).forall(stops) => true
      case Let(_, _, b)                                                                      => stops(b)
      case Expr.Dup(_, b)                                                                    => stops(b)
      case Expr.Drop(_, b)                                                                   => stops(b)
      case Expr.Ret(_)                                                                       => false

  /** The runtime calls that always record an abort. */
  private val always = Set("fx_abort", "fx_abort_owned", "fx_abort_arith", "fx_abort_decode")

  /** `arithmetic`: a checked integer operation aborts too, to a `handle` of an arithmetic effect
    * that code `main` reaches installs, or that another package may ([[Arith]], `Backend.handles`); else a failed check
    * ends the program and needs no test. `open`: `fns` are a package, so a closure or a table that another gives it may
    * abort where no code of its own does.
    */
  def apply(fns: List[Fn], arithmetic: Boolean = false, open: Boolean = false): List[Fn] =
    if !fns.exists(f => aborts(f.body, arithmetic, open)) then fns
    else
      tested(fns, arithmetic, total(fns, arithmetic, open))

  /** `fns` with the tests, given the functions `total` of the program they belong to. */
  def tested(fns: List[Fn], arithmetic: Boolean, total: Set[String]): List[Fn] =
    val ids = Iterator.from(1)
    fns.map { f =>
      val known = Known(arithmetic, total)
      val body = go(f.body, f.ret, ids, known)
      f.copy(body = Needs.renamed(body, known.into.get))
    }

  /** What aborts: checked integer operations if `arithmetic`, and a call of a function that is not `total`. `into`: the
    * branches that took in what follows them, under the name of that ([[Needs]]).
    */
  final private case class Known(
      arithmetic: Boolean,
      total: Set[String],
      into: mutable.Map[String, String] = mutable.Map.empty
  )

  /** The functions of `fns` proved unable to abort (`spec/memory_management.md` §7.1, holes): no
    * abort, no call of a closure or a table entry (its callee unknown), and calls only of proved
    * functions, recursive ones included (the greatest fixed point); all, where nothing aborts.
    */
  def total(fns: List[Fn], arithmetic: Boolean, open: Boolean = false): Set[String] =
    val bodies = fns.map(f => f.name -> Core.lets(f.body)).toMap
    val proved = (s: Set[String]) => s.filter(f => !bodies(f).exists((_, rhs) => leaves(rhs, Known(arithmetic, s))))
    if fns.exists(f => aborts(f.body, arithmetic, open)) then Core.fix(bodies.keySet)(proved) else bodies.keySet

  /** Whether `rhs` itself, not its branches, may abort, given the functions `known` total so far. */
  private def leaves(rhs: Rhs, known: Known): Boolean =
    rhs match
      case Rhs.Catch(f, _)           => !known.total(f)
      case _: Rhs.If | _: Rhs.Switch => false
      case _                         => mayAbort(rhs, known)

  private def go(e: Expr, rt: CType, ids: Iterator[Int], known: Known): Expr =
    e match
      /** A cleanup under a flag it read itself: the abort was pending before the branch, and its test comes after. */
      case Let(flag, read @ Rhs.Call(`test`, _, true), Let(x, rhs @ Rhs.If(c, _, _), body)) if c == flag =>
        val inner = rhs.mapBranches(go(_, x.ctype, ids, known))
        Let(flag, read, Let(x, inner, tested(rhs, x, body, rt, ids, known, pending = true)))
      case Let(x, rhs @ Rhs.Call(f, _, true), Expr.Ret(_)) if always(f) => Let(x, rhs, Expr.Ret(Atom.UnitC))
      case Let(x, rhs, body) if body != Expr.Ret(x) && leavesOne(rhs)   =>
        val out: Atom.Var = Atom.Var(s"exit.0${ids.next()}", rt)
        known.into(x.name) = out.name
        val moved = rhs.mapBranches(b => go(if stops(b) then b else followed(b, x, body), rt, ids, known))
        Let(out, moved, Expr.Ret(out))
      case Let(x, rhs, body) =>
        val inner = rhs.mapBranches(go(_, x.ctype, ids, known))
        Let(x, inner, tested(rhs, x, body, rt, ids, known, pending = mayAbort(rhs, known)))
      case Expr.Dup(x, b)  => Expr.Dup(x, go(b, rt, ids, known))
      case Expr.Drop(x, b) => Expr.Drop(x, go(b, rt, ids, known))
      case Expr.Ret(_)     => e

  /** Whether one branch of `rhs` goes on and every other one ends by an abort: what follows then belongs to that branch,
    * and no test is needed to skip it.
    */
  private[backend] def leavesOne(rhs: Rhs): Boolean =
    val branches = Core.branches(rhs)
    branches.sizeIs > 1 && branches.count(!stops(_)) == 1

  /** `e`, then `body` with `x` bound to what `e` returns: `e` itself where `body` returns that, whose last call stays
    * in tail position.
    */
  def followed(e: Expr, x: Atom.Var, body: Expr): Expr =
    e match
      case _ if body == Expr.Ret(x) => e
      case Let(y, rhs, b)           => Let(y, rhs, followed(b, x, body))
      case Expr.Dup(y, b)           => Expr.Dup(y, followed(b, x, body))
      case Expr.Drop(y, b)          => Expr.Drop(y, followed(b, x, body))
      case Expr.Ret(a)              => Let(x, Rhs.Move(a), body)

  /** `body` after `x = rhs`, behind an abort test where one may be `pending`. */
  private def tested(
      rhs: Rhs,
      x: Atom.Var,
      body: Expr,
      rt: CType,
      ids: Iterator[Int],
      known: Known,
      pending: Boolean
  ): Expr =
    val rest = go(body, rt, ids, known)
    if pending && !passesThrough(rhs, x, body) then check(rt, rest, ids.next()) else rest

  /** `rest`, which returns an `rt`, behind the `n`th test of its function: skipped if the program is aborting. */
  private[backend] def check(rt: CType, rest: Expr, n: Int): Expr =
    val flag: Atom.Var = Atom.Var(s"aborting.0$n", CType.Bool)
    val out: Atom.Var = Atom.Var(s"exit.0$n", rt)
    Let(
      flag,
      Rhs.Call(test, Nil, runtime = true),
      Let(out, Rhs.If(flag, Expr.Ret(Atom.UnitC), rest), Expr.Ret(out))
    )

  /** The flag and the branch of the test that comes right after the checked operation `x = rhs` in `x = rhs; body`, if nothing else
    * reads it or needs `x` on the way out. No abort is pending before the operation, as a test would have left the
    * function, so the flag is set exactly where a check of `rhs` fails.
    */
  def exit(x: Atom.Var, rhs: Rhs, body: Expr): Option[(Atom.Var, Atom.Var)] =
    (rhs, body) match
      case (Rhs.Prim(op, _), Let(flag, Rhs.Call(`test`, _, true), Let(y, Rhs.If(c, out, on), rest)))
          if c == flag && checks(op) && !out.freeVars(x) && !List(out, on, rest).exists(_.freeVars(flag)) =>
        Some((flag, y))
      case _ => None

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

  /** The same where checked arithmetic aborts if `arithmetic`, and all functions but those `total` may. */
  private[backend] def mayAbort(rhs: Rhs, arithmetic: Boolean, total: Set[String]): Boolean =
    mayAbort(rhs, Known(arithmetic, total))

  /** Whether an abort may be pending after `rhs`; after a branch, whether one may be after a binding inside it. */
  private def mayAbort(rhs: Rhs, known: Known): Boolean =
    rhs match
      case Rhs.Call(f, _, runtime)               => if runtime then Aborts.records(f) else !known.total(f)
      case _: Rhs.CallClosure | _: Rhs.CallTable => true
      case _: Rhs.If | _: Rhs.Switch             =>
        Core.branches(rhs).exists(inside(_, r => reads(r) || mayAbort(r, known)))
      case Rhs.Prim(op, _) => known.arithmetic && checks(op)
      case _               => false

  /** Whether `rhs` deals with a pending abort itself: a handler's subject, or a read of the flag. */
  private def reads(rhs: Rhs): Boolean =
    rhs match
      case _: Rhs.Catch              => true
      case Rhs.Call(`test`, _, true) => true
      case _                         => false

  /** Whether `p` holds of a binding of `e`, those inside its branches left to `p`. */
  private def inside(e: Expr, p: Rhs => Boolean): Boolean =
    e match
      case Let(_, rhs, b)  => p(rhs) || inside(b, p)
      case Expr.Dup(_, b)  => inside(b, p)
      case Expr.Drop(_, b) => inside(b, p)
      case Expr.Ret(_)     => false

  /** Whether `op` checks its operands at run time: a check that fails aborts to a handler. */
  private[backend] def checks(op: PrimOp): Boolean =
    op match
      case _: PrimOp.Checked | PrimOp.Saturating(PrimOp.Div, _) => true
      case _                                                    => false

  private def aborts(e: Expr, arithmetic: Boolean, open: Boolean): Boolean =
    Core.lets(e).exists {
      case (_, Rhs.Call(f, _, true)) if Aborts.records(f) => true
      case (_, Rhs.Prim(op, _))                           => arithmetic && checks(op)
      case (_, _: (Rhs.CallClosure | Rhs.CallTable))      => open
      case _                                              => false
    }
