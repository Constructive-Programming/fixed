package fixed.backend

import fixed.backend.Atom.Var
import fixed.backend.Expr.Let

/** What may stand between two calls that are sides of a fork ([[Forks]]), and what a side repeats of it: an `if` or a
  * `match` as well, which it takes apart no further than to compute.
  */
private[backend] object Between:

  /** Whether a side can repeat `r`: it computes from what stays the function's, and builds nothing. */
  def repeats(r: Rhs): Boolean =
    r match
      case _: Rhs.Prim | _: Rhs.Move | _: Rhs.Static | Accessors.Read(_, _) | FlatValues.Word(_, _) |
          FlatValues.Joined(_) => true
      case Rhs.Call(g, _, true)      => RuntimeCalls.compares(g)
      case _: Rhs.If | _: Rhs.Switch => Core.branches(r).forall(computes)
      case _                         => false

  /** Whether `e` only computes, or ends by an abort of its own. */
  private def computes(e: Expr): Boolean =
    e match
      case _ if Aborts.stops(e) => true
      case Let(_, r, b)         => (tests(r) || repeats(r)) && computes(b)
      case Expr.Dup(_, b)       => computes(b)
      case Expr.Drop(_, b)      => computes(b)
      case Expr.Ret(_)          => true

  /** `r` as a side repeats it. It changes no count, as the function keeps what it reads. A branch that ends by an abort only
    * tells that it does: the function makes the abort, where it comes to `r` itself.
    */
  def repeated(r: Rhs): Rhs =
    def part(e: Expr): Expr =
      e match
        case _ if Aborts.stops(e) => quit
        case Let(x, r, b)         => Let(x, repeated(r), part(b))
        case Expr.Dup(_, b)       => part(b)
        case Expr.Drop(_, b)      => part(b)
        case Expr.Ret(_)          => e
    r.mapBranches(part)

  /** What decides in `r` whether the one branch that does not end by an abort runs. */
  def deciding(r: Rhs): Rhs = r.mapBranches(e => if Aborts.stops(e) then quit else Expr.Ret(Atom.UnitC))

  /** An abort to no handler. */
  private val quit: Expr =
    val word = CType.Int(64, signed = true)
    val none = List(Atom.IntC(Long.MinValue, word), Atom.IntC(0, word), Atom.StaticWitness("imm8"))
    Let(Var("fx.quit", CType.Unit), Rhs.Call("fx_abort", none, runtime = true), Expr.Ret(Atom.UnitC))

  /** Whether nothing in `r` can fail but a check of arithmetic, and it calls no function of the program. */
  def quiet(r: Rhs): Boolean =
    r match
      case _: Rhs.Con | _: Rhs.Hole | _: Rhs.Fill | _: Rhs.Closure => true
      case _: Rhs.If | _: Rhs.Switch                               => inner(r).forall(r => tests(r) || quiet(r))
      case Rhs.Call(g, _, true) if RuntimeCalls.pure(g)            => true
      case _                                                       => repeats(r)

  /** Whether `r` checks arithmetic. */
  def checks(r: Rhs): Boolean = (r :: inner(r)).exists {
    case Rhs.Prim(op, _) => Aborts.checks(op)
    case _               => false
  }

  /** Whether a branch of `r` ends by an abort of its own. */
  def quits(r: Rhs): Boolean =
    inner(r).exists {
      case Rhs.Call(f, _, true) => Aborts.records(f)
      case _                    => false
    }

  private def inner(r: Rhs): List[Rhs] = Core.branches(r).flatMap(Core.lets).map(_._2)

  private def tests(r: Rhs): Boolean = r == Rhs.Call(Aborts.test, Nil, runtime = true)
