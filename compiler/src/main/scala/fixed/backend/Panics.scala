package fixed.backend

import scala.collection.mutable

import fixed.backend.Atom.Var
import fixed.backend.Panics.*

/** The internal may-panic analysis (`spec/type_system.md` Rule 7.4.b.1): whether a producer's step,
  * `map` function or builder, through known callbacks and transitive calls, may reach a language
  * panic (`unreachable` or an impossible constructor mapping; Rules 5.6, 8.2). It is independent of
  * public effect rows and creates no public effect. Unknown function values and unknown dispatch
  * are conservative: they may panic. A panic whose path a proved or assumed fact excludes was marked
  * `discharged` by lowering; this analysis skips it.
  */
private[backend] object Panics:

  /** What the analysis knows of a value: a known closure, a constructor, a constant, or nothing. */
  sealed trait Val
  final case class FnVal(code: String, captures: List[Val]) extends Val
  final case class ConVal(tag: Int, fields: List[Val]) extends Val
  final case class ConstVal(atom: Atom) extends Val
  case object UnknownVal extends Val

  /** Bound on a value tree the analysis carries. A value deeper than this, or with more nodes
    * when expanded, is not represented: a growing recursive context or branching capture stops
    * here with [[UnknownVal]] (conservative) instead of building an unbounded key.
    */
  private val MaxValDepth = 32
  private val MaxValNodes = 128

  final private case class Budget(left: Int, depth: Int):
    def spend: Option[Budget] =
      if depth > MaxValDepth || left <= 0 then None
      else Some(Budget(left - 1, depth))
    def child: Budget = copy(depth = depth + 1)

  private def boundedFn[A](
      code: String,
      caps: List[A],
      budget: Budget,
      step: (A, Budget) => Option[(Val, Budget)]
  ): Option[(Val, Budget)] =
    def loop(rest: List[A], left: Budget, acc: List[Val]): Option[(List[Val], Budget)] =
      rest match
        case Nil    => Some((acc.reverse, left))
        case h :: t => step(h, left).flatMap { case (v, b) => loop(t, b, v :: acc) }
    loop(caps, budget, Nil).map { case (vs, left) => (FnVal(code, vs), left) }

  private def opaqueWithin(v: Val, budget: Budget): Option[(Val, Budget)] =
    budget.spend.flatMap { spent =>
      v match
        case FnVal(code, caps) => boundedFn(code, caps, spent.child, opaqueWithin)
        case _                 => Some((UnknownVal, spent))
    }

  /** A value crossing a call boundary: only a known function value is kept. Scalars and data from a
    * caller do not discharge a panic path; the proofs and constants of the callee's own body do.
    * A value beyond the bound becomes [[UnknownVal]], which is conservative.
    */
  def opaque(v: Val): Val =
    opaqueWithin(v, Budget(MaxValNodes, 0)).map { case (x, _) => x }.getOrElse(UnknownVal)

  /** The analysis's answer for an expression: whether it can panic, the value it yields, and whether
    * it can complete normally (a panic does not).
    */
  final case class Res(panic: Boolean, value: Val, live: Boolean)

  final class Run(fns: Map[String, Fn]):
    private type CallKey = (String, List[Val])
    private val memo = mutable.Map.empty[CallKey, Res]
    private val active = mutable.Set.empty[CallKey]
    private val cycleCuts = new java.util.concurrent.atomic.AtomicLong(0L)
    private val MaxCallDepth = 64
    private val MaxCalls = 8192
    private val MaxMemo = 4096
    private val calls = new java.util.concurrent.atomic.AtomicInteger(0)

    private def spend(): Boolean = calls.incrementAndGet() <= MaxCalls

    /** Whether a function `name` called with `args` may reach a language panic. */
    def callMayPanic(name: String, args: List[Val] = Nil): Boolean =
      callFunction(name, args).panic

    /** Whether closure code `code` with captured values `captures` may reach a language panic. */
    def closureCallMayPanic(code: String, captures: List[Val]): Boolean =
      callFunction(code, FnVal(code, captures) :: Nil).panic

    /** Whether a closure body `e` with the captured values `captures` may reach a language panic. */
    def closureMayPanic(e: Expr, captures: Map[String, Val] = Map.empty): Boolean =
      expr(e, captures).panic

    /** Whether `e` may reach a language panic in the environment `env`. */
    def mayPanic(e: Expr, env: Map[String, Val] = Map.empty): Boolean =
      expr(e, env).panic

    /** The environment `defs` resolves to, for known closures and constants. */
    def envOf(defs: Map[String, Rhs]): Map[String, Val] =
      defs.map { (n, r) =>
        n -> opaque(r match
          case Rhs.Closure(code, cs, _) => FnVal(code, cs.map(resolve(_, defs)))
          case Rhs.Move(a)              => resolve(a, defs)
          case _                        => UnknownVal)
      }

    /** Whether `rhs` may reach a language panic in the environment `env`; `defs` resolves closure
      * values it mentions (for a builder prefix or a site's inlined definitions).
      */
    def rhsMayPanic(rhs: Rhs, env: Map[String, Val] = Map.empty, defs: Map[String, Rhs] = Map.empty): Boolean =
      evaluate(rhs, env ++ envOf(defs)).panic

    /** Resolve `atom` to a known value through `defs`, conservatively. */
    def resolve(atom: Atom, defs: Map[String, Rhs]): Val =
      resolveAtom(atom, defs, Set.empty, Budget(MaxValNodes, 0)).map { case (v, _) => v }.getOrElse(UnknownVal)

    /** Normalize the arguments in a call key within the value bound; `None` means the analysis
      * must answer conservatively without building a key or a memo entry.
      */
    private def opaqueArgs(args: List[Val], arity: Int): Option[List[Val]] =
      def go(rest: List[Val], left: Int, budget: Budget, acc: List[Val]): Option[List[Val]] =
        if left == 0 then Some(acc.reverse)
        else
          val (v, tail) = rest match
            case h :: t => (h, t)
            case Nil    => (UnknownVal, Nil)
          opaqueWithin(v, budget).flatMap { case (x, b) => go(tail, left - 1, b, x :: acc) }
      go(args, arity, Budget(MaxValNodes, 0), Nil)

    /** Analyze a call. A recursive re-entry cuts the cycle optimistically; a negative result
      * reached under a cut is not memoized, so a later entry order or later call recomputes it
      * against the panic its caller may reach. Positive results are sound and memoized. A key
      * holds exact values within the value bound, so captures cannot collide through truncation;
      * past the depth, size or call bounds the answer is conservatively possibly panicking and is
      * never a safe result merged into the memo.
      */
    private def callFunction(name: String, args: List[Val]): Res =
      fns.get(name) match
        case None     => Res(true, UnknownVal, true)
        case Some(fn) =>
          opaqueArgs(args, fn.params.size) match
            case None         => Res(true, UnknownVal, true)
            case Some(actual) =>
              val key: CallKey = (name, actual)
              memo.get(key) match
                case Some(r)             => r
                case None if active(key) =>
                  cycleCuts.incrementAndGet()
                  Res(false, UnknownVal, true)
                case None if active.size >= MaxCallDepth || memo.size >= MaxMemo || !spend() =>
                  Res(true, UnknownVal, true)
                case None =>
                  val cuts = cycleCuts.get()
                  active += key
                  val env = fn.params.zip(actual).map((p, v) => p.name -> v).toMap
                  val r = expr(fn.body, env)
                  active -= key
                  if r.panic || cycleCuts.get() == cuts then memo(key) = r
                  r

    private def expr(e: Expr, env: Map[String, Val]): Res =
      e match
        case Expr.Let(x, rhs, body) =>
          val r = evaluate(rhs, env)
          if !r.live then r
          else
            val b = expr(body, env.updated(x.name, r.value))
            Res(r.panic || b.panic, b.value, b.live)
        case Expr.Ret(a)        => Res(false, eval(a, env), true)
        case Expr.Dup(_, body)  => expr(body, env)
        case Expr.Drop(_, body) => expr(body, env)

    private def evaluate(rhs: Rhs, env: Map[String, Val]): Res =
      rhs match
        case Rhs.Move(a)                       => Res(false, eval(a, env), true)
        case Rhs.Prim(op, as)                  => Res(false, primValue(op, as, env), true)
        case Rhs.Con(tag, fs)                  => Res(false, constructed(tag, fs, env), true)
        case Rhs.Reuse(_, tag, fs, _)          => Res(false, constructed(tag, fs, env), true)
        case Rhs.Field(obj, slot, _)           => Res(false, fieldValue(eval(obj, env), slot), true)
        case Rhs.Hole(_, _, _) | _: Rhs.Static => Res(false, UnknownVal, true)
        case Rhs.Fill(_, _)                    => Res(false, UnknownVal, true)
        case Rhs.Closure(code, captures, _)    =>
          Res(false, FnVal(code, captures.map(eval(_, env))), true)
        case Rhs.If(c, t, f) =>
          eval(c, env) match
            case ConstVal(Atom.BoolC(true))  => expr(t, env)
            case ConstVal(Atom.BoolC(false)) => expr(f, env)
            case _                           => combine(List(expr(t, env), expr(f, env)))
        case Rhs.Switch(scrut, cases) =>
          val known = eval(scrut, env) match
            case ConVal(tag, _)            => Some(tag)
            case ConstVal(Atom.IntC(v, _)) => Some(v.toInt)
            case _                         => None
          if cases.isEmpty then Res(false, UnknownVal, false)
          else
            known match
              case Some(tag) =>
                val chosen = cases.find(_._1 == tag).orElse(cases.lastOption).map(_._2)
                chosen.fold(Res(false, UnknownVal, false))(expr(_, env))
              case None => combine(cases.map((_, c) => expr(c, env)))
        case Rhs.Call(f, as, runtime) =>
          if runtime then
            if Panics.ends(f) then Res(true, UnknownVal, false)
            else Res(false, UnknownVal, true)
          else
            val args = as.map(eval(_, env))
            val r = callFunction(f, args)
            if r.live then r else Res(r.panic, r.value, false)
        case Rhs.CallClosure(c, as, _) =>
          eval(c, env) match
            case FnVal(code, captures) =>
              callFunction(code, FnVal(code, captures) :: as.map(eval(_, env)))
            case _ => Res(true, UnknownVal, true)
        case Rhs.CallTable(_, _, _, _) => Res(true, UnknownVal, true)
        case Rhs.Catch(f, as)          =>
          val r = callFunction(f, as.map(eval(_, env)))
          Res(r.panic, r.value, true)
        case Rhs.Panic(_, discharged) => Res(!discharged, UnknownVal, false)
        case _: Rhs.Needs             => Res(false, UnknownVal, false)

    private def constructed(tag: Int, fs: List[Atom], env: Map[String, Val]): Val =
      ConVal(tag, fs.map(eval(_, env)))

    private def combine(rs: List[Res]): Res =
      val live = rs.filter(_.live)
      val values = live.map(_.value).distinct
      val value =
        if values.isEmpty then UnknownVal
        else if values.size == 1 then values.head
        else UnknownVal
      Res(rs.exists(_.panic), value, live.nonEmpty)

    private def fieldValue(v: Val, slot: Int): Val =
      v match
        case FnVal(_, captures) => captures.lift(slot).getOrElse(UnknownVal)
        case _                  => UnknownVal

    private def constant(a: Atom): Option[Val] =
      a match
        case Atom.BoolC(_) | Atom.IntC(_, _) | Atom.FloatC(_, _) | Atom.UnitC | Atom.StrC(_) => Some(ConstVal(a))
        case _                                                                               => None

    private def eval(a: Atom, env: Map[String, Val]): Val =
      a match
        case Var(n, _) => env.getOrElse(n, UnknownVal)
        case _         => constant(a).getOrElse(UnknownVal)

    private def primValue(op: PrimOp, as: List[Atom], env: Map[String, Val]): Val =
      def int(a: Atom): Option[BigInt] = a match
        case Atom.IntC(v, _) => Some(v)
        case _               => eval(a, env) match
            case ConstVal(Atom.IntC(v, _)) => Some(v)
            case _                         => None
      def bool(a: Atom): Option[Boolean] = a match
        case Atom.BoolC(b) => Some(b)
        case _             => eval(a, env) match
            case ConstVal(Atom.BoolC(b)) => Some(b)
            case _                       => None
      op match
        case PrimOp.Eq | PrimOp.Ne | PrimOp.Lt | PrimOp.Le | PrimOp.Gt | PrimOp.Ge =>
          as match
            case List(Atom.BoolC(a), Atom.BoolC(b)) =>
              val r = op match
                case PrimOp.Eq => a == b
                case PrimOp.Ne => a != b
                case _         => UnknownVal
              r match
                case b: Boolean => ConstVal(Atom.BoolC(b))
                case _          => UnknownVal
            case List(Atom.BoolC(_), _) | List(_, Atom.BoolC(_)) => UnknownVal
            case _                                               =>
              (int(as.headOption.getOrElse(Atom.UnitC)), as.lift(1).flatMap(int)) match
                case (Some(x), Some(y)) =>
                  val r = op match
                    case PrimOp.Eq => x == y
                    case PrimOp.Ne => x != y
                    case PrimOp.Lt => x < y
                    case PrimOp.Le => x <= y
                    case PrimOp.Gt => x > y
                    case PrimOp.Ge => x >= y
                    case _         => false
                  ConstVal(Atom.BoolC(r))
                case _ => UnknownVal
        case PrimOp.Not =>
          as.headOption.flatMap(bool).map(b => ConstVal(Atom.BoolC(!b))).getOrElse(UnknownVal)
        case _ => UnknownVal

    private def resolveAtom(a: Atom, defs: Map[String, Rhs], seen: Set[String], budget: Budget): Option[(Val, Budget)] =
      budget.spend.flatMap { spent =>
        a match
          case Var(n, _) if !seen(n) =>
            defs.get(n) match
              case Some(Rhs.Closure(code, cs, _)) =>
                boundedFn(code, cs, spent.child, (c, b) => resolveAtom(c, defs, seen + n, b))
              case Some(Rhs.Move(b)) => resolveAtom(b, defs, seen + n, spent.child)
              case _                 => Some((UnknownVal, spent))
          case _ => Some((constant(a).getOrElse(UnknownVal), spent))
      }

  /** Whether the runtime function `f` ends the program, or begins the message it ends with. */
  def ends(f: String): Boolean =
    f.startsWith("fx_panic") || f == "fx_unreachable"
